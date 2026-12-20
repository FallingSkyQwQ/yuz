#![cfg(feature = "llvm-jit")]
use std::collections::BTreeMap;
use yuz::{
    jit::native,
    vm::{execute, lower},
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn a_native_diagnostic_runs_vm_cleanup_without_replay_or_catching_the_defect() {
    let m = module(
        "func divide(n int) int{return 1/n;}func main(){defer{assert(false);}try{divide(0);}catch e{panic(\"incorrect catch\");}}",
    );
    let vm = execute::execute(&m).unwrap_err();
    assert!(vm.message.contains("assertion failed"));
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "divide");
    let actual = native::execute_report(&m, &Default::default())
        .err()
        .unwrap();
    assert!(actual.message.contains("assertion failed"));
    assert_eq!(actual.span, vm.span);
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn tiered_resource_calls_and_defer_have_correct_native_and_vm_entry_counts() {
    let m = module(
        r#"
        func leaf(n int) int{return n+1;}
        func load() string throws{defer{std.io.println("load cleanup");}return try std.resource.readText("message");}
        func main(){defer{std.io.println("exit");}var total=0;for var i=0;i<8;i+=1{total+=leaf(i);}try{std.io.println(load());}catch e{panic("unexpected");}std.io.println(total);}
    "#,
    );
    let resources = BTreeMap::from([("message".into(), "猫😀".as_bytes().to_vec())]);
    let expected = execute::execute_with_resources(&m, &resources).unwrap();
    let report = native::execute_tiered_with_resources(
        &m,
        &Default::default(),
        native::TieringPolicy {
            hot_threshold: 3,
            max_compiled_functions: 8,
        },
        &native::library_path().unwrap(),
        &resources,
    )
    .unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "load cleanup\n猫😀\n36\nexit\n");
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 6);
    assert_eq!(report.vm_calls, 3);
    assert_eq!(report.compilation_failures, 0);
}

#[test]
#[ignore = "requires an actual LLVM provider"]
fn tiered_dispatcher_reclaims_compiled_code_safely_and_recompiles() {
    let m = module(
        "func hot(n int) int{return n*3+1;}func main(){var total=0;for i in 0..12{total+=hot(i);}std.io.println(total);}",
    );
    let expected = execute::execute(&m).unwrap();
    let policy = native::TieringPolicy {
        hot_threshold: 2,
        max_compiled_functions: 8,
    };
    let path = native::library_path().unwrap();
    let mut dispatcher = native::TieredDispatcher::new(&m, &path, policy).unwrap();
    let hot_id = m.functions.iter().position(|f| f.name == "hot").unwrap() as u32;
    let run = |dispatcher: &mut native::TieredDispatcher<'_>| {
        execute::execute_with_native(&m, &Default::default(), dispatcher).unwrap()
    };
    let first = run(&mut dispatcher);
    assert_eq!(first, expected);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert!(dispatcher.reclaim_compiled(hot_id));
    assert_eq!(dispatcher.compiled_functions(), 0);
    assert!(!dispatcher.reclaim_compiled(hot_id));
    let second = run(&mut dispatcher);
    assert_eq!(second, expected);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.reclaim_all_compiled(), 1);
    assert_eq!(dispatcher.compiled_functions(), 0);

    let mut asynchronous =
        native::TieredDispatcher::new_async(&m, &path, policy).unwrap();
    let third = run(&mut asynchronous);
    assert_eq!(third, expected);
    let reclaimed = asynchronous.reclaim_all_compiled();
    assert!(reclaimed <= 1);
    assert_eq!(asynchronous.compiled_functions(), 0);
    assert_eq!(asynchronous.pending_compilations(), 0);
    let fourth = run(&mut asynchronous);
    assert_eq!(fourth, expected);
    asynchronous.wait_for_pending();
}
