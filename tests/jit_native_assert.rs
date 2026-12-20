#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{
        execute::{self, NativeDispatcher},
        ir::{Builtin, Op},
        lower,
    },
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
fn builtin_span(m: &yuz::vm::ir::Module, name: &str, builtin: Builtin) -> yuz::ast::Span {
    let f = m.functions.iter().find(|f| f.name == name).unwrap();
    f.code
        .iter()
        .find_map(|instruction| match &instruction.op {
            Op::Builtin { builtin: b, .. } if *b == builtin => Some(instruction.span),
            _ => None,
        })
        .unwrap()
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_assert_and_assert_eq_passing_cases_match_vm() {
    for source in [
        "func main(){assert(true);assert_eq(1,1);}",
        "func main(){assert_eq(-0.0,0.0);}",
        "func main(){assert_eq('猫','猫');}",
        "func main(){assert_eq(uint64(18446744073709551615),uint64(18446744073709551615));}",
    ] {
        let m = module(source);
        let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
        assert_eq!(eligible.len(), m.functions.len(), "{source}");
        let expected = execute::execute(&m).unwrap();
        let report = native::execute_report(&m, &Default::default()).unwrap();
        assert_eq!(report.execution, expected, "{source}");
        assert_eq!(report.native_calls, 1, "{source}");
        assert_eq!(report.compiled_functions, eligible.len(), "{source}");
    }
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_assert_failures_are_terminal_with_exact_spans() {
    for (source, builtin, message) in [
        (
            "func main(){assert(false);}",
            Builtin::Assert,
            "assertion failed",
        ),
        (
            "func main(){assert_eq(1,2);}",
            Builtin::AssertEq,
            "assert_eq failed",
        ),
        (
            "func main(){assert_eq(0.0,1.0);}",
            Builtin::AssertEq,
            "assert_eq failed",
        ),
        (
            "func main(){assert_eq(char(65),'B');}",
            Builtin::AssertEq,
            "assert_eq failed",
        ),
        (
            "func main(){assert_eq(std.math.sqrt(-1.0),std.math.sqrt(-1.0));}",
            Builtin::AssertEq,
            "assert_eq failed",
        ),
    ] {
        let m = module(source);
        let expected = builtin_span(&m, "main", builtin);
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(message), "{source}: {vm}");
        assert_eq!(vm.span, expected, "{source}");
        let actual = native::execute(&m).unwrap_err();
        assert!(
            actual.message.contains(&format!("LLVM: {message}")),
            "{source}: {actual}"
        );
        assert_eq!(actual.span, expected, "{source}");
    }
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_assert_eq_failure_is_terminal_and_not_replayed() {
    let m = module(
        "func check(n int){assert_eq(n,1);}func main(){for i in 1..4{var n=1;if i==3{n=2;}check(n);}}",
    );
    let mut dispatcher = native::TieredDispatcher::new(
        &m,
        &native::library_path().unwrap(),
        native::TieringPolicy {
            hot_threshold: 3,
            max_compiled_functions: 8,
        },
    )
    .unwrap();
    let error = execute::execute_with_native(&m, &execute::Options::default(), &mut dispatcher)
        .unwrap_err();
    assert!(error.message.contains("LLVM: assert_eq failed"), "{error}");
    assert_eq!(error.span, builtin_span(&m, "check", Builtin::AssertEq));
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(
        dispatcher.vm_calls, 2,
        "the first two calls run in the VM; the terminal native failure is not replayed"
    );
    assert_eq!(dispatcher.compilation_failures, 0);
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn direct_native_calls_propagate_assert_statuses_to_the_caller_site() {
    for (source, message) in [
        (
            "func helper(n int){assert(n!=0);}func main(){helper(0);}",
            "assertion failed",
        ),
        (
            "func helper(n int){assert_eq(n,1);}func main(){helper(2);}",
            "assert_eq failed",
        ),
    ] {
        let m = module(source);
        let main = m.functions.iter().find(|f| f.name == "main").unwrap();
        let call_span = main
            .code
            .iter()
            .find_map(|instruction| {
                matches!(instruction.op, Op::Call { .. }).then_some(instruction.span)
            })
            .unwrap();
        let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
        assert_eq!(eligible.len(), 2, "{source}");
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(message), "{source}: {vm}");
        let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
        let mut steps = 0;
        let actual = dispatcher.call(&m, m.entry, &[], &mut steps).unwrap_err();
        assert!(
            actual.message.contains(&format!("LLVM: {message}")),
            "{source}: {actual}"
        );
        assert_eq!(actual.span, call_span, "{source}");
        assert_eq!(dispatcher.native_calls, 1, "{source}");
        assert!(steps > 0, "{source}");
    }
}
