#![cfg(feature = "llvm-jit")]
use std::{path::PathBuf, thread, time::Duration};
use yuz::{
    ast::{BinaryOp, Span},
    jit::{emit, native},
    vm::{
        execute::{self, NativeDispatcher, Options, Value},
        ir::{
            Constant, FORMAT_VERSION, Function, FunctionId, Instruction, Module, Op, Parameter,
            ValueType,
        },
        lower,
    },
};

fn module(source: &str) -> Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn function_id(module: &Module, name: &str) -> FunctionId {
    module
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap() as FunctionId
}

fn library() -> PathBuf {
    native::library_path().unwrap()
}

fn int(value: i64) -> Value {
    Value::Int {
        value: value as u64,
        bits: 64,
        signed: true,
    }
}

fn policy(hot_threshold: u64) -> native::TieringPolicy {
    native::TieringPolicy {
        hot_threshold,
        max_compiled_functions: 8,
    }
}

fn loop_module() -> Module {
    let int_ty = ValueType::int();
    let instruction = |op| Instruction {
        op,
        span: Span::new(1, 2),
    };
    let entry = Function {
        name: "main".into(),
        params: vec![],
        registers: vec![ValueType::Unit],
        return_type: ValueType::Unit,
        preserve: vec![],
        span: Span::default(),
        code: vec![
            instruction(Op::Constant {
                dst: 0,
                value: Constant::Unit,
            }),
            instruction(Op::Return { src: 0 }),
        ],
    };
    let sum = Function {
        name: "sum".into(),
        params: vec![Parameter {
            ty: int_ty.clone(),
            mutable: false,
        }],
        registers: vec![
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            ValueType::Bool,
        ],
        return_type: int_ty,
        preserve: vec![0],
        span: Span::default(),
        code: vec![
            instruction(Op::Constant {
                dst: 2,
                value: Constant::Int(0),
            }),
            instruction(Op::Constant {
                dst: 1,
                value: Constant::Int(0),
            }),
            instruction(Op::Constant {
                dst: 3,
                value: Constant::Int(1),
            }),
            instruction(Op::Binary {
                dst: 4,
                op: BinaryOp::Lt,
                left: 2,
                right: 0,
            }),
            instruction(Op::Branch {
                condition: 4,
                if_true: 5,
                if_false: 8,
            }),
            instruction(Op::Binary {
                dst: 1,
                op: BinaryOp::Add,
                left: 1,
                right: 2,
            }),
            instruction(Op::Binary {
                dst: 2,
                op: BinaryOp::Add,
                left: 2,
                right: 3,
            }),
            instruction(Op::Jump { target: 3 }),
            instruction(Op::Return { src: 1 }),
        ],
    };
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![entry, sum],
        layouts: vec![],
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn osr_takes_over_single_call_hot_loop_sync_and_async() {
    let m = module(
        "use std.io;func sum(n int) int{var total=0;for i in 0..n{total+=i;}return total;}func main(){io.println(sum(1000000));}",
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "sum");
    let expected = execute::execute(&m).unwrap();
    let tiering = policy(4);
    let sync = native::execute_tiered(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert_eq!(sync.compiled_functions, 1);
    assert!(sync.native_calls >= 1);
    assert_eq!(sync.vm_calls, 1, "the one VM call enters sum before OSR");
    assert_eq!(sync.compilation_failures, 0);
    assert!(sync.last_compile_error.is_none());
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compiled_functions, 1);
    assert!(
        asynchronous.native_calls >= 1,
        "the background compiler installs while the VM loop is still running"
    );
    assert_eq!(asynchronous.vm_calls, 1);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert!(asynchronous.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn osr_handles_branches_break_continue_c_for_and_helper_calls() {
    let m = module(
        r#"
        use std.io;
        func helper(x int) int { return x * 3 + 1; }
        func mixed(n int) int {
            var total = 0;
            for var i = 0; i < n; i += 1 {
                if i == 1 { continue; }
                if i == n - 2 { break; }
                if i % 2 == 0 { total += helper(i); } else { total -= helper(i); }
            }
            var j = n;
            while j > 10 { total += j; j -= 3; }
            for i in 0..4 { total += helper(i) + i; }
            return total;
        }
        func main() { io.println(mixed(1000)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    assert!(names.contains(&"helper") && names.contains(&"mixed"));
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_tiered(&m, &Options::default(), policy(2), &library()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
    assert_eq!(
        report.vm_calls, 2,
        "mixed and the first helper call run in the VM before OSR takes over"
    );
    assert_eq!(report.compilation_failures, 0);
    assert!(report.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn non_scalar_hot_loop_stays_vm_without_compiling() {
    let m = module(
        "use std.io;func noisy(n int) int{var total=0;for i in 0..n{io.println(i);total+=i;}return total;}func main(){noisy(4);}",
    );
    let expected = execute::execute(&m).unwrap();
    let sync = native::execute_tiered(&m, &Options::default(), policy(1), &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert_eq!(sync.compiled_functions, 0);
    assert_eq!(sync.native_calls, 0);
    assert_eq!(sync.vm_calls, 1);
    assert_eq!(sync.compilation_failures, 0);
    assert!(sync.last_compile_error.is_none());
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), policy(1), &library()).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compiled_functions, 0);
    assert_eq!(asynchronous.native_calls, 0);
    assert_eq!(asynchronous.vm_calls, 1);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert!(asynchronous.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn osr_diagnostics_map_exact_spans_messages_and_no_replay() {
    let cases = [
        (
            "func fail(n int) int{var total=0;for i in 0..n{if i==50{total+=1/(i-50);}total+=1;}return total;}func main(){fail(200);}",
            "division by zero",
        ),
        (
            "func fail(n int) int{var total=0;for i in 0..n{if i==50{assert(false);}total+=1;}return total;}func main(){fail(200);}",
            "assertion failed",
        ),
        (
            "func fail(n int) int{var total=0;var bad=55296;for i in 0..n{if i==50{total+=int(char(bad));}total+=1;}return total;}func main(){fail(200);}",
            "invalid Unicode scalar",
        ),
        (
            "func fail(n int) int{var total=0;for i in 0..n{if i==50{switch i{case 0:total+=1;}}total+=1;}return total;}func main(){fail(200);}",
            "non-exhaustive match: no arm matched",
        ),
    ];
    for (source, fragment) in cases {
        let m = module(source);
        let eligible = emit::eligible_functions(&m).unwrap();
        assert!(
            eligible
                .iter()
                .any(|id| m.functions[*id as usize].name == "fail"),
            "{fragment}: trap-containing/loop function must still be an OSR target"
        );
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(fragment), "{fragment}: {vm}");
        let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(2)).unwrap();
        let actual =
            execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
        assert_eq!(actual.span, vm.span, "{fragment}: {actual}");
        if fragment == "non-exhaustive match: no arm matched" {
            assert_eq!(actual, vm, "{fragment}");
        } else {
            assert_eq!(
                actual.message,
                format!("LLVM: {}", vm.message.strip_prefix("VM: ").unwrap()),
                "{fragment}"
            );
        }
        assert_eq!(dispatcher.compiled_functions(), 1);
        assert_eq!(dispatcher.native_calls, 1);
        assert_eq!(dispatcher.vm_calls, 1);
        assert_eq!(dispatcher.compilation_failures, 0);
        assert_eq!(dispatcher.pending_compilations(), 0);
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn managed_caller_defer_cleanup_observes_osr_diagnostic_without_replay() {
    let m = module(
        r#"
        func fail(n int) int {
            var total = 0;
            for i in 0..n {
                if i == 50 { total += 1 / (i - 50); }
                total += 1;
            }
            return total;
        }
        func main() {
            defer { assert(false); }
            try { fail(200); } catch e { panic("incorrect catch"); }
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert!(
        eligible
            .iter()
            .any(|id| m.functions[*id as usize].name == "fail")
    );
    assert!(
        !eligible
            .iter()
            .any(|id| m.functions[*id as usize].name == "main")
    );
    let expected = execute::execute(&m).unwrap_err();
    assert!(expected.message.contains("assertion failed"), "{expected}");
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(2)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(actual, expected);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(dispatcher.compilation_failures, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn async_osr_installs_via_wait_for_pending_and_polling_cleanly() {
    let m = loop_module();
    let sum = function_id(&m, "sum");
    let registers = vec![
        Some(int(10)),
        Some(int(0)),
        Some(int(0)),
        Some(int(1)),
        None,
    ];
    let policy = native::TieringPolicy {
        hot_threshold: 1,
        max_compiled_functions: 4,
    };
    let mut dispatcher = native::TieredDispatcher::new_async(&m, &library(), policy).unwrap();
    let mut steps = 0;
    assert!(
        dispatcher
            .osr(&m, sum, 3, &registers, &mut steps)
            .unwrap()
            .is_none()
    );
    assert_eq!(dispatcher.pending_compilations(), 1);
    assert_eq!(dispatcher.compiled_functions(), 0);
    assert_eq!(dispatcher.native_calls, 0);
    assert_eq!(steps, 0);
    dispatcher.wait_for_pending();
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
    assert_eq!(dispatcher.poll_compilations(), 0);
    let value = dispatcher
        .osr(&m, sum, 3, &registers, &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(value.as_int(), Some(45));
    assert!(steps > 0);
    assert_eq!(dispatcher.native_calls, 1);

    let mut polling = native::TieredDispatcher::new_async(&m, &library(), policy).unwrap();
    let mut polled_steps = 0;
    assert!(
        polling
            .osr(&m, sum, 3, &registers, &mut polled_steps)
            .unwrap()
            .is_none()
    );
    for _ in 0..2000 {
        polling.poll_compilations();
        if polling.compiled_functions() == 1 {
            break;
        }
        thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(polling.compiled_functions(), 1);
    assert_eq!(polling.pending_compilations(), 0);
    assert_eq!(polling.compilation_failures, 0);
    assert!(polling.last_compile_error.is_none());
    let value = polling
        .osr(&m, sum, 3, &registers, &mut polled_steps)
        .unwrap()
        .unwrap();
    assert_eq!(value.as_int(), Some(45));
    assert!(polled_steps > 0);
    assert_eq!(polling.native_calls, 1);
    polling.wait_for_pending();
    assert_eq!(polling.pending_compilations(), 0);
    assert_eq!(polling.poll_compilations(), 0);

    let mut dropped = native::TieredDispatcher::new_async(&m, &library(), policy).unwrap();
    let mut dropped_steps = 0;
    assert!(
        dropped
            .osr(&m, sum, 3, &registers, &mut dropped_steps)
            .unwrap()
            .is_none()
    );
    assert_eq!(dropped.pending_compilations(), 1);
    drop(dropped);
}
