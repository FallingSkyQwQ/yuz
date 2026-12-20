#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{
        execute::{self, Options},
        lower,
    },
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn llvm_runs_native_scalar_kernels_with_vm_semantics() {
    let m = module(
        "use std.io;func sum(n int) int{var s=0;for i in 0..n{s+=i;}return s;}func wrap(n int8) int8{return n+1;}func main(){io.println(sum(1000));io.println(wrap(int8(127)));}",
    );
    let vm = execute::execute(&m).unwrap();
    let jit = native::execute_report(&m, &Options::default()).unwrap();
    assert!(jit.native_calls >= 2);
    assert_eq!(jit.execution, vm);
    let m = module(
        "use std.io;func rem(x float) float{return x%3.0;}func sum(n int) int{var s=0;for i in 0..n{s+=i;}return s;}func main(){io.println(rem(7.5));io.println(sum(5));}",
    );
    let vm = execute::execute(&m).unwrap();
    let jit = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(
        jit.native_calls, 2,
        "float remainder is native now, so VM main dispatches both helpers"
    );
    assert_eq!(jit.execution, vm);
    let m = module("func main() float32{return float32(uint64(-1));}");
    let vm = execute::execute(&m).unwrap();
    let jit = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(jit.native_calls, 1);
    assert_eq!(jit.execution, vm);
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn llvm_errors_are_terminal_and_finite_loops_complete_normally() {
    for source in [
        "func main() float{return 1.0/0.0;}",
        "func main() float32{return float32(1.0)/float32(-0.0);}",
    ] {
        let m = module(source);
        assert!(
            execute::execute(&m)
                .unwrap_err()
                .message
                .contains("division by zero")
        );
        assert!(
            native::execute(&m)
                .unwrap_err()
                .message
                .contains("division by zero")
        );
    }
    let m = module("func divide(n int) int{return 1/n;}func main() int{return divide(0);}");
    assert!(
        native::execute(&m)
            .unwrap_err()
            .message
            .contains("division by zero")
    );
    let m = module(
        "func count(n int) int{var total=0;for i in 0..n{total+=1;}return total;}func main() int{return count(1000);}",
    );
    let expected = execute::execute(&m).unwrap();
    let actual = native::execute_report(
        &m,
        &Options {
            call_depth_limit: Some(16),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(actual.execution.steps > 128);
    assert_eq!(actual.execution, expected);
    let m = module("func main() int64{return int64(-9223372036854775808)/int64(-1);}");
    assert_eq!(native::execute(&m).unwrap().value.as_int(), Some(i64::MIN));
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_compiles_only_after_call_threshold_and_recovers_compile_failures() {
    let m = module(
        "use std.io;func next(n int) int{return n+1;}func cold(n int) int{return n-1;}func main(){var total=0;for i in 0..8{total+=next(i);}if false{cold(1);}io.println(total);}",
    );
    let expected = execute::execute(&m).unwrap();
    let policy = native::TieringPolicy {
        hot_threshold: 3,
        max_compiled_functions: 8,
    };
    let warm = native::execute_tiered(
        &m,
        &Options::default(),
        policy,
        &native::library_path().unwrap(),
    )
    .unwrap();
    assert_eq!(warm.execution, expected);
    assert_eq!(warm.native_calls, 6);
    assert_eq!(warm.vm_calls, 2);
    assert_eq!(warm.compiled_functions, 1);
    assert_eq!(warm.compilation_failures, 0);
    let missing = std::path::Path::new("__missing_llvm_library__");
    let cold = native::execute_tiered(
        &m,
        &Options::default(),
        native::TieringPolicy {
            hot_threshold: 100,
            ..policy
        },
        missing,
    )
    .unwrap();
    assert_eq!(cold.execution, expected);
    assert_eq!(cold.native_calls, 0);
    assert_eq!(cold.compilation_failures, 0);
    let failed = native::execute_tiered(&m, &Options::default(), policy, missing).unwrap();
    assert_eq!(failed.execution, expected);
    assert_eq!(failed.native_calls, 0);
    assert_eq!(failed.vm_calls, 8);
    assert_eq!(failed.compilation_failures, 1);
    assert!(failed.last_compile_error.is_some());
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_native_failure_is_not_replayed() {
    let m = module(
        "func divide(n int) int{return 1/n;}func main(){for i in 1..4{var n=1;if i==3{n=0;}divide(n);}}",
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
    let result = execute::execute_with_native(&m, &Options::default(), &mut dispatcher);
    assert!(
        result
            .unwrap_err()
            .message
            .contains("LLVM: division by zero")
    );
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(dispatcher.vm_calls, 2);
    assert_eq!(dispatcher.compilation_failures, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn llvm_preserves_full_unsigned_literal_magnitude_and_conversions() {
    let source = "func maximum() uint64{return 18446744073709551615;}func add(value uint64) uint64{return value+1;}func large(value uint64) bool{return value>=9223372036854775808;}func real(value uint64) float32{return float32(value);}func main(){std.io.println(maximum());assert_eq(add(maximum()),uint64(0));assert(large(maximum()));assert_eq(real(maximum()),float32(18446744073709551615));std.io.println(real(maximum()));}";
    let m = module(source);
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert!(report.native_calls >= 5);
    assert!(report.compiled_functions >= 4);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn kernel_accumulates_steps_from_nonzero_and_saturates_without_hiding_errors() {
    use yuz::vm::{
        execute::{NativeDispatcher, Value},
        ir::Op,
    };
    let m = module(
        "func next(n int) int{return n+1;}func divide(n int) int{return 1/n;}func main() int{return next(41)+divide(1);}",
    );
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let next = m.functions.iter().position(|f| f.name == "next").unwrap();
    // The lowering appends an unreachable nonunit sentinel after Return.
    // Only the executed linear prefix contributes to the native step count.
    let count = m.functions[next]
        .code
        .iter()
        .position(|i| matches!(i.op, Op::Return { .. }))
        .unwrap() as u64
        + 1;
    let arg = |value| Value::Int {
        value,
        bits: 64,
        signed: true,
    };
    for initial in [0, 1_000, u64::MAX - 1, u64::MAX] {
        let mut steps = initial;
        let value = dispatcher
            .call(&m, next as u32, &[arg(41)], &mut steps)
            .unwrap()
            .unwrap();
        assert_eq!(value.as_int(), Some(42));
        assert_eq!(steps, initial.saturating_add(count));
    }
    let divide = m.functions.iter().position(|f| f.name == "divide").unwrap();
    let failure_pc = m.functions[divide]
        .code
        .iter()
        .position(|i| {
            matches!(
                i.op,
                Op::Binary {
                    op: yuz::ast::BinaryOp::Div,
                    ..
                }
            )
        })
        .unwrap();
    for initial in [0, u64::MAX] {
        let mut steps = initial;
        let error = dispatcher
            .call(&m, divide as u32, &[arg(0)], &mut steps)
            .unwrap_err();
        assert!(error.message.contains("division by zero"));
        assert_eq!(steps, initial.saturating_add(failure_pc as u64 + 1));
    }
    assert_eq!(dispatcher.native_calls, 6);
    dispatcher.native_calls = u64::MAX;
    let mut steps = u64::MAX;
    assert_eq!(
        dispatcher
            .call(&m, next as u32, &[arg(41)], &mut steps)
            .unwrap()
            .unwrap()
            .as_int(),
        Some(42)
    );
    assert_eq!(dispatcher.native_calls, u64::MAX);
    assert_eq!(steps, u64::MAX);
}

#[test]
fn cold_and_managed_vm_calls_saturate_statistics_without_an_llvm_sdk() {
    let m = module(
        "func cold(n int) int{return n+1;}func managed(n int) int{defer{assert(n>0);}return n;}func main() int{return cold(managed(1));}",
    );
    let expected = execute::execute(&m).unwrap();
    let mut dispatcher = native::TieredDispatcher::new(
        &m,
        std::path::Path::new("__missing_llvm_library__"),
        native::TieringPolicy {
            hot_threshold: 100,
            max_compiled_functions: 8,
        },
    )
    .unwrap();
    dispatcher.vm_calls = u64::MAX;
    let actual = execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap();
    assert_eq!(actual, expected);
    assert_eq!(dispatcher.vm_calls, u64::MAX);
    assert_eq!(dispatcher.native_calls, 0);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
    let mut ordinary = native::TieredDispatcher::new(
        &m,
        std::path::Path::new("__missing_llvm_library__"),
        native::TieringPolicy {
            hot_threshold: 100,
            max_compiled_functions: 8,
        },
    )
    .unwrap();
    assert_eq!(
        execute::execute_with_native(&m, &Options::default(), &mut ordinary).unwrap(),
        expected
    );
    assert_eq!(
        ordinary.vm_calls, 2,
        "managed calls and cold scalar calls both enter the VM"
    );
}
