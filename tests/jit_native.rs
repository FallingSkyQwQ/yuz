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
    assert_eq!(jit.native_calls, 1);
    assert_eq!(jit.execution, vm);
    let m = module("func main() float32{return float32(uint64(-1));}");
    let vm = execute::execute(&m).unwrap();
    let jit = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(jit.native_calls, 1);
    assert_eq!(jit.execution, vm);
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn llvm_errors_and_budget_are_terminal() {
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
    let m = module("func spin(){loop{}}func main(){spin();}");
    let options = Options {
        instruction_limit: 128,
        call_depth_limit: 16,
    };
    assert!(
        native::execute_report(&m, &options)
            .err()
            .unwrap()
            .message
            .contains("instruction limit")
    );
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
