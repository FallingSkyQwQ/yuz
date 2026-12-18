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
