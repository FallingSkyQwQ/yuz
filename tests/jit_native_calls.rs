#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{execute, lower},
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_scalar_call_chain_matches_vm_with_scalar_type_boundaries() {
    let m = module(
        r#"
        func noop(value int) {}
        func inc(value int) int { return value + 1; }
        func twice(value int) int { return inc(value) + inc(value); }
        func choose(flag bool) int { if flag { return 3; } return 4; }
        func narrow(value int8) int16 { return int16(value) + int16(2); }
        func wide(value uint32) uint32 { return value + uint32(1); }
        func real32(value float32) float32 { return value + float32(0.5); }
        func real64(value float64) float64 { return value + 0.25; }
        func main() float64 {
            noop(3);
            const total = twice(10) + choose(true) + int(narrow(int8(7))) + int(wide(uint32(40)));
            const small = real32(float32(1.25));
            const large = real64(2.0);
            return float64(total) + float64(small) + large;
        }
    "#,
    );
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    for expected in [
        "noop", "inc", "twice", "choose", "narrow", "wide", "real32", "real64", "main",
    ] {
        assert!(
            eligible
                .iter()
                .any(|id| m.functions[*id as usize].name == expected),
            "scalar helper {expected} should be native eligible"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert_eq!(
        report.native_calls, 1,
        "the eligible entry runs as one native invocation; its scalar callees are direct kernel calls"
    );
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn division_by_zero_through_native_callee_is_terminal_at_caller_site() {
    let m = module(
        "func divide(n int) int{return 1/n;}func via(n int) int{return divide(n);}func main() int{return via(0);}",
    );
    assert!(
        execute::execute(&m)
            .unwrap_err()
            .message
            .contains("division by zero")
    );
    let actual = native::execute(&m).unwrap_err();
    assert!(actual.message.contains("LLVM: division by zero"));
    let main = m.functions.iter().find(|f| f.name == "main").unwrap();
    let call_span = main
        .code
        .iter()
        .find_map(|instruction| {
            matches!(instruction.op, yuz::vm::ir::Op::Call { .. }).then_some(instruction.span)
        })
        .unwrap();
    assert_eq!(actual.span, call_span);
}
#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn recursive_scalar_calls_stay_vm_while_matching_vm_results() {
    let m = module(
        "func leaf(n int) int{return n+1;}func fib(n int) int{if n<2{return n;}return fib(n-1)+fib(n-2);}func main() int{return fib(8)+leaf(1);}",
    );
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "leaf");
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(
        report.native_calls, 1,
        "only the nonrecursive leaf is native; recursive fib remains VM-executed"
    );
}
