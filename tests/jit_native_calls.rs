#![cfg(feature = "llvm-jit")]
use std::rc::Rc;
use yuz::{
    jit::native,
    vm::{
        execute::{self, HeapString, NativeDispatcher, Options, Value},
        ir::Op,
        lower,
    },
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
fn function_id(module: &yuz::vm::ir::Module, name: &str) -> u32 {
    module
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap() as u32
}
fn call_span(module: &yuz::vm::ir::Module, name: &str) -> yuz::ast::Span {
    let function = module
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap();
    function
        .code
        .iter()
        .find_map(|instruction| {
            matches!(instruction.op, Op::Call { .. }).then_some(instruction.span)
        })
        .unwrap()
}
fn int_value(value: i64) -> Value {
    Value::Int {
        value: value as u64,
        bits: 64,
        signed: true,
    }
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
fn recursive_scalar_calls_run_natively_and_match_vm_steps() {
    let m = module(
        "func leaf(n int) int{return n+1;}func fib(n int) int{if n<2{return n;}return fib(n-1)+fib(n-2);}func main() int{return fib(8)+leaf(1);}",
    );
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 3);
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    for expected in ["leaf", "fib", "main"] {
        assert!(names.contains(&expected), "expected {expected} eligible");
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 3);
    assert_eq!(
        report.native_calls, 1,
        "main and its recursive/helper calls execute inside one native invocation"
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn mutual_recursive_calls_and_direct_dispatcher_invocation_match_vm() {
    let m = module(
        "func isEven(n int) bool{if n==0{return true;}return isOdd(n-1);}func isOdd(n int) bool{if n==0{return false;}return isEven(n-1);}func main() int{if isEven(12)&&!isOdd(12){return 7;}return 0;}",
    );
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 3);
    let expected = execute::execute(&m).unwrap();
    assert_eq!(expected.value.as_int(), Some(7));
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.native_calls, 1);
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let mut steps = 0;
    let value = dispatcher
        .call(&m, function_id(&m, "isEven"), &[int_value(100)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(value, Value::Bool(true));
    assert!(steps > 0);
    assert_eq!(dispatcher.native_calls, 1);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn configured_call_depth_limit_is_enforced_with_vm_parity_and_terminal_spans() {
    let m = module(
        "func sum(n int) int{if n==0{return 0;}return n+sum(n-1);}func main() int{return sum(5);}",
    );
    let options = Options {
        call_depth_limit: Some(64),
        ..Default::default()
    };
    let expected = execute::execute_with_options(&m, &options).unwrap();
    let report = native::execute_report(&m, &options).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.native_calls, 1);

    let limited = Options {
        call_depth_limit: Some(4),
        ..Default::default()
    };
    let vm_error = execute::execute_with_options(&m, &limited).unwrap_err();
    assert!(
        vm_error
            .message
            .contains("VM: call depth exceeds configured limit 4"),
        "{vm_error}"
    );
    assert_eq!(vm_error.span, call_span(&m, "sum"));
    let native_error = native::execute_report(&m, &limited).err().unwrap();
    assert!(
        native_error
            .message
            .contains("LLVM: call depth exceeds configured limit 4"),
        "{native_error}"
    );
    assert_eq!(
        native_error.span,
        call_span(&m, "main"),
        "the dispatched kernel reports its own failing call site for propagated depth errors"
    );

    let zero = Options {
        call_depth_limit: Some(0),
        ..Default::default()
    };
    assert!(
        execute::execute_with_options(&m, &zero)
            .unwrap_err()
            .message
            .contains("call depth")
    );
    let native_zero = native::execute_report(&m, &zero).err().unwrap();
    assert!(native_zero.message.contains("call depth"), "{native_zero}");
    assert_eq!(native_zero.span, m.functions[m.entry as usize].span);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_recursion_safety_limit_is_terminal_without_stack_overflow() {
    let m =
        module("func forever(n int) int{return forever(n);}func main() int{return forever(0);}");
    let error = native::execute_report(&m, &Options::default())
        .err()
        .unwrap();
    assert!(
        error
            .message
            .contains("LLVM: native call depth exceeds limit 1024"),
        "{error}"
    );
    assert_eq!(error.span, call_span(&m, "main"));
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn recursive_string_depth_failure_releases_owned_handles_without_replay() {
    let m = module(
        "func rec(s string, n int) int{if n==0{return 0;}return rec(s+\"x\",n-1);}func main() int{return rec(\"seed\",1);}",
    );
    let rec = function_id(&m, "rec");
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap())
        .unwrap()
        .with_call_depth_limit(Some(5));
    let argument = Value::String(Rc::new(HeapString::new("seed")));
    assert_eq!(
        Rc::strong_count(match &argument {
            Value::String(text) => text,
            _ => unreachable!(),
        }),
        1
    );
    let mut steps = 0;
    let error = dispatcher
        .call(&m, rec, &[argument.clone(), int_value(100)], &mut steps)
        .unwrap_err();
    assert!(
        error
            .message
            .contains("LLVM: call depth exceeds configured limit 5"),
        "{error}"
    );
    assert!(steps > 0, "steps stay accumulated even on failure");
    let Value::String(text) = &argument else {
        unreachable!()
    };
    assert_eq!(
        Rc::strong_count(text),
        1,
        "every recursive frame releases its owned String handles on depth failure"
    );
    drop(argument);
    assert_eq!(dispatcher.native_calls, 1);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_sync_and_async_recursion_matches_vm() {
    let m = module(
        "use std.io;func fib(n int) int{if n<2{return n;}return fib(n-1)+fib(n-2);}func main(){var total=0;for i in 0..1024{total+=fib(i%8);}io.println(total);}",
    );
    let expected = execute::execute(&m).unwrap();
    let policy = native::TieringPolicy {
        hot_threshold: 2,
        max_compiled_functions: 4,
    };
    let library = native::library_path().unwrap();
    let synchronous = native::execute_tiered(&m, &Options::default(), policy, &library).unwrap();
    assert_eq!(synchronous.execution, expected);
    assert_eq!(synchronous.compilation_failures, 0);
    assert_eq!(synchronous.compiled_functions, 1);
    assert!(synchronous.native_calls > 0);
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), policy, &library).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert_eq!(asynchronous.compiled_functions, 1);
    assert!(asynchronous.native_calls > 0);
}
