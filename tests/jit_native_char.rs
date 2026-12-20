#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{
        execute::{self, NativeDispatcher, Value},
        ir::Op,
        lower,
    },
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn char_helpers_calls_and_ordering_match_vm_through_direct_native_entry() {
    let m = module(
        r#"
        func next(value char) char { return char(int(value) + 1); }
        func before(a char, b char) bool { return a < b; }
        func after(a char, b char) bool { return a > b; }
        func atMost(a char, b char) bool { return a <= b; }
        func atLeast(a char, b char) bool { return a >= b; }
        func same(a char, b char) bool { return a == b; }
        func different(a char, b char) bool { return a != b; }
        func choose(value char) char {
            if before(value, '猫') { return next(value); }
            if after(value, '😀') { return 'A'; }
            if same(value, '猫') { return '猫'; }
            if different(value, 'A') { return '猫'; }
            return value;
        }
        func main() char {
            if atMost('猫', '😀') && atLeast('😀', '猫') {
                return choose('A');
            }
            return '!';
        }
    "#,
    );
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    for expected in [
        "next",
        "before",
        "after",
        "atMost",
        "atLeast",
        "same",
        "different",
        "choose",
        "main",
    ] {
        assert!(
            eligible
                .iter()
                .any(|id| m.functions[*id as usize].name == expected),
            "char scalar helper {expected} should be native eligible"
        );
    }
    let expected = execute::execute(&m).unwrap();
    assert_eq!(expected.value, Value::Char('B'));
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert_eq!(
        report.native_calls, 1,
        "eligible char main runs as one direct native entry; helpers are direct kernel calls"
    );
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn direct_native_entry_executes_char_only_main() {
    let m = module("func main() char{return '猫';}");
    let eligible = yuz::jit::emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "main");
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.value, Value::Char('猫'));
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn native_dispatcher_round_trips_char_arguments_and_results() {
    let m = module("func next(value char) char{return char(int(value)+1);}func main(){next('A');}");
    let next = m.functions.iter().position(|f| f.name == "next").unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let mut steps = 0;
    let value = dispatcher
        .call(&m, next, &[Value::Char('A')], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(value, Value::Char('B'));
    assert!(steps > 0);
    let mut steps = 0;
    let wrong = dispatcher
        .call(
            &m,
            next,
            &[Value::Int {
                value: 65,
                bits: 64,
                signed: true,
            }],
            &mut steps,
        )
        .unwrap_err();
    assert!(wrong.message.contains("native argument type mismatch"));
    assert_eq!(steps, 0);
}
#[test]
#[ignore = "requires an actual LLVM provider"]
fn invalid_char_casts_fail_terminally_at_cast_span_without_vm_replay() {
    for source in [
        "func main() char{return char(-1);}",
        "func main() char{return char(55296);}",
        "func main() char{return char(1114112);}",
        "func main() char{return char(uint64(18446744073709551615));}",
    ] {
        let m = module(source);
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains("Unicode scalar"), "{vm}");
        let main = m.functions.iter().find(|f| f.name == "main").unwrap();
        assert!(
            main.code
                .iter()
                .any(|instruction| matches!(instruction.op, Op::Cast { .. })
                    && instruction.span == vm.span),
            "VM cast diagnostic must point at a Cast instruction"
        );
        let native = native::execute(&m).unwrap_err();
        assert!(
            native.message.contains("LLVM: invalid Unicode scalar"),
            "{native}"
        );
        assert_eq!(native.span, vm.span);
    }
    let m = module(
        "func convert(n int) char{return char(n);}func main(){for i in 1..4{var n=65;if i==3{n=55296;}convert(n);}}",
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
    assert!(
        error.message.contains("LLVM: invalid Unicode scalar"),
        "{error}"
    );
    let convert = m.functions.iter().find(|f| f.name == "convert").unwrap();
    let cast_span = convert
        .code
        .iter()
        .find_map(|instruction| {
            matches!(instruction.op, Op::Cast { .. }).then_some(instruction.span)
        })
        .unwrap();
    assert_eq!(error.span, cast_span);
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(
        dispatcher.vm_calls, 2,
        "the first two calls run in the VM; the terminal native failure is not replayed"
    );
    assert_eq!(dispatcher.compilation_failures, 0);
}
