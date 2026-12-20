#![cfg(feature = "llvm-jit")]
use yuz::{
    ast::{Diagnostic, Span},
    jit::{emit, native},
    vm::{
        execute::{self, NativeDispatcher, Options, Value},
        ir::{FORMAT_VERSION, Function, Instruction, Module, Op, ValueType},
        lower,
    },
};
const UNMATCHED: &str = "non-exhaustive match: no arm matched";

fn module(source: &str) -> Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn trap_span(m: &Module, name: &str) -> Span {
    m.functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .code
        .iter()
        .find_map(|instruction| match &instruction.op {
            Op::Trap { .. } => Some(instruction.span),
            _ => None,
        })
        .unwrap()
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn partial_switch_success_runs_native_while_its_caller_stays_vm() {
    let m = module(
        "func partial(value int) int{switch value{case 1:return 11;}return 0;}func main() int{return partial(1);}",
    );
    let partial = m
        .functions
        .iter()
        .position(|f| f.name == "partial")
        .unwrap() as u32;
    let main = m.functions.iter().position(|f| f.name == "main").unwrap() as u32;
    let eligible = emit::eligible_functions(&m).unwrap();
    assert!(eligible.contains(&partial));
    assert!(
        !eligible.contains(&main),
        "a caller of a trap-containing function must stay VM-ineligible"
    );
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let mut steps = 0;
    let value = dispatcher
        .call(
            &m,
            partial,
            &[Value::Int {
                value: 1,
                bits: 64,
                signed: true,
            }],
            &mut steps,
        )
        .unwrap()
        .unwrap();
    assert_eq!(value.as_int(), Some(11));
    assert_eq!(dispatcher.native_calls, 1);
    assert!(steps > 0);
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert_eq!(report.native_calls, 1);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn unmatched_partial_switch_is_terminal_with_exact_message_span_and_no_replay() {
    let m = module(
        "func leaf() int{return 1;}func partial(value int) int{switch value{case 1:return 11;}return 0;}func main(){leaf();partial(2);}",
    );
    let span = trap_span(&m, "partial");
    let expected = Diagnostic::new(UNMATCHED, span);
    assert_eq!(execute::execute(&m).unwrap_err(), expected);
    assert_eq!(native::execute(&m).unwrap_err(), expected);
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let through_vm =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(through_vm, expected);
    assert_eq!(
        dispatcher.native_calls, 2,
        "leaf and the terminal partial trap run natively without VM replay"
    );
    let mut direct = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let mut steps = 0;
    let direct_error = direct
        .call(
            &m,
            m.functions
                .iter()
                .position(|f| f.name == "partial")
                .unwrap() as u32,
            &[Value::Int {
                value: 2,
                bits: 64,
                signed: true,
            }],
            &mut steps,
        )
        .unwrap_err();
    assert_eq!(direct_error, expected);
    assert_eq!(direct.native_calls, 1);
    assert!(steps > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn nested_callers_of_trap_functions_stay_vm_while_trap_target_is_native() {
    let m = module(
        "func partial(value int) int{switch value{case 1:return 11;}return 0;}func outer(value int) int{return partial(value);}func main() int{return outer(1);}",
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    assert_eq!(names, vec!["partial"]);
    let report = native::execute_tiered(
        &m,
        &Options::default(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 8,
        },
        &native::library_path().unwrap(),
    )
    .unwrap();
    let expected = execute::execute(&m).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.value.as_int(), Some(11));
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
    assert_eq!(
        report.vm_calls, 1,
        "outer stays VM-executed; only partial is dispatched natively"
    );
    assert_eq!(report.compilation_failures, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn direct_native_trap_reports_the_instruction_message_and_span() {
    let span = Span::new(3, 9);
    let m = Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "stop".into(),
            params: vec![],
            registers: vec![],
            return_type: ValueType::Unit,
            preserve: vec![],
            span: Span::default(),
            code: vec![Instruction {
                op: Op::Trap {
                    message: "custom trap message".into(),
                },
                span,
            }],
        }],
        layouts: vec![],
    };
    let expected = Diagnostic::new("custom trap message", span);
    assert_eq!(execute::execute(&m).unwrap_err(), expected);
    assert_eq!(emit::eligible_functions(&m).unwrap(), vec![0]);
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let mut steps = 0;
    let error = dispatcher.call(&m, 0, &[], &mut steps).unwrap_err();
    assert_eq!(error, expected);
    assert_eq!(dispatcher.native_calls, 1);
    assert!(steps > 0);
    assert_eq!(native::execute(&m).unwrap_err(), expected);
}
