#![cfg(feature = "llvm-jit")]

use yuz::{
    jit::{emit, native},
    vm::{
        execute::{self, NativeDispatcher, Value},
        ir::{Module, Op},
        lower,
    },
};

fn module(source: &str) -> Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn native_scalar_switches_keep_order_exact_integer_patterns_and_vm_results() {
    let m = module(
        r#"
        func choose(value int) int {
            switch value {case 1:return 7;case 1:return 99;default:return 9;}
        }
        func flag(value bool) int {
            switch value {case true:return 2;case false:return 3;}
        }
        func narrow(value int8) int8 {
            switch value {case 255:return 1;case 127:return 2;default:return 3;}
        }
        func unsignedChoice(value uint64) uint64 {
            switch value {case -1:return 1;case 0:return 2;default:return value;}
        }
        func main() {
            var total=0;
            for index in 0..128 {total+=choose(index);total+=flag(index==1);}
            assert_eq(total,1533);
            assert_eq(narrow(int8(127)),int8(2));
            assert_eq(unsignedChoice(uint64(18446744073709551615)),uint64(18446744073709551615));
            std.io.println(total);
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 4);
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 4);
    assert!(report.native_calls >= 258);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY or llvm-static"]
fn partial_switch_traps_stay_terminal_without_native_replay() {
    let m = module(
        "func leaf() int{return 1;}func partial(value int) int{switch value{case 1:return 11;}return 0;}func main(){assert_eq(leaf(),1);assert_eq(partial(1),11);}",
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    assert_eq!(eligible.len(), 2);
    assert!(names.contains(&"leaf"));
    assert!(names.contains(&"partial"));
    assert!(
        !names.contains(&"main"),
        "a caller of a trap-containing function stays VM-ineligible"
    );
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 2);
    assert_eq!(
        report.native_calls, 2,
        "VM main dispatches leaf and partial as two native calls"
    );
    let m = module(
        "func leaf() int{return 1;}func partial(value int) int{switch value{case 1:return 11;}return 0;}func main(){leaf();partial(2);}",
    );
    let partial = m.functions.iter().find(|f| f.name == "partial").unwrap();
    let trap_span = partial
        .code
        .iter()
        .find_map(|instruction| match &instruction.op {
            Op::Trap { .. } => Some(instruction.span),
            _ => None,
        })
        .unwrap();
    let vm = execute::execute(&m).unwrap_err();
    assert_eq!(vm.message, "non-exhaustive match: no arm matched");
    assert_eq!(vm.span, trap_span);
    let error = native::execute_report(&m, &Default::default())
        .err()
        .unwrap();
    assert_eq!(error.message, "non-exhaustive match: no arm matched");
    assert_eq!(error.span, trap_span);
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let through_vm =
        execute::execute_with_native(&m, &Default::default(), &mut dispatcher).unwrap_err();
    assert_eq!(through_vm.message, "non-exhaustive match: no arm matched");
    assert_eq!(through_vm.span, trap_span);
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
    assert_eq!(direct_error.message, "non-exhaustive match: no arm matched");
    assert_eq!(direct_error.span, trap_span);
    assert_eq!(direct.native_calls, 1);
    assert!(steps > 0);
}
