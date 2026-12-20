#![cfg(feature = "llvm-jit")]
use std::path::PathBuf;
use yuz::{
    ast::Span,
    jit::{emit, native},
    vm::{
        execute::{self, MemoryStats, NativeDispatcher, Options, ResourceLimits, Value},
        ir::*,
        lower,
    },
};

fn module(source: &str) -> Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn library() -> PathBuf {
    native::library_path().unwrap()
}

fn eligible_names(module: &Module) -> Vec<String> {
    emit::eligible_functions(module)
        .unwrap()
        .into_iter()
        .map(|id| module.functions[id as usize].name.clone())
        .collect()
}

fn function(
    params: Vec<ValueType>,
    registers: Vec<ValueType>,
    ret: ValueType,
    ops: Vec<Op>,
) -> Function {
    let preserve = (0..params.len() as Register).collect();
    Function {
        name: "synthetic".into(),
        params: params
            .into_iter()
            .map(|ty| Parameter { ty, mutable: false })
            .collect(),
        registers,
        return_type: ret,
        preserve,
        span: Span::default(),
        code: ops
            .into_iter()
            .map(|op| Instruction {
                op,
                span: Span::default(),
            })
            .collect(),
    }
}

fn ir_module(functions: Vec<Function>) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions,
        layouts: Vec::new(),
    }
}

fn unit_entry() -> Function {
    function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Return { src: 0 },
        ],
    )
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_enum_construction_tag_payload_switch_and_copy_match_vm() {
    let m = module(
        r#"
        use std.io;
        enum State { value(int); idle; }
        enum Message { text(string); pair(int, string); empty; }
        func make(n int) State { return State.value(n); }
        func consume(s State) int {
            switch s {
                case State.value(n): return n;
                case State.idle: return 0;
            }
        }
        func message() Message { return Message.text("猫"); }
        func textOf(m Message) string {
            switch m {
                case Message.text(s): return s;
                case Message.pair(n, s): return s;
                case Message.empty: return "";
            }
        }
        func main() {
            const s = make(7);
            assert_eq(s, State.value(7));
            io.println(consume(s));
            io.println(consume(State.idle));
            io.println(textOf(message()));
        }
    "#,
    );
    let names = eligible_names(&m);
    for expected in ["make", "consume", "message", "textOf"] {
        assert!(
            names.iter().any(|name| name == expected),
            "enum helper {expected} should be native eligible: {names:?}"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "7\n0\n猫\n");
    assert!(report.native_calls > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_enum_allocations_charge_vm_memory_stats_and_limits() {
    let m = module(
        r#"
        enum Data { value(int, string); empty; }
        func make() Data { return Data.value(1, "a"); }
        func main() Data { return make(); }
    "#,
    );
    assert!(eligible_names(&m).iter().any(|name| name == "make"));
    let stats = MemoryStats::default();
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let execution = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut dispatcher,
        &stats,
    )
    .unwrap();
    assert!(dispatcher.native_calls > 0);
    assert!(matches!(&execution.value, Value::Enum(_)));
    assert!(stats.live_bytes() > 0 && stats.live_allocations() > 0);
    drop(execution);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );

    let options = Options {
        limits: ResourceLimits {
            heap_bytes: Some(1),
            ..ResourceLimits::default()
        },
        ..Options::default()
    };
    let vm_error = execute::execute_with_options(&m, &options).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let stats = MemoryStats::default();
    let native_error = execute::execute_with_native_and_memory_stats(
        &m,
        &options,
        &mut dispatcher,
        &stats,
    )
    .unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn synthetic_enum_tag_payload_copy_clone_and_mismatch() {
    let source = module(
        "enum State { value(int); other(int); } func main() State { return State.value(7); }",
    );
    let value = execute::execute(&source).unwrap().value;
    assert!(matches!(&value, Value::Enum(_)));
    let int_ty = ValueType::int();
    let enum_ty = ValueType::Enum {
        symbol: 0,
        name: "State".into(),
        arguments: vec![],
        variants: vec![
            EnumVariant {
                name: "value".into(),
                payload: vec![int_ty.clone()],
            },
            EnumVariant {
                name: "other".into(),
                payload: vec![int_ty.clone()],
            },
        ],
    };
    let tag_fn = function(
        vec![enum_ty.clone()],
        vec![enum_ty.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::EnumTag {
                dst: 1,
                src: 0,
            },
            Op::Return { src: 1 },
        ],
    );
    let payload_fn = function(
        vec![enum_ty.clone()],
        vec![enum_ty.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::EnumPayload {
                dst: 1,
                src: 0,
                tag: 0,
                index: 0,
            },
            Op::Return { src: 1 },
        ],
    );
    let wrong_tag = function(
        vec![enum_ty.clone()],
        vec![enum_ty.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::EnumPayload {
                dst: 1,
                src: 0,
                tag: 1,
                index: 0,
            },
            Op::Return { src: 1 },
        ],
    );
    let clone_fn = function(
        vec![enum_ty.clone()],
        vec![enum_ty.clone(), enum_ty.clone()],
        enum_ty.clone(),
        vec![Op::Clone { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let copy_read = function(
        vec![enum_ty.clone()],
        vec![
            enum_ty.clone(),
            enum_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::Copy { dst: 1, src: 0 },
            Op::EnumPayload {
                dst: 2,
                src: 0,
                tag: 0,
                index: 0,
            },
            Op::EnumPayload {
                dst: 3,
                src: 1,
                tag: 0,
                index: 0,
            },
            Op::Binary {
                dst: 4,
                op: yuz::ast::BinaryOp::Add,
                left: 2,
                right: 3,
            },
            Op::Return { src: 4 },
        ],
    );
    let mut m = ir_module(vec![
        tag_fn,
        payload_fn,
        wrong_tag,
        clone_fn,
        copy_read,
        unit_entry(),
    ]);
    m.entry = 5;
    assert_eq!(emit::eligible_functions(&m).unwrap(), vec![0, 1, 2, 3, 4, 5]);
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let mut steps = 0;
    let tag = dispatcher
        .call(&m, 0, &[value.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(tag.to_string(), "0");
    let payload = dispatcher
        .call(&m, 1, &[value.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(payload.to_string(), "7");
    let error = dispatcher
        .call(&m, 2, &[value.clone()], &mut steps)
        .unwrap_err();
    assert_eq!(
        error.message.replacen("LLVM: ", "", 1),
        "enum payload tag mismatch"
    );
    let cloned = dispatcher
        .call(&m, 3, &[value.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(cloned.to_string(), value.to_string());
    let sum = dispatcher
        .call(&m, 4, &[value.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(sum.to_string(), "14");
}
