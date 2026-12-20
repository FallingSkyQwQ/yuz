use yuz::ast::{BinaryOp, Span};
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Options, ResourceLimits, Value},
    ir::*,
    verify,
};
const MIB: usize = 1024 * 1024;
fn ins(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::default(),
    }
}
fn function(types: Vec<ValueType>, ret: ValueType, code: Vec<Op>) -> Function {
    Function {
        name: "main".into(),
        params: vec![],
        return_type: ret,
        registers: types,
        code: code.into_iter().map(ins).collect(),
        preserve: vec![],
        span: Span::default(),
    }
}
fn module(f: Function) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![f],
        layouts: Vec::new(),
    }
}
fn integer(dst: Register, value: u64) -> Op {
    Op::Constant {
        dst,
        value: Constant::Int(value),
    }
}
fn text(dst: Register, value: String) -> Op {
    Op::Constant {
        dst,
        value: Constant::String(value),
    }
}
fn unit(dst: Register) -> Op {
    Op::Constant {
        dst,
        value: Constant::Unit,
    }
}

#[test]
fn defaults_contain_no_execution_resource_quotas() {
    assert_eq!(Options::default().call_depth_limit, None);
    assert_eq!(Options::default().limits, ResourceLimits::default());
    assert_eq!(
        ResourceLimits::default(),
        ResourceLimits {
            heap_bytes: None,
            collection_elements: None,
            string_bytes: None,
            output_bytes: None,
            live_slots: None,
            control_records: None,
        }
    );
}
#[test]
fn strings_output_and_live_heap_cross_the_previous_ceilings_and_refund() {
    let array = ValueType::Array {
        element: Box::new(ValueType::String),
        len: 4,
    };
    let m = module(function(
        vec![ValueType::String; 4]
            .into_iter()
            .chain([array.clone()])
            .collect(),
        array,
        vec![
            text(0, "a".repeat(17 * MIB)),
            text(1, "b".repeat(17 * MIB)),
            text(2, "c".repeat(17 * MIB)),
            text(3, "d".repeat(17 * MIB)),
            Op::Array {
                dst: 4,
                values: vec![0, 1, 2, 3],
            },
            Op::Return { src: 4 },
        ],
    ));
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap();
    assert!(stats.live_bytes() > 64 * MIB);
    assert_eq!(result.value.elements().unwrap().len(), 4);
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let m = module(function(
        vec![ValueType::String, ValueType::Unit],
        ValueType::Unit,
        vec![
            text(0, "x".repeat(9 * MIB)),
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Print,
                args: vec![0],
            },
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Print,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    let result = execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap();
    assert_eq!(result.stdout.len(), 18 * MIB);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn list_growth_crosses_one_million_elements_without_reference() {
    let m = module(function(
        vec![
            ValueType::List {
                element: Box::new(ValueType::int()),
            },
            ValueType::int(),
            ValueType::int(),
            ValueType::int(),
            ValueType::Unit,
            ValueType::Bool,
        ],
        ValueType::int(),
        vec![
            Op::List {
                dst: 0,
                values: vec![],
            },
            integer(1, 0),
            integer(2, 1_048_577),
            integer(3, 1),
            Op::Push {
                dst: 4,
                base: 0,
                value: 3,
            },
            Op::Binary {
                dst: 1,
                op: BinaryOp::Add,
                left: 1,
                right: 3,
            },
            Op::Binary {
                dst: 5,
                op: BinaryOp::Lt,
                left: 1,
                right: 2,
            },
            Op::Branch {
                condition: 5,
                if_true: 4,
                if_false: 8,
            },
            Op::Len { dst: 1, base: 0 },
            Op::Return { src: 1 },
        ],
    ));
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap();
    assert_eq!(result.value.as_int(), Some(1_048_577));
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn explicit_activations_cross_old_frame_and_total_slot_caps() {
    let mut types = vec![ValueType::int(); 20];
    types.push(ValueType::Bool);
    let mut recursive = function(
        types,
        ValueType::int(),
        vec![
            integer(1, 0),
            integer(2, 1),
            Op::Binary {
                dst: 20,
                op: BinaryOp::Eq,
                left: 0,
                right: 1,
            },
            Op::Branch {
                condition: 20,
                if_true: 7,
                if_false: 4,
            },
            Op::Binary {
                dst: 3,
                op: BinaryOp::Sub,
                left: 0,
                right: 2,
            },
            Op::Call {
                dst: 4,
                function: 1,
                args: vec![3],
            },
            Op::Return { src: 4 },
            Op::Return { src: 0 },
        ],
    );
    recursive.params.push(Parameter {
        ty: ValueType::int(),
        mutable: false,
    });
    recursive.name = "recurse".into();
    let mut m = module(function(
        vec![ValueType::int(); 2],
        ValueType::int(),
        vec![
            integer(0, 66_000),
            Op::Call {
                dst: 1,
                function: 1,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    m.functions.push(recursive);
    assert_eq!(execute::execute(&m).unwrap().value.as_int(), Some(0));
    let options = Options {
        call_depth_limit: Some(32),
        ..Default::default()
    };
    assert!(
        execute::execute_with_options(&m, &options)
            .unwrap_err()
            .message
            .contains("call depth")
    );
    let options = Options {
        limits: ResourceLimits {
            live_slots: Some(20),
            ..Default::default()
        },
        ..Default::default()
    };
    assert!(
        execute::execute_with_options(&m, &options)
            .unwrap_err()
            .message
            .contains("live register")
    );
}
#[test]
fn finite_defer_registrations_cross_old_control_record_cap() {
    let m = module(function(
        vec![ValueType::int(); 3]
            .into_iter()
            .chain([ValueType::Unit, ValueType::Bool])
            .collect(),
        ValueType::Unit,
        vec![
            Op::ScopeEnter {
                end: 9,
                owned: vec![0, 1, 2, 4],
            },
            integer(0, 0),
            integer(1, 65_537),
            integer(2, 1),
            Op::Defer {
                end: 5,
                captures: vec![],
            },
            Op::CleanupEnd,
            Op::Binary {
                dst: 0,
                op: BinaryOp::Add,
                left: 0,
                right: 2,
            },
            Op::Binary {
                dst: 4,
                op: BinaryOp::Lt,
                left: 0,
                right: 1,
            },
            Op::Branch {
                condition: 4,
                if_true: 4,
                if_false: 9,
            },
            Op::ScopeExit,
            unit(3),
            Op::Return { src: 3 },
        ],
    ));
    assert_eq!(execute::execute(&m).unwrap().value, Value::Unit);
    let options = Options {
        limits: ResourceLimits {
            control_records: Some(32),
            ..Default::default()
        },
        ..Default::default()
    };
    assert!(
        execute::execute_with_options(&m, &options)
            .unwrap_err()
            .message
            .contains("control record")
    );
}
#[test]
fn oversized_native_string_is_a_valid_result_not_a_type_mismatch() {
    struct Native;
    impl NativeDispatcher for Native {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, yuz::ast::Diagnostic> {
            Ok(Some(Value::String(std::rc::Rc::new(
                "x".repeat(17 * MIB).into(),
            ))))
        }
    }
    let mut m = module(function(
        vec![ValueType::String],
        ValueType::String,
        vec![
            Op::Call {
                dst: 0,
                function: 1,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    ));
    m.functions.push(function(
        vec![ValueType::String],
        ValueType::String,
        vec![text(0, "vm".into()), Op::Return { src: 0 }],
    ));
    let result = execute::execute_with_native(&m, &Options::default(), &mut Native).unwrap();
    let Value::String(value) = result.value else {
        panic!("string expected")
    };
    assert_eq!(value.len(), 17 * MIB);
}
#[test]
fn explicitly_bounded_failures_refund_and_address_overflow_still_rejects() {
    let m = module(function(
        vec![ValueType::String],
        ValueType::String,
        vec![text(0, "hello".into()), Op::Return { src: 0 }],
    ));
    for limits in [
        ResourceLimits {
            heap_bytes: Some(1),
            ..Default::default()
        },
        ResourceLimits {
            string_bytes: Some(1),
            ..Default::default()
        },
    ] {
        let stats = MemoryStats::default();
        assert!(
            execute::execute_with_memory_stats(
                &m,
                &Options {
                    limits,
                    ..Default::default()
                },
                &stats
            )
            .is_err()
        );
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
    let mut bad = m;
    bad.functions[0].registers[0] = ValueType::Array {
        element: Box::new(ValueType::int()),
        len: usize::MAX,
    };
    assert!(
        verify::verify(&bad)
            .unwrap_err()
            .message
            .contains("addressable")
    );
}

#[test]
fn files_and_resources_cross_old_string_cap_with_exact_receipts() {
    let stats = MemoryStats::default();
    let checked = yuz::compile_checked(
        "func main() string throws{return try std.resource.readText(\"large\");}",
    )
    .unwrap();
    let m = yuz::vm::lower::lower_checked(&checked, "main").unwrap();
    let resources = std::collections::BTreeMap::from([("large".into(), vec![b'x'; 17 * MIB])]);
    let result = execute::execute_with_resources_and_memory_stats(
        &m,
        &Options::default(),
        &resources,
        &stats,
    )
    .unwrap();
    let Value::String(text) = &result.value else {
        panic!()
    };
    assert_eq!(text.len(), 17 * MIB);
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("unbounded-readtext-{}.txt", std::process::id()));
    std::fs::write(&path, &resources["large"]).unwrap();
    let key = path.to_string_lossy().replace('\\', "/");
    let source = format!("func main() string throws{{return try std.fs.readText(\"{key}\");}}");
    let checked = yuz::compile_checked(&source).unwrap();
    let m = yuz::vm::lower::lower_checked(&checked, "main").unwrap();
    let result = execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap();
    let Value::String(text) = &result.value else {
        panic!()
    };
    assert_eq!(text.len(), 17 * MIB);
    drop(result);
    std::fs::remove_file(path).unwrap();
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
