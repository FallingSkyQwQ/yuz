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

fn int_value(value: i64) -> Value {
    Value::Int {
        value: value as u64,
        bits: 64,
        signed: true,
    }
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
fn native_struct_construction_fields_copy_clone_and_equality_match_vm() {
    let m = module(
        r#"
        use std.io;
        struct Point { x int; y int; }
        struct Label { name string; count int; }
        func point() Point { return Point{x: 3, y: 4}; }
        func sum(p Point) int { return p.x + p.y; }
        func label() Label { return Label{name: "猫", count: 2}; }
        func labelName(l Label) string { return l.name; }
        func copyPoint(p Point) int {
            const q = p;
            return q.x * 10 + p.y;
        }
        func main() {
            const p = point();
            assert_eq(p, Point{x: 3, y: 4});
            io.println(p.x);
            io.println(p.y);
            io.println(sum(p));
            const l = label();
            io.println(l.name);
            io.println(labelName(l));
            io.println(copyPoint(p));
        }
    "#,
    );
    let names = eligible_names(&m);
    for expected in [
        "point",
        "sum",
        "label",
        "labelName",
        "copyPoint",
    ] {
        assert!(
            names.iter().any(|name| name == expected),
            "struct helper {expected} should be native eligible: {names:?}"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "3\n4\n7\n猫\n猫\n34\n");
    assert!(report.native_calls > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_struct_allocations_charge_vm_memory_stats_and_limits() {
    let m = module(
        r#"
        struct Point { x int; name string; }
        func make() Point { return Point{x: 1, name: "a"}; }
        func main() Point { return make(); }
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
    assert!(matches!(&execution.value, Value::Struct(_)));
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
fn synthetic_struct_store_copy_isolation_and_entry_copy() {
    let source = module("struct Point { x int; y int; } func main() Point { return Point{x: 1, y: 2}; }");
    let point = execute::execute(&source).unwrap().value;
    assert!(matches!(&point, Value::Struct(_)));
    let point_ty = ValueType::Struct {
        symbol: 0,
        name: "Point".into(),
        arguments: vec![],
        fields: vec![
            StructField {
                name: "x".into(),
                ty: ValueType::int(),
            },
            StructField {
                name: "y".into(),
                ty: ValueType::int(),
            },
        ],
    };
    let int_ty = ValueType::int();
    let store_and_get = function(
        vec![point_ty.clone(), int_ty.clone()],
        vec![point_ty.clone(), int_ty.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::StoreField {
                base: 0,
                field: 0,
                value: 1,
            },
            Op::Field {
                dst: 2,
                base: 0,
                field: 0,
            },
            Op::Return { src: 2 },
        ],
    );
    let make_and_set = function(
        vec![int_ty.clone()],
        vec![int_ty.clone(), point_ty.clone(), int_ty.clone()],
        point_ty.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(2),
            },
            Op::Struct {
                dst: 1,
                values: vec![0, 2],
            },
            Op::StoreField {
                base: 1,
                field: 1,
                value: 0,
            },
            Op::Return { src: 1 },
        ],
    );
    let copy_isolated = function(
        vec![point_ty.clone()],
        vec![
            point_ty.clone(),
            point_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(9),
            },
            Op::Copy { dst: 1, src: 0 },
            Op::StoreField {
                base: 1,
                field: 0,
                value: 2,
            },
            Op::Field {
                dst: 3,
                base: 0,
                field: 0,
            },
            Op::Field {
                dst: 4,
                base: 1,
                field: 0,
            },
            Op::Binary {
                dst: 5,
                op: yuz::ast::BinaryOp::Add,
                left: 3,
                right: 4,
            },
            Op::Return { src: 5 },
        ],
    );
    let mut m = ir_module(vec![
        store_and_get,
        make_and_set,
        copy_isolated,
        unit_entry(),
    ]);
    m.entry = 3;
    assert_eq!(emit::eligible_functions(&m).unwrap(), vec![0, 1, 2, 3]);
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let mut steps = 0;
    let stored = dispatcher
        .call(&m, 0, &[point.clone(), int_value(7)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(stored.to_string(), "7");
    assert_eq!(
        point.to_string(),
        "Point { x: 1, y: 2 }",
        "struct parameter entry clone isolates callee mutation"
    );
    let created = dispatcher
        .call(&m, 1, &[int_value(5)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(created.to_string(), "Point { x: 5, y: 5 }");
    let isolated = dispatcher
        .call(&m, 2, &[point.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(isolated.to_string(), "10");
    assert_eq!(point.to_string(), "Point { x: 1, y: 2 }");
}
