#![cfg(feature = "llvm-jit")]
use std::path::PathBuf;
use yuz::{
    ast::{BinaryOp as B, Span},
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

fn array_type(element: ValueType, len: usize) -> ValueType {
    ValueType::Array {
        element: Box::new(element),
        len,
    }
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
fn native_array_literal_params_views_and_index_match_vm() {
    let m = module(
        r#"
        use std.io;
        func literal() Array[int, 3] { return Array[int, 3]([4, 5, 6]); }
        func first(a Array[int, 3]) int { return a[0]; }
        func second(a Array[int, 3]) int { return a[1]; }
        func viaView(a Array[int, 3]) int {
            const view View[int] = a[:];
            return view[2];
        }
        func viewWhole(a Array[int, 3]) View[int] { return a; }
        func stringFirst(a Array[string, 2]) string { return a[1]; }
        func main() {
            const a = literal();
            io.println(a.len());
            io.println(first(a));
            io.println(second(a));
            io.println(viaView(a));
            const vs = viewWhole(a);
            io.println(vs.len());
            io.println(stringFirst(Array[string, 2](["x", "猫"])));
        }
    "#,
    );
    let names = eligible_names(&m);
    for expected in [
        "literal",
        "first",
        "second",
        "viaView",
        "viewWhole",
        "stringFirst",
    ] {
        assert!(
            names.iter().any(|name| name == expected),
            "array helper {expected} should be native eligible: {names:?}"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "3\n4\n5\n6\n3\n猫\n");
    assert!(report.native_calls > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_array_allocations_charge_vm_memory_stats_and_limits() {
    let m = module(
        r#"
        func make() Array[int, 3] { return Array[int, 3]([1, 2, 3]); }
        func main() Array[int, 3] { return make(); }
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
    assert_eq!(execution.value.to_string(), "[1, 2, 3]");
    assert!(stats.live_bytes() > 0 && stats.live_allocations() > 0);
    drop(execution);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );

    let options = Options {
        limits: ResourceLimits {
            collection_elements: Some(2),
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
fn native_array_index_bounds_failure_matches_vm() {
    let m = module(
        r#"
        func at(a Array[int, 3], i int) int { return a[i]; }
        func main() int {
            const values = Array[int, 3]([1, 2, 3]);
            return at(values, 9);
        }
    "#,
    );
    assert!(eligible_names(&m).iter().any(|name| name == "at"));
    let vm_error = execute::execute(&m).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let native_error =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn synthetic_array_entry_copy_store_clone_and_bounds_semantics() {
    let int_ty = ValueType::int();
    let array = array_type(int_ty.clone(), 3);
    let make_and_set = function(
        vec![int_ty.clone()],
        vec![int_ty.clone(), array.clone(), int_ty.clone()],
        array.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(1),
            },
            Op::Array {
                dst: 1,
                values: vec![2, 2, 2],
            },
            Op::StoreIndex {
                base: 1,
                index: 2,
                value: 0,
            },
            Op::Return { src: 1 },
        ],
    );
    let mutate_and_read = function(
        vec![array.clone(), int_ty.clone(), int_ty.clone()],
        vec![
            array.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::StoreIndex {
                base: 0,
                index: 1,
                value: 2,
            },
            Op::Index {
                dst: 3,
                base: 0,
                index: 1,
            },
            Op::Return { src: 3 },
        ],
    );
    let copy_isolated = function(
        vec![array.clone()],
        vec![
            array.clone(),
            array.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(9),
            },
            Op::Copy { dst: 1, src: 0 },
            Op::StoreIndex {
                base: 1,
                index: 2,
                value: 3,
            },
            Op::Index {
                dst: 4,
                base: 0,
                index: 2,
            },
            Op::Index {
                dst: 5,
                base: 1,
                index: 2,
            },
            Op::Binary {
                dst: 6,
                op: B::Add,
                left: 4,
                right: 5,
            },
            Op::Return { src: 6 },
        ],
    );
    let get_at = function(
        vec![array.clone(), int_ty.clone()],
        vec![array.clone(), int_ty.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::Index {
                dst: 2,
                base: 0,
                index: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let mut m = ir_module(vec![
        make_and_set,
        mutate_and_read,
        copy_isolated,
        get_at,
        unit_entry(),
    ]);
    m.entry = 4;
    assert_eq!(emit::eligible_functions(&m).unwrap(), vec![0, 1, 2, 3, 4]);
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let mut steps = 0;
    let created = dispatcher
        .call(&m, 0, &[int_value(9)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(created.to_string(), "[1, 9, 1]");
    let mutated = dispatcher
        .call(
            &m,
            1,
            &[created.clone(), int_value(1), int_value(7)],
            &mut steps,
        )
        .unwrap()
        .unwrap();
    assert_eq!(mutated.to_string(), "7");
    assert_eq!(
        created.to_string(),
        "[1, 9, 1]",
        "array parameter entry clone isolates callee mutation from the caller"
    );
    let isolated = dispatcher
        .call(&m, 2, &[created.clone()], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(isolated.to_string(), "10");
    let read = dispatcher
        .call(&m, 3, &[created.clone(), int_value(1)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(read.to_string(), "9");
    let error = dispatcher
        .call(&m, 3, &[created.clone(), int_value(9)], &mut steps)
        .unwrap_err();
    assert_eq!(
        error.message.replacen("LLVM: ", "", 1),
        "index out of bounds"
    );
}

fn policy(hot_threshold: u64) -> native::TieringPolicy {
    native::TieringPolicy {
        hot_threshold,
        max_compiled_functions: 16,
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_array_hot_loop_osr_matches_vm_sync_and_async() {
    let m = module(
        r#"
        use std.io;
        func sum(a Array[int, 8], n int) int {
            var total = 0;
            for i in 0..n {
                const idx = i % a.len();
                total += a[idx];
            }
            return total;
        }
        func main() {
            const values = Array[int, 8]([1, 2, 3, 4, 5, 6, 7, 8]);
            io.println(sum(values, 100000));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "sum");
    let expected = execute::execute(&m).unwrap();
    let tiering = policy(4);
    let sync = native::execute_tiered(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert!(sync.native_calls > 0);
    assert_eq!(sync.compilation_failures, 0);
    let async_report =
        native::execute_tiered_async(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(async_report.execution, expected);
    assert!(async_report.native_calls > 0);
    assert_eq!(async_report.compilation_failures, 0);
}
