#![cfg(feature = "llvm-jit")]
use std::path::PathBuf;
use yuz::{
    jit::{emit, native},
    vm::{
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::Module,
        lower,
    },
};

fn module(source: &str) -> Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn library() -> PathBuf {
    native::library_path().unwrap()
}

fn policy(hot_threshold: u64) -> native::TieringPolicy {
    native::TieringPolicy {
        hot_threshold,
        max_compiled_functions: 16,
    }
}

fn eligible_names(module: &Module) -> Vec<String> {
    emit::eligible_functions(module)
        .unwrap()
        .into_iter()
        .map(|id| module.functions[id as usize].name.clone())
        .collect()
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_view_list_slice_index_len_store_and_cast_match_vm() {
    let m = module(
        r#"
        use std.io;
        func window() View[int] {
            const values = [10, 20, 30, 40];
            return values[1:3];
        }
        func whole(values List[int]) View[int] { return values; }
        func sliceView(view View[int], start int, end int) View[int] {
            return view[start:end];
        }
        func at(view View[int], i int) int { return view[i]; }
        func setAt(view View[int], i int, x int) { view[i] = x; }
        func lenOf(view View[int]) int { return view.len(); }
        func strings() View[string] {
            const words = ["a", "猫", "😀"];
            return words[1:3];
        }
        func stringAt(view View[string], i int) string { return view[i]; }
        func setString(view View[string], i int, s string) { view[i] = s; }
        func main() {
            const w = window();
            io.println(w.len());
            io.println(at(w, 0));
            io.println(at(w, 1));
            const base = [1, 2, 3, 4];
            const all = whole(base);
            setAt(all, 1, 20);
            io.println(base[1]);
            const inner = sliceView(w, 1, 2);
            io.println(lenOf(inner));
            io.println(at(inner, 0));
            const ws = strings();
            io.println(stringAt(ws, 0));
            io.println(stringAt(ws, 1));
            setString(ws, 0, "b");
            io.println(stringAt(ws, 0));
        }
    "#,
    );
    let names = eligible_names(&m);
    for expected in [
        "window",
        "whole",
        "sliceView",
        "at",
        "lenOf",
        "strings",
        "stringAt",
    ] {
        assert!(
            names.iter().any(|name| name == expected),
            "view helper {expected} should be native eligible: {names:?}"
        );
    }
    assert!(!names.iter().any(|name| name == "main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "2\n20\n30\n20\n1\n30\n猫\n😀\nb\n");
    assert!(report.native_calls > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_view_retains_backing_receipts_and_releases_on_drop() {
    let m = module(
        r#"
        func make() View[string] {
            const values = ["a", "b"];
            return values[1:2];
        }
        func main() View[string] { return make(); }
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
    assert!(matches!(&execution.value, Value::Slice(_)));
    assert_eq!(execution.value.to_string(), "[b]");
    assert!(
        stats.live_bytes() > 0 && stats.live_allocations() > 0,
        "a returned native View keeps its backing List/String receipts alive"
    );
    drop(execution);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_view_index_and_slice_failures_match_vm_spans_without_replay() {
    let index = module(
        r#"
        func at(view View[int], i int) int { return view[i]; }
        func main() int {
            const values = [1, 2, 3];
            return at(values[:], 9);
        }
    "#,
    );
    assert!(eligible_names(&index).iter().any(|name| name == "at"));
    let vm_error = execute::execute(&index).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&index, &library()).unwrap();
    let native_error = execute::execute_with_native(
        &index,
        &Options::default(),
        &mut dispatcher,
    )
    .unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);

    let slice = module(
        r#"
        func cut(view View[int], start int, end int) View[int] {
            return view[start:end];
        }
        func main() int {
            const values = [1, 2, 3];
            const view View[int] = cut(values, 2, 5);
            return 0;
        }
    "#,
    );
    assert!(eligible_names(&slice).iter().any(|name| name == "cut"));
    let vm_error = execute::execute(&slice).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&slice, &library()).unwrap();
    let native_error = execute::execute_with_native(
        &slice,
        &Options::default(),
        &mut dispatcher,
    )
    .unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_view_hot_loop_osr_matches_vm_sync_and_async() {
    let m = module(
        r#"
        use std.io;
        func window() View[int] {
            const values = [1, 2, 3, 4, 5, 6, 7, 8];
            return values[0:8];
        }
        func sum(view View[int], n int) int {
            var total = 0;
            for i in 0..n {
                const idx = i % view.len();
                total += view[idx];
            }
            return total;
        }
        func main() {
            const view = window();
            io.println(sum(view, 100000));
        }
    "#,
    );
    let tiering = policy(4);
    let expected = execute::execute(&m).unwrap();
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

fn helper_module(source: &str) -> Module {
    module(source)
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
fn synthetic_view_store_index_mutates_backing_and_reports_bounds() {
    use yuz::{
        ast::Span,
        vm::ir::{FORMAT_VERSION, Function, FunctionId, Instruction, Op, Parameter, ValueType},
    };
    let source = helper_module(
        "func main() View[int] { const values = [1, 2, 3]; return values[:]; }",
    );
    let view = execute::execute(&source).unwrap().value;
    assert!(matches!(&view, Value::Slice(_)));
    let slice_type = ValueType::Slice {
        element: Box::new(ValueType::int()),
    };
    let integer = ValueType::int();
    let store_and_first = Function {
        name: "storeAndFirst".into(),
        params: vec![
            Parameter {
                ty: slice_type.clone(),
                mutable: false,
            },
            Parameter {
                ty: integer.clone(),
                mutable: false,
            },
            Parameter {
                ty: integer.clone(),
                mutable: false,
            },
        ],
        registers: vec![
            slice_type.clone(),
            integer.clone(),
            integer.clone(),
            integer.clone(),
        ],
        return_type: integer.clone(),
        preserve: vec![0, 1, 2],
        span: Span::default(),
        code: vec![
            Instruction {
                op: Op::StoreIndex {
                    base: 0,
                    index: 1,
                    value: 2,
                },
                span: Span::default(),
            },
            Instruction {
                op: Op::Index {
                    dst: 3,
                    base: 0,
                    index: 1,
                },
                span: Span::default(),
            },
            Instruction {
                op: Op::Return { src: 3 },
                span: Span::default(),
            },
        ],
    };
    let entry = Function {
        name: "main".into(),
        params: vec![],
        registers: vec![ValueType::Unit],
        return_type: ValueType::Unit,
        preserve: vec![],
        span: Span::default(),
        code: vec![Instruction {
            op: Op::Constant {
                dst: 0,
                value: yuz::vm::ir::Constant::Unit,
            },
            span: Span::default(),
        }, Instruction {
            op: Op::Return { src: 0 },
            span: Span::default(),
        }],
    };
    let synthetic = Module {
        version: FORMAT_VERSION,
        entry: 1,
        functions: vec![store_and_first, entry],
        layouts: Vec::new(),
    };
    assert_eq!(
        emit::eligible_functions(&synthetic).unwrap(),
        vec![0 as FunctionId, 1 as FunctionId]
    );
    let mut dispatcher = native::Dispatcher::new(&synthetic, &library()).unwrap();
    let mut steps = 0;
    let stored = dispatcher
        .call(
            &synthetic,
            0,
            &[view.clone(), int_value(1), int_value(9)],
            &mut steps,
        )
        .unwrap()
        .unwrap();
    assert_eq!(stored.to_string(), "9");
    assert_eq!(view.to_string(), "[1, 9, 3]");
    let error = dispatcher
        .call(
            &synthetic,
            0,
            &[view.clone(), int_value(7), int_value(9)],
            &mut steps,
        )
        .unwrap_err();
    assert_eq!(
        error.message.replacen("LLVM: ", "", 1),
        "index out of bounds"
    );
    drop(view);
}
