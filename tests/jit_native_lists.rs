#![cfg(feature = "llvm-jit")]
use std::{path::PathBuf, rc::Rc};
use yuz::{
    ast::Span,
    jit::{emit, native},
    vm::{
        execute::{
            self, HeapString, MemoryStats, NativeDispatcher, Options, ResourceLimits, Value,
        },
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

fn policy(hot_threshold: u64) -> native::TieringPolicy {
    native::TieringPolicy {
        hot_threshold,
        max_compiled_functions: 8,
    }
}

fn int_value(value: i64) -> Value {
    Value::Int {
        value: value as u64,
        bits: 64,
        signed: true,
    }
}

fn string_value(value: &str) -> Value {
    Value::String(Rc::new(HeapString::new(value)))
}

fn list_type(element: ValueType) -> ValueType {
    ValueType::List {
        element: Box::new(element),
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

fn name_id(module: &Module, name: &str) -> FunctionId {
    module
        .functions
        .iter()
        .position(|f| f.name == name)
        .unwrap() as FunctionId
}

fn eligible_names(module: &Module) -> Vec<&str> {
    emit::eligible_functions(module)
        .unwrap()
        .into_iter()
        .map(|id| module.functions[id as usize].name.as_str())
        .collect()
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_int_operations_push_aliases_empty_and_growth_match_vm() {
    let m = module(
        r#"
        use std.io;
        func emptyList() List[int] {
            const values List[int] = [];
            return values;
        }
        func literal() List[int] { return [1, 2, 3]; }
        func identity(values List[int]) List[int] { return values; }
        func length(values List[int]) int { return values.len(); }
        func at(values List[int], i int) int { return values[i]; }
        func pushId(values List[int], v int) int {
            values.push(v);
            return values.len();
        }
        func sum(values List[int]) int {
            var total = 0;
            for i in 0..values.len() {
                total += values[i];
            }
            return total;
        }
        func aliasAndPush(values List[int], n int) int {
            const alias = values;
            for i in 0..n {
                values.push(i);
            }
            return alias.len() + alias[n - 1];
        }
        func direct(values List[int]) List[int] {
            const copy = identity(values);
            return copy;
        }
        func main() {
            const empty = emptyList();
            io.println(empty.len());
            empty.push(7);
            io.println(empty.len());
            io.println(empty[0]);
            const values = literal();
            io.println(length(values));
            io.println(at(values, 1));
            io.println(sum(values));
            io.println(pushId(values, 9));
            io.println(at(values, 3));
            io.println(sum(values));
            const alias = direct(values);
            io.println(alias.len());
            const grown = emptyList();
            const grownAlias = grown;
            io.println(aliasAndPush(grown, 80));
            io.println(grown.len());
            io.println(grownAlias.len());
            io.println(grownAlias[79]);
            io.println(grown[0]);
            io.println(grown[79]);
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names = eligible_names(&m);
    for expected in [
        "emptyList",
        "literal",
        "identity",
        "length",
        "at",
        "pushId",
        "sum",
        "aliasAndPush",
        "direct",
    ] {
        assert!(
            names.contains(&expected),
            "List helper {expected} should be native eligible"
        );
    }
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(
        report.native_calls > 0,
        "VM main must call compiled native List kernels"
    );
    assert!(report.execution.stdout.contains("159\n80\n80\n79\n0\n79"));
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_scalar_and_string_elements_match_vm() {
    let m = module(
        r#"
        use std.io;
        func bools(a bool, b bool) List[bool] { return [a, b]; }
        func boolAt(values List[bool], i int) bool { return values[i]; }
        func floats() List[float64] { return [1.5, -2.25]; }
        func floatAt(values List[float64], i int) float64 { return values[i]; }
        func float32s() List[float32] { return [float32(1.25), float32(-2.5)]; }
        func float32At(values List[float32], i int) float32 { return values[i]; }
        func narrows() List[int8] { return [int8(-5), int8(127)]; }
        func narrowAt(values List[int8], i int) int8 { return values[i]; }
        func uints() List[uint16] { return [uint16(0), uint16(65535)]; }
        func uintAt(values List[uint16], i int) uint16 { return values[i]; }
        func chars() List[char] { return ['a', '猫']; }
        func charAt(values List[char], i int) char { return values[i]; }
        func strings() List[string] { return ["dog", "猫", "😀"]; }
        func stringAt(values List[string], i int) string { return values[i]; }
        func upperAt(values List[string], i int) string {
            return std.string.toUpper(values[i]);
        }
        func pushString(values List[string], s string) { values.push(s); }
        func pushAndAlias(values List[string], s string) List[string] {
            const alias = values;
            values.push(s);
            return alias;
        }
        func replaceNarrow(values List[int8], i int, v int8) {
            values.push(v + values[i]);
        }
        func main() {
            const b = bools(true, false);
            io.println(b[0]);
            io.println(boolAt(b, 1));
            io.println(floatAt(floats(), 0));
            io.println(floatAt(floats(), 1));
            io.println(float32At(float32s(), 0));
            io.println(float32At(float32s(), 1));
            io.println(narrowAt(narrows(), 0));
            io.println(narrowAt(narrows(), 1));
            io.println(uintAt(uints(), 0));
            io.println(uintAt(uints(), 1));
            io.println(charAt(chars(), 1));
            const words = strings();
            io.println(words.len());
            io.println(stringAt(words, 1));
            io.println(upperAt(words, 1));
            pushString(words, "!");
            io.println(stringAt(words, 3));
            const more = pushAndAlias(words, "狗");
            io.println(more.len());
            io.println(stringAt(more, 4));
            io.println(stringAt(words, 4));
            const narrowValues = narrows();
            replaceNarrow(narrowValues, 0, int8(1));
            io.println(narrowAt(narrowValues, 2));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names = eligible_names(&m);
    for expected in [
        "bools",
        "boolAt",
        "floats",
        "floatAt",
        "float32s",
        "float32At",
        "narrows",
        "narrowAt",
        "uints",
        "uintAt",
        "chars",
        "charAt",
        "strings",
        "stringAt",
        "upperAt",
        "pushString",
        "pushAndAlias",
        "replaceNarrow",
    ] {
        assert!(
            names.contains(&expected),
            "List element helper {expected} should be native eligible"
        );
    }
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);
}

fn store_module(
    element: ValueType,
    first: Constant,
    second: Constant,
    index: i64,
    replacement: Constant,
) -> Module {
    let list = list_type(element.clone());
    let unit = ValueType::Unit;
    let store = function(
        vec![list.clone(), ValueType::int(), element.clone()],
        vec![
            list.clone(),
            ValueType::int(),
            element.clone(),
            unit.clone(),
        ],
        unit.clone(),
        vec![
            Op::Constant {
                dst: 3,
                value: Constant::Unit,
            },
            Op::StoreIndex {
                base: 0,
                index: 1,
                value: 2,
            },
            Op::Return { src: 3 },
        ],
    );
    let main = function(
        vec![],
        vec![
            list.clone(),
            element.clone(),
            element.clone(),
            ValueType::int(),
            element.clone(),
            list.clone(),
            unit.clone(),
            element.clone(),
        ],
        element,
        vec![
            Op::Constant {
                dst: 1,
                value: first,
            },
            Op::Constant {
                dst: 2,
                value: second,
            },
            Op::List {
                dst: 0,
                values: vec![1, 2],
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(index as u64),
            },
            Op::Constant {
                dst: 4,
                value: replacement,
            },
            Op::Alias { dst: 5, src: 0 },
            Op::Call {
                dst: 6,
                function: 1,
                args: vec![5, 3, 4],
            },
            Op::Index {
                dst: 7,
                base: 0,
                index: 3,
            },
            Op::Return { src: 7 },
        ],
    );
    ir_module(vec![main, store])
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_store_index_matches_vm_for_int_and_string_elements() {
    for (element, first, second, index, replacement, text) in [
        (
            ValueType::int(),
            Constant::Int(1),
            Constant::Int(2),
            1,
            Constant::Int(9),
            "9",
        ),
        (
            ValueType::String,
            Constant::String("a".into()),
            Constant::String("b".into()),
            0,
            Constant::String("猫".into()),
            "猫",
        ),
    ] {
        let m = store_module(element.clone(), first, second, index, replacement);
        let eligible = emit::eligible_functions(&m).unwrap();
        assert_eq!(eligible, vec![1], "only the StoreIndex helper is native");
        let expected = execute::execute(&m).unwrap();
        let report = native::execute_report(&m, &Options::default()).unwrap();
        assert_eq!(report.execution, expected);
        assert_eq!(report.compiled_functions, 1);
        assert_eq!(report.native_calls, 1);
        assert_eq!(report.execution.value.to_string(), text);

        // Direct callers can pass a VM-built List handle and observe the same
        // shared-header mutation through the dispatcher.
        let list_source = if matches!(&element, ValueType::String) {
            "func main() List[string] { return [\"a\", \"b\"]; }"
        } else {
            "func main() List[int] { return [1, 2]; }"
        };
        let Value::List(list) = execute::execute(&module(list_source)).unwrap().value else {
            panic!("list expected");
        };
        let replacement_value = if matches!(&element, ValueType::String) {
            string_value("猫")
        } else {
            int_value(9)
        };
        let args = vec![
            Value::List(Rc::clone(&list)),
            int_value(index),
            replacement_value,
        ];
        let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
        let mut steps = 0;
        let result = dispatcher.call(&m, 1, &args, &mut steps).unwrap().unwrap();
        assert_eq!(result, Value::Unit);
        assert!(args[0].to_string().contains(text));
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_entry_returns_owned_handle_and_identity_balances_rc() {
    let entry = module(
        r#"
        func main() List[string] { return ["猫", "😀"]; }
    "#,
    );
    let eligible = emit::eligible_functions(&entry).unwrap();
    assert_eq!(eligible, vec![entry.entry]);
    let expected = execute::execute(&entry).unwrap();
    let report = native::execute_report(&entry, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
    assert!(matches!(&report.execution.value, Value::List(_)));

    let m = module(
        r#"
        func identity(values List[int]) List[int] { return values; }
        func main() List[int] { return identity([1, 2]); }
    "#,
    );
    let identity = name_id(&m, "identity");
    let Value::List(caller_list) = execute::execute(&m).unwrap().value else {
        panic!("list expected");
    };
    assert_eq!(Rc::strong_count(&caller_list), 1);
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let argument = Value::List(Rc::clone(&caller_list));
    assert_eq!(Rc::strong_count(&caller_list), 2);
    for _ in 0..1000 {
        let mut steps = 0;
        let result = dispatcher
            .call(&m, identity, std::slice::from_ref(&argument), &mut steps)
            .unwrap()
            .unwrap();
        let Value::List(returned) = &result else {
            panic!("list result expected");
        };
        assert!(Rc::ptr_eq(&caller_list, returned));
        assert_eq!(
            Rc::strong_count(&caller_list),
            3,
            "caller list, argument handle, and returned native handle"
        );
        assert!(steps > 0);
        drop(result);
        assert_eq!(
            Rc::strong_count(&caller_list),
            2,
            "dropping the returned handle leaves the caller argument owned"
        );
    }
    drop(argument);
    assert_eq!(Rc::strong_count(&caller_list), 1);

    let looping = module(
        r#"
        use std.io;
        func identity(values List[int]) List[int] { return values; }
        func main() {
            const values = [1, 2, 3];
            var total = 0;
            for i in 0..1000 {
                const alias = identity(values);
                total += alias.len();
            }
            io.println(total);
        }
    "#,
    );
    let eligible = emit::eligible_functions(&looping).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(looping.functions[eligible[0] as usize].name, "identity");
    let expected = execute::execute(&looping).unwrap();
    for _ in 0..2 {
        let report = native::execute_report(&looping, &Options::default()).unwrap();
        assert_eq!(report.execution, expected);
        assert_eq!(report.compiled_functions, 1);
        assert_eq!(report.native_calls, 1000);
    }
}

fn store_failure_module(index: i64) -> Module {
    let int_ty = ValueType::int();
    let int_list = list_type(int_ty.clone());
    let unit = ValueType::Unit;
    let fail = function(
        vec![int_list.clone(), int_ty.clone(), int_ty.clone()],
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            ValueType::String,
            int_list.clone(),
            int_ty.clone(),
            unit.clone(),
        ],
        unit.clone(),
        vec![
            Op::Constant {
                dst: 5,
                value: Constant::Int(1),
            },
            Op::List {
                dst: 4,
                values: vec![5],
            },
            Op::Constant {
                dst: 3,
                value: Constant::String("held".into()),
            },
            Op::StoreIndex {
                base: 0,
                index: 1,
                value: 2,
            },
            Op::Constant {
                dst: 6,
                value: Constant::Unit,
            },
            Op::Return { src: 6 },
        ],
    );
    let main = function(
        vec![],
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_list.clone(),
            unit.clone(),
        ],
        unit,
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 2,
                value: Constant::Int(2),
            },
            Op::List {
                dst: 0,
                values: vec![1, 2],
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(index as u64),
            },
            Op::Constant {
                dst: 4,
                value: Constant::Int(9),
            },
            Op::Alias { dst: 5, src: 0 },
            Op::Call {
                dst: 6,
                function: 1,
                args: vec![5, 3, 4],
            },
            Op::Return { src: 6 },
        ],
    );
    ir_module(vec![main, fail])
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn list_index_failures_map_exact_spans_and_release_live_handles_without_replay() {
    let read_cases = [
        (
            r#"
            use std.io;
            func fail(values List[int], i int) int {
                const held = [10, 20];
                const label = std.string.toUpper("猫");
                return values[i] + held[0] + label.len();
            }
            func main() { fail([1, 2], 5); io.println("done"); }
            "#,
            "index out of bounds",
            "LLVM: index out of bounds",
        ),
        (
            r#"
            use std.io;
            func fail(values List[int], i int) int {
                const held = ["keep", "me"];
                const label = std.string.trim(" 猫 ");
                return values[i] + held.len() + label.len();
            }
            func main() { fail([1, 2], -1); io.println("done"); }
            "#,
            "negative index or slice bound",
            "LLVM: index out of bounds",
        ),
    ];
    for (source, vm_fragment, native_message) in read_cases {
        let m = module(source);
        let eligible = emit::eligible_functions(&m).unwrap();
        let fail = m.functions.iter().position(|f| f.name == "fail").unwrap();
        assert!(
            eligible.contains(&(fail as u32)),
            "List read failure must be native eligible"
        );
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(vm_fragment), "{vm}");
        let actual = native::execute(&m).unwrap_err();
        assert_eq!(actual.span, vm.span, "{actual}");
        assert_eq!(actual.message, native_message);
    }

    let store_cases = [
        (
            store_failure_module(2),
            "index out of bounds",
            "LLVM: index out of bounds",
        ),
        (
            store_failure_module(-1),
            "negative index or slice bound",
            "LLVM: index out of bounds",
        ),
    ];
    for (m, vm_fragment, native_message) in store_cases {
        let eligible = emit::eligible_functions(&m).unwrap();
        assert_eq!(eligible, vec![1]);
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(vm_fragment), "{vm}");
        let actual = native::execute(&m).unwrap_err();
        assert_eq!(actual.span, vm.span, "{actual}");
        assert_eq!(actual.message, native_message);
    }

    // Repeated failing direct native calls must release retained List handles
    // and live local String/List handles without leaking or double-freeing.
    let list_module = module("func main() List[int] { return [1, 2]; }");
    let Value::List(caller_list) = execute::execute(&list_module).unwrap().value else {
        panic!("list expected");
    };
    let argument = Value::List(Rc::clone(&caller_list));
    assert_eq!(Rc::strong_count(&caller_list), 2);
    let read_module = module(read_cases[0].0);
    let read_fail = name_id(&read_module, "fail");
    let mut read_dispatcher = native::Dispatcher::new(&read_module, &library()).unwrap();
    for _ in 0..64 {
        let mut steps = 0;
        let error = read_dispatcher
            .call(
                &read_module,
                read_fail,
                &[argument.clone(), int_value(5)],
                &mut steps,
            )
            .unwrap_err();
        assert_eq!(error.message, "LLVM: index out of bounds");
        assert_eq!(
            Rc::strong_count(&caller_list),
            2,
            "failed read must release its retained List argument"
        );
    }
    let store_module = store_failure_module(2);
    let store_fail = 1;
    let mut store_dispatcher = native::Dispatcher::new(&store_module, &library()).unwrap();
    for _ in 0..64 {
        let mut steps = 0;
        let error = store_dispatcher
            .call(
                &store_module,
                store_fail,
                &[argument.clone(), int_value(2), int_value(9)],
                &mut steps,
            )
            .unwrap_err();
        assert_eq!(error.message, "LLVM: index out of bounds");
        assert_eq!(
            Rc::strong_count(&caller_list),
            2,
            "failed store must release its retained List argument"
        );
    }
    drop(argument);
    assert_eq!(Rc::strong_count(&caller_list), 1);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn list_failure_runs_managed_caller_defer_cleanup_without_replay() {
    let m = module(
        r#"
        func fail(values List[int], i int) int {
            const held = [1, 2];
            const label = std.string.toUpper("猫");
            return values[i] + held[0] + label.len();
        }
        func main() {
            defer { assert(false); }
            try { fail([1, 2], 5); } catch e { panic("incorrect catch"); }
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let fail = name_id(&m, "fail");
    assert!(eligible.contains(&fail));
    let expected = execute::execute(&m).unwrap_err();
    assert!(
        expected.message.contains("assertion failed"),
        "managed caller defer cleanup must run: {expected}"
    );
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(1)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(actual, expected);
    assert!(dispatcher.compiled_functions() >= 1);
    assert!(dispatcher.native_calls >= 1);
    assert_eq!(dispatcher.compilation_failures, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_list_and_string_element_hot_loop_osr_matches_vm_sync_and_async() {
    let m = module(
        r#"
        use std.io;
        func scan(n int) int {
            var numbers = [1, 2, 3];
            var labels = ["a", "猫", "c"];
            var total = 0;
            for i in 0..n {
                const idx = i % numbers.len();
                const number = numbers[idx];
                const label = labels[idx];
                total += number + label.len();
            }
            return total;
        }
        func main() { io.println(scan(100000)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "scan");
    let expected = execute::execute(&m).unwrap();
    let tiering = policy(4);
    let sync = native::execute_tiered(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert_eq!(sync.compiled_functions, 1);
    assert!(sync.native_calls >= 1);
    assert_eq!(sync.vm_calls, 1);
    assert_eq!(sync.compilation_failures, 0);
    assert!(sync.last_compile_error.is_none());
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compiled_functions, 1);
    assert!(asynchronous.native_calls >= 1);
    assert_eq!(asynchronous.vm_calls, 1);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert!(asynchronous.last_compile_error.is_none());
}

fn osr_store_module() -> Module {
    let int_ty = ValueType::int();
    let int_list = list_type(int_ty.clone());
    let hot = function(
        vec![int_list.clone(), int_ty.clone()],
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            ValueType::Bool,
        ],
        int_ty.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 4,
                value: Constant::Int(0),
            },
            Op::Binary {
                dst: 9,
                op: yuz::ast::BinaryOp::Lt,
                left: 2,
                right: 1,
            },
            Op::Branch {
                condition: 9,
                if_true: 5,
                if_false: 14,
            },
            Op::Len { dst: 5, base: 0 },
            Op::Binary {
                dst: 6,
                op: yuz::ast::BinaryOp::Rem,
                left: 2,
                right: 5,
            },
            Op::Index {
                dst: 7,
                base: 0,
                index: 6,
            },
            Op::Binary {
                dst: 8,
                op: yuz::ast::BinaryOp::Add,
                left: 7,
                right: 3,
            },
            Op::StoreIndex {
                base: 0,
                index: 6,
                value: 8,
            },
            Op::Index {
                dst: 7,
                base: 0,
                index: 6,
            },
            Op::Binary {
                dst: 4,
                op: yuz::ast::BinaryOp::Add,
                left: 4,
                right: 7,
            },
            Op::Binary {
                dst: 2,
                op: yuz::ast::BinaryOp::Add,
                left: 2,
                right: 3,
            },
            Op::Jump { target: 3 },
            Op::Return { src: 4 },
        ],
    );
    let main = function(
        vec![],
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 2,
                value: Constant::Int(2),
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(3),
            },
            Op::List {
                dst: 0,
                values: vec![1, 2, 3],
            },
            Op::Constant {
                dst: 4,
                value: Constant::Int(1_000_000),
            },
            Op::Call {
                dst: 5,
                function: 1,
                args: vec![0, 4],
            },
            Op::Return { src: 5 },
        ],
    );
    ir_module(vec![main, hot])
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_synthetic_list_store_osr_loop_matches_vm_sync_and_async() {
    let m = osr_store_module();
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible, vec![0, 1]);
    let expected = execute::execute(&m).unwrap();
    let tiering = policy(4);
    let sync = native::execute_tiered(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert_eq!(sync.compiled_functions, 1);
    assert!(sync.native_calls >= 1);
    assert_eq!(sync.vm_calls, 1);
    assert_eq!(sync.compilation_failures, 0);
    assert!(sync.last_compile_error.is_none());
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compiled_functions, 1);
    assert!(asynchronous.native_calls >= 1);
    assert_eq!(asynchronous.vm_calls, 1);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert!(asynchronous.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn osr_list_index_failure_releases_live_lists_and_reports_exact_span() {
    let m = module(
        r#"
        use std.io;
        func fail(n int) int {
            var values = [1, 2, 3];
            var label = std.string.toUpper("猫");
            var total = 0;
            for i in 0..n {
                if i == 50 {
                    const bad = values[i];
                    total += bad;
                }
                total += label.len() + values[i % values.len()];
            }
            return total;
        }
        func main() { io.println(fail(200)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let fail = name_id(&m, "fail");
    assert!(eligible.contains(&fail));
    assert!(
        !eligible
            .iter()
            .any(|id| m.functions[*id as usize].name == "main")
    );
    let vm = execute::execute(&m).unwrap_err();
    assert!(vm.message.contains("index out of bounds"), "{vm}");
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(2)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(actual.message, "LLVM: index out of bounds");
    assert_eq!(actual.span, vm.span);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(dispatcher.vm_calls, 1);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn mixed_direct_calls_with_list_scalar_and_string_params_allow_list_recursion() {
    let m = module(
        r#"
        use std.io;
        func label(n int) string {
            if n > 0 { return "positive"; }
            return "other";
        }
        func makePair(n int) List[int] { return [n, n + 1]; }
        func describe(values List[int], s string, flag bool, n int) string {
            if flag && values.len() == n {
                return s + ":" + label(values[0]);
            }
            return s;
        }
        func relay(values List[int], s string, flag bool, n int) string {
            return describe(values, s, flag, n);
        }
        func recursive(values List[int], n int) int {
            if n == 0 { return values.len(); }
            return recursive(values, n - 1);
        }
        func main() {
            const values = makePair(3);
            io.println(values[0]);
            io.println(describe(values, "x", true, 2));
            io.println(relay(values, "y", false, 2));
            io.println(recursive(values, 3));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    for expected in ["label", "makePair", "describe", "relay", "recursive"] {
        assert!(
            names.contains(&expected),
            "mixed helper {expected} should be native eligible"
        );
    }
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(
        report.native_calls >= 3,
        "VM main dispatches makePair, describe and relay; relay's direct describe/label calls remain inside the kernel"
    );

    let make_pair = name_id(&m, "makePair");
    let relay = name_id(&m, "relay");
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let mut steps = 0;
    let values = dispatcher
        .call(&m, make_pair, &[int_value(3)], &mut steps)
        .unwrap()
        .unwrap();
    assert!(matches!(&values, Value::List(_)));
    let result = dispatcher
        .call(
            &m,
            relay,
            &[values, string_value("x"), Value::Bool(true), int_value(2)],
            &mut steps,
        )
        .unwrap()
        .unwrap();
    assert_eq!(result.to_string(), "x:positive");
    assert!(steps > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_allocations_charge_vm_memory_stats_and_release_them() {
    let m = module(
        r#"
        func make() List[int] { return [1, 2, 3]; }
        func main() List[int] { return make(); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert!(eligible.iter().any(|id| m.functions[*id as usize].name == "make"));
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
    assert!(
        stats.live_bytes() > 0 && stats.live_allocations() > 0,
        "returned native List must stay charged to the shared VM stats"
    );
    let live = stats.live_allocations();
    drop(execution);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );
    assert!(live >= 2, "List header and backing storage each hold a receipt");
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_list_budget_failures_match_vm_diagnostics_without_replay() {
    let literal = module(
        r#"
        func make() List[int] { return [1, 2, 3]; }
        func main() List[int] { return make(); }
    "#,
    );
    let options = Options {
        limits: ResourceLimits {
            collection_elements: Some(2),
            ..ResourceLimits::default()
        },
        ..Options::default()
    };
    let vm_error = execute::execute_with_options(&literal, &options).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&literal, &library()).unwrap();
    let stats = MemoryStats::default();
    let native_error = execute::execute_with_native_and_memory_stats(
        &literal,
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

    let push = module(
        r#"
        func grow() int {
            const values = [1, 2, 3];
            values.push(4);
            return values.len();
        }
        func main() int { return grow(); }
    "#,
    );
    let options = Options {
        limits: ResourceLimits {
            collection_elements: Some(3),
            ..ResourceLimits::default()
        },
        ..Options::default()
    };
    let vm_error = execute::execute_with_options(&push, &options).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&push, &library()).unwrap();
    let stats = MemoryStats::default();
    let native_error = execute::execute_with_native_and_memory_stats(
        &push,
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
