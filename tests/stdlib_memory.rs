mod support;
use yuz::ast::Span;
use yuz::vm::{
    execute::{self, MemoryStats},
    ir::*,
    lower, verify,
};
const MIB: usize = 1024 * 1024;
fn ins(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::default(),
    }
}
fn module(types: Vec<ValueType>, ret: ValueType, ops: Vec<Op>) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "main".into(),
            params: vec![],
            return_type: ret,
            registers: types,
            code: ops.into_iter().map(ins).collect(),
            preserve: vec![],
            span: Span::default(),
        }],
        layouts: Vec::new(),
    }
}
fn text(dst: Register, text: impl Into<String>) -> Op {
    Op::Constant {
        dst,
        value: Constant::String(text.into()),
    }
}
fn builtin(dst: Register, builtin: Builtin, args: &[Register]) -> Op {
    Op::Builtin {
        dst,
        builtin,
        args: args.to_vec(),
    }
}
fn run_source(source: &str, stats: &MemoryStats) -> execute::Execution {
    let program = yuz::compile(source).unwrap();
    let mut module = lower::lower(&program, "main").unwrap();
    yuz::vm::lifetime::optimize(&mut module).unwrap();
    verify::verify(&module).unwrap();
    execute::execute_with_memory_stats(&module, &support::bounded_options(), stats).unwrap()
}
fn failed(module: &Module, expected: &str) -> MemoryStats {
    verify::verify(module).unwrap();
    let stats = MemoryStats::default();
    let error = execute::execute_with_memory_stats(module, &support::bounded_options(), &stats)
        .unwrap_err();
    assert!(error.message.contains(expected), "{error}");
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    assert!(stats.peak_live_bytes() <= 64 * MIB);
    stats
}
#[test]
fn new_string_and_split_results_have_exact_last_owner_receipts() {
    for source in [
        "func main() string{return std.string.trim(\"  猫  \");}",
        "func main() string{return std.string.toLower(\"İΟΣ\");}",
        "func main() string{return std.string.toUpper(\"ß\");}",
        "func main() string{return std.string.replace(\"a猫a\",\"a\",\"😀\");}",
        "func main() string{return std.string.join([\"猫\",\"😀\"],\"|\");}",
        "func main() string{return std.string.join([],\"|\");}",
    ] {
        let stats = MemoryStats::default();
        let result = run_source(source, &stats);
        let alias = result.value.clone();
        assert_eq!(stats.live_allocations(), 1, "{source}");
        assert!(stats.live_bytes() > 0);
        drop(result);
        assert_eq!(stats.live_allocations(), 1);
        drop(alias);
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
    for (source, count) in [
        (
            "func main() List[string]{return std.string.split(\"猫😀\",\"\");}",
            6,
        ),
        (
            "func main() View[string]{const parts=std.string.split(\"猫😀\",\"\");return parts[:];}",
            5,
        ),
    ] {
        let stats = MemoryStats::default();
        let result = run_source(source, &stats);
        let alias = result.value.clone();
        let element = result.value.elements().unwrap().remove(1);
        assert_eq!(stats.live_allocations(), count);
        drop(result);
        assert_eq!(stats.live_allocations(), count);
        drop(alias);
        assert_eq!(stats.live_allocations(), 1);
        assert_eq!(element.to_string(), "猫");
        drop(element);
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
}
#[test]
fn all_new_allocating_operations_release_on_scope_exit_and_terminal_errors() {
    let stats = MemoryStats::default();
    let result = run_source(
        r#"func main(){for i in 0..20{const low=std.string.toLower("İΟΣ");const up=std.string.toUpper(low);const replaced=std.string.replace(up,"Ο","猫");const trimmed=std.string.trim(replaced);const split=std.string.split(trimmed,"");const view=split[:];const joined=std.string.join(view,"|");assert(joined!="");}}"#,
        &stats,
    );
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    assert!(stats.peak_live_bytes() > 0);
    let program=yuz::compile("func main(){const parts=std.string.split(\"猫😀\",\"\");const joined=std.string.join(parts,\"|\");assert(false);}").unwrap();
    let module = lower::lower(&program, "main").unwrap();
    failed(&module, "assertion failed");
}
#[test]
fn replace_join_and_case_expansion_fail_before_oversized_allocations() {
    let string = ValueType::String;
    let replace = module(
        vec![string.clone(); 4],
        string.clone(),
        vec![
            text(0, "x".repeat(MIB)),
            text(1, "x"),
            text(2, "y".repeat(32)),
            builtin(3, Builtin::Replace, &[0, 1, 2]),
            Op::Return { src: 3 },
        ],
    );
    let stats = failed(&replace, "string byte count exceeds configured limit");
    assert!(stats.peak_live_bytes() < 2 * MIB);
    for (op, source) in [
        (Builtin::ToLower, "İ".repeat(6 * MIB)),
        (Builtin::ToUpper, "ΐ".repeat(3 * MIB)),
    ] {
        let case = module(
            vec![string.clone(); 2],
            string.clone(),
            vec![text(0, source), builtin(1, op, &[0]), Op::Return { src: 1 }],
        );
        let stats = failed(&case, "string byte count exceeds configured limit");
        assert!(stats.peak_live_bytes() < 13 * MIB);
    }
    let join = module(
        vec![
            string.clone(),
            ValueType::List {
                element: Box::new(string.clone()),
            },
            ValueType::Slice {
                element: Box::new(string.clone()),
            },
            string.clone(),
            string.clone(),
        ],
        string,
        vec![
            text(0, "x".repeat(9 * MIB)),
            Op::List {
                dst: 1,
                values: vec![0, 0],
            },
            Op::Cast { dst: 2, src: 1 },
            text(3, ""),
            builtin(4, Builtin::Join, &[2, 3]),
            Op::Return { src: 4 },
        ],
    );
    let stats = failed(&join, "string byte count exceeds configured limit");
    assert!(stats.peak_live_bytes() < 10 * MIB);
}
#[test]
fn split_element_and_live_heap_limits_refund_partial_results() {
    let string = ValueType::String;
    let list = ValueType::List {
        element: Box::new(string.clone()),
    };
    let too_many = module(
        vec![string.clone(), string.clone(), list.clone()],
        list.clone(),
        vec![
            text(0, "x".repeat(1_048_575)),
            text(1, ""),
            builtin(2, Builtin::Split, &[0, 1]),
            Op::Return { src: 2 },
        ],
    );
    let stats = failed(
        &too_many,
        "collection element count exceeds configured limit",
    );
    assert!(stats.peak_live_bytes() < 2 * MIB);
    // The count is valid, but independent one-character string receipts plus
    // the Value backing exceed 64 MiB. Already-built elements must be refunded.
    let heap = module(
        vec![string.clone(), string, list.clone()],
        list,
        vec![
            text(0, "x".repeat(950_000)),
            text(1, ""),
            builtin(2, Builtin::Split, &[0, 1]),
            Op::Return { src: 2 },
        ],
    );
    let stats = failed(&heap, "configured limit 67108864");
    assert!(stats.peak_live_bytes() > 60 * MIB);
}
#[test]
fn bounded_lowercase_capacity_is_charged_before_rust_conversion() {
    let stats = MemoryStats::default();
    let string = ValueType::String;
    let source = "İ".repeat(2 * MIB);
    let m = module(
        vec![string.clone(), string.clone()],
        string,
        vec![
            text(0, source),
            builtin(1, Builtin::ToLower, &[0]),
            Op::Drop { src: 0 },
            Op::Return { src: 1 },
        ],
    );
    let result =
        execute::execute_with_memory_stats(&m, &support::bounded_options(), &stats).unwrap();
    assert_eq!(stats.live_allocations(), 1);
    assert_eq!(result.value.to_string().len(), 6 * MIB);
    assert!(stats.peak_live_bytes() >= 16 * MIB);
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
