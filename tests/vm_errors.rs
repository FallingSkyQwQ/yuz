mod support;
use std::collections::BTreeMap;
use yuz::ast::Diagnostic;
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Options, Value},
    ir::*,
    lifetime, lower, verify,
};
fn module(source: &str) -> Module {
    let p = yuz::compile(source).unwrap_or_else(|d| panic!("{d}\n{source}"));
    let m = lower::lower(&p, "main").unwrap_or_else(|d| panic!("{d}\n{source}"));
    verify::verify(&m).unwrap();
    m
}
fn parity(source: &str, expected: &str) {
    let m = module(source);
    assert_eq!(execute::execute(&m).unwrap().stdout, expected);
    assert_eq!(
        yuz::runtime::execute(&yuz::compile(source).unwrap())
            .unwrap()
            .stdout,
        expected
    );
    let mut twice = m.clone();
    lifetime::optimize(&mut twice).unwrap();
    assert_eq!(m, twice);
}
#[test]
fn typed_error_values_fields_methods_returns_and_nullable_owners() {
    parity(
        r#"use std.Error as Failure;func make(x string) Error{return Failure(x);}func main(){
        const a=make("猫😀");const b=Error("猫😀");assert_eq(a,b);
        assert_eq(a.message,a.message());std.io.println(a.message);
        const optional Error?=a;assert(optional!=null);if optional!=null{assert_eq(optional.message(),"猫😀");}assert_eq(optional?.message??"missing","猫😀");
        const values List[Error]=[a,b];assert_eq(values[1].message(),"猫😀");}
    "#,
        "猫😀\n",
    );
}
#[test]
fn fallible_normal_return_cross_function_rethrow_and_catch_shadow() {
    parity(
        r#"func good[T](value T) T throws{return value;}func bad() int throws{throw Error("inner");}
        func relay() int throws{return try bad();}func main(){
        try{assert_eq(good[int](7),7);relay();}catch error{
        assert_eq(error.message,"inner");try{throw error;}catch error{std.io.println(error.message());}}
        var error="outer";try{throw Error("shadow");}catch error{std.io.println(error.message);}std.io.println(error);}
    "#,
        "inner\nshadow\nouter\n",
    );
}
#[test]
fn checker_effect_and_builtin_argument_rules_remain_strict() {
    for source in [
        "func f() throws{}func main(){f();}",
        "func f() throws{}func main(){try f();}",
        "func main(){throw Error(\"x\");}",
        "func main(){try{std.resource.readText(1);}catch e{}}",
        "func main(){try{std.resource.readText[int](\"x\");}catch e{}}",
        "func main(){try{var x=\"x\";std.resource.readText(ref x);}catch e{}}",
        "func main(){const x=Error[int](\"x\");}",
        "func main(){const e=Error(\"x\");e.message(1);}",
    ] {
        assert!(yuz::compile(source).is_err(), "{source}");
    }
}
#[test]
fn custom_error_layouts_and_closures_use_vm() {
    let source = "struct Failure impl Error {reason string;func message() string{return this.reason;}}func main() throws{throw Failure{reason:\"custom\"};}";
    let p = yuz::compile(source).unwrap();
    let module = lower::lower(&p, "main").unwrap();
    verify::verify(&module).unwrap();
    let err = execute::execute(&module).unwrap_err();
    assert_eq!(err.message, "uncaught Error: custom");
    let p = yuz::compile("func main(){const f=func(){return 1;};f();}").unwrap();
    let module = lower::lower(&p, "main").unwrap();
    verify::verify(&module).unwrap();
    execute::execute(&module).unwrap();
}
#[test]
fn uncaught_throw_message_and_span_match_reference() {
    let source = "func main() throws{throw Error(\"escaped\");}";
    let vm = execute::execute(&module(source)).unwrap_err();
    assert_eq!(vm.message, "uncaught Error: escaped");
    assert_eq!(
        vm.span,
        yuz::runtime::execute(&yuz::compile(source).unwrap())
            .unwrap_err()
            .span
    );
}
#[derive(Default)]
struct Witness {
    events: Vec<i64>,
    failures: Vec<i64>,
    native_failures: usize,
}
impl NativeDispatcher for Witness {
    fn call(
        &mut self,
        m: &Module,
        f: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        match m.functions[f as usize].name.as_str() {
            "mark" => {
                let value = args[0].as_int().unwrap();
                self.events.push(value);
                if self.failures.contains(&value) {
                    Err(Diagnostic::new(
                        format!("cleanup diagnostic {value}"),
                        m.functions[f as usize].span,
                    ))
                } else {
                    Ok(Some(Value::Unit))
                }
            }
            "nativeFail" => {
                self.native_failures += 1;
                assert_eq!(*executed_steps, 0);
                *executed_steps = 1;
                Err(Diagnostic::new(
                    "native diagnostic",
                    m.functions[f as usize].span,
                ))
            }
            _ => Ok(None),
        }
    }
}
#[test]
fn every_diagnostic_path_bypasses_catch_runs_cleanup_and_never_replays_native() {
    for expression in [
        "panic(\"defect\");",
        "panicInt();",
        "assert(false);",
        "assert_eq(1,2);",
        "const x=1/0;",
        "const xs=[1];const x=xs[4];",
        "nativeFail();",
    ] {
        let source = format!(
            "func mark(x int){{}}func nativeFail(){{}}func panicInt() int{{return panic(\"defect\");}}func main(){{defer{{mark(3);}}try{{defer{{mark(2);}}mark(1);{expression}}}catch e{{mark(99);}}}}"
        );
        let stats = MemoryStats::default();
        let mut witness = Witness::default();
        assert!(
            execute::execute_with_native_and_memory_stats(
                &module(&source),
                &Options::default(),
                &mut witness,
                &stats
            )
            .is_err(),
            "{expression}"
        );
        assert_eq!(witness.events, vec![1, 2, 3], "{expression}");
        assert_eq!(
            witness.native_failures,
            usize::from(expression == "nativeFail();")
        );
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
    let mut m = module(
        "func mark(x int){}func main(){defer{mark(3);}try{defer{mark(2);}assert(false);}catch e{mark(99);}}",
    );
    let i = m.functions[0]
        .code
        .iter_mut()
        .find(|i| {
            matches!(
                i.op,
                Op::Builtin {
                    builtin: yuz::stdlib::Builtin::Assert,
                    ..
                }
            )
        })
        .unwrap();
    i.op = Op::Trap {
        message: "explicit trap".into(),
    };
    let mut witness = Witness::default();
    assert_eq!(
        execute::execute_with_native(&m, &Options::default(), &mut witness)
            .unwrap_err()
            .message,
        "explicit trap"
    );
    assert_eq!(witness.events, vec![2, 3]);
}
#[test]
fn later_cleanup_diagnostic_replaces_pending_and_remaining_cleanup_runs() {
    let m = module(
        "func mark(x int){}func main(){defer{mark(1);}defer{mark(2);}defer{mark(3);}panic(\"original\");}",
    );
    let mut witness = Witness {
        failures: vec![2, 3],
        ..Default::default()
    };
    let error = execute::execute_with_native(&m, &Options::default(), &mut witness).unwrap_err();
    assert_eq!(witness.events, vec![3, 2, 1]);
    assert_eq!(error.message, "cleanup diagnostic 2");
}
#[test]
fn explicit_resources_utf8_failures_and_native_wrapper_keep_owned_errors() {
    let source = r#"use std.resource as r;func load(key string) string throws{return try r.readText(key);}func main(){
        try{std.io.println(load("valid"));}catch e{panic("unexpected");}
        try{load("bad");}catch e{std.io.println(e.message());}try{load("missing");}catch e{std.io.println(e.message);}}
    "#;
    let resources = BTreeMap::from([
        ("valid".into(), "猫😀".as_bytes().to_vec()),
        ("bad".into(), vec![0xff]),
    ]);
    let m = module(source);
    let stats = MemoryStats::default();
    let vm = execute::execute_with_resources_and_memory_stats(
        &m,
        &Options::default(),
        &resources,
        &stats,
    )
    .unwrap();
    assert_eq!(
        vm.stdout,
        yuz::runtime::execute_with_resources(&yuz::compile(source).unwrap(), &resources)
            .unwrap()
            .stdout
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let mut native = Witness::default();
    assert_eq!(
        execute::execute_with_native_and_resources(
            &m,
            &Options::default(),
            &mut native,
            &resources
        )
        .unwrap()
        .stdout,
        vm.stdout
    );
    assert!(
        execute::execute(&module(
            "func main() throws{try std.resource.readText(\"valid\");}"
        ))
        .is_err()
    );
}
#[test]
fn resource_and_file_large_inputs_cannot_bypass_allocation_limits() {
    let m = module(
        "func main(){try{std.resource.readText(\"large\");}catch e{panic(\"must not catch quota\");}}",
    );
    let resources = BTreeMap::from([("large".into(), vec![b'x'; 16 * 1024 * 1024 + 1])]);
    let stats = MemoryStats::default();
    assert!(
        execute::execute_with_resources_and_memory_stats(
            &m,
            &support::bounded_options(),
            &resources,
            &stats
        )
        .unwrap_err()
        .message
        .contains("string byte count exceeds configured limit")
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/vm-readtext-bounded.txt");
    let file = std::fs::File::create(&path).unwrap();
    file.set_len(16 * 1024 * 1024 + 1).unwrap();
    drop(file);
    let key = path.to_string_lossy().replace('\\', "/");
    let source = format!("func main() throws{{try std.fs.readText(\"{key}\");}}");
    assert!(
        execute::execute_with_memory_stats(&module(&source), &support::bounded_options(), &stats)
            .unwrap_err()
            .message
            .contains("string byte count exceeds configured limit")
    );
    assert!(stats.peak_live_bytes() <= 64 * 1024 * 1024);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    std::fs::remove_file(path).unwrap();
}
#[test]
fn returned_error_receipt_follows_last_external_holder() {
    let m = module(
        "func main() Error{defer{const temporary=Error(\"temporary\");assert_eq(temporary.message(),\"temporary\");}return Error(\"owned\");}",
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap();
    assert!(matches!(result.value, Value::Error(_)));
    assert_eq!(m.functions[0].return_type, ValueType::Error);
    let holder = result.value.clone();
    assert_eq!(stats.live_allocations(), 1);
    drop(result);
    assert_eq!(stats.live_allocations(), 1);
    drop(holder);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn heap_failure_still_runs_registered_cleanup_and_releases_receipts() {
    let seed = "y".repeat(1024 * 1024);
    let source = format!(
        "func mark(x int){{}}func main(){{const seed=\"{seed}\";const held List[string]=[];defer{{mark(1);}}for i in 0..16{{defer{{mark(2);}}held.push(std.string.replace(\"xxxxxxxx\",\"x\",seed));}}}}"
    );
    let m = module(&source);
    let stats = MemoryStats::default();
    let mut witness = Witness::default();
    let diagnostic = execute::execute_with_native_and_memory_stats(
        &m,
        &support::bounded_options(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    assert!(
        diagnostic.message.contains("configured limit 67108864"),
        "{diagnostic}"
    );
    assert_eq!(witness.events.last(), Some(&1));
    assert!(witness.events.contains(&2));
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn every_typed_error_op_validates_dead_registers_types_and_effects_before_native() {
    let base = module("func mark(x int){}func main(){mark(0);}");
    for op in [
        Op::ErrorNew { dst: 0, message: 0 },
        Op::ErrorMessage { dst: 0, src: 0 },
        Op::Throw { src: 0 },
        Op::ReadText {
            dst: 0,
            key: 0,
            resource: true,
        },
        Op::ErrorNew {
            dst: u32::MAX,
            message: 0,
        },
        Op::ReadText {
            dst: u32::MAX,
            key: 0,
            resource: false,
        },
        Op::Panic { src: u32::MAX },
        Op::ScopeEnter {
            end: 0,
            owned: vec![u32::MAX],
        },
        Op::HandlerEnter {
            end: 0,
            target: 0,
            error: u32::MAX,
        },
        Op::Defer {
            end: 0,
            captures: vec![u32::MAX],
        },
        Op::CleanupEnd,
        Op::HandlerExit,
        Op::ScopeExit,
        Op::Transfer { target: u32::MAX },
        Op::Throws,
    ] {
        let mut m = base.clone();
        m.functions[0].code.push(Instruction {
            op,
            span: Default::default(),
        });
        let diagnostic = verify::verify(&m).unwrap_err();
        let mut witness = Witness::default();
        assert_eq!(
            execute::execute_with_native(&m, &Options::default(), &mut witness).unwrap_err(),
            diagnostic
        );
        assert!(witness.events.is_empty());
    }
}
#[test]
fn standard_error_content_updates_keep_value_copies_and_shared_collections() {
    parity(
        r#"func main(){const original=Error("a");const copy=original;original.message="b";original.message+="c";
        assert_eq(copy.message,"a");assert_eq(original.message(),"bc");
        const errors=[copy];errors[0].message="list";assert_eq(errors[0].message(),"list");assert_eq(copy.message,"a");
        var maybe Error?=original;assert(maybe!=null);assert_eq(maybe?.message??"none","bc");
        var missing Error?=null;assert_eq(missing?.message??"none","none");std.io.println(original);}
    "#,
        "Error { message: bc }\n",
    );
}

#[test]
fn caught_exception_edges_release_caller_temporaries_before_next_iteration() {
    let m = module(
        "func fail(text string) throws{throw Error(\"x\");}func observe(){}func main(){for i in 0..20{try{fail(std.string.toUpper(\"owned\"));}catch e{}observe();}}",
    );
    struct Probe(MemoryStats, usize);
    impl NativeDispatcher for Probe {
        fn call(
            &mut self,
            m: &Module,
            f: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            assert_eq!(m.functions[f as usize].name, "observe");
            assert_eq!((self.0.live_bytes(), self.0.live_allocations()), (0, 0));
            self.1 += 1;
            Ok(Some(Value::Unit))
        }
    }
    let stats = MemoryStats::default();
    let mut probe = Probe(stats.clone(), 0);
    execute::execute_with_native_and_memory_stats(&m, &Options::default(), &mut probe, &stats)
        .unwrap();
    assert_eq!(probe.1, 20);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn interface_error_message_property_uses_vm_custom_error_contract() {
    let source = "struct Failure impl Error{reason string;func message() string{return this.reason;}}func read(error Error) string{return error.message;}func main(){const failure=Failure{reason:\"custom\"};assert_eq(read(failure),\"custom\");try{throw failure;}catch error{assert_eq(error.message,error.message());}const error Error?=failure;assert_eq(error?.message??\"missing\",\"custom\");}";
    let p = yuz::compile(source).unwrap();
    let reference = yuz::runtime::execute(&p).unwrap();
    let module = lower::lower(&p, "main").unwrap();
    verify::verify(&module).unwrap();
    let actual = execute::execute(&module).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
}
