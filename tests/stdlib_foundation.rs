use yuz::vm::ir::{Builtin, Module, Op, ValueType};
use yuz::{compile, runtime, vm};

fn both(source: &str) -> Module {
    let program = compile(source).unwrap_or_else(|e| {
        panic!(
            "{source}\n{e} span={:?}: {:?}",
            e.span,
            &source[e.span.start..e.span.end]
        )
    });
    let expected =
        runtime::execute(&program).unwrap_or_else(|e| panic!("reference: {source}\n{e}"));
    let module = vm::lower::lower(&program, "main").unwrap_or_else(|e| {
        panic!(
            "lower: {source}\n{e} span={:?}: {:?}",
            e.diagnostic().span,
            &source[e.diagnostic().span.start..e.diagnostic().span.end]
        )
    });
    vm::verify::verify(&module).unwrap();
    // Builtins remain typed bytecode through serialization and lifetime lowering.
    let mut restored: Module =
        serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    vm::lifetime::optimize(&mut restored).unwrap();
    vm::verify::verify(&restored).unwrap();
    let actual = vm::execute::execute(&restored).unwrap_or_else(|e| panic!("VM: {source}\n{e}"));
    assert_eq!(actual.stdout, expected.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        expected.value.to_string(),
        "{source}"
    );
    module
}
fn quote(s: &str) -> String {
    let mut result = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => result.push_str("\\\""),
            '\\' => result.push_str("\\\\"),
            c if c.is_control() => result.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => result.push(c),
        }
    }
    result.push('"');
    result
}

#[test]
fn string_operations_are_unicode_literal_and_nonthrowing() {
    both(
        r#"
        use std.string as s;
        use std.string.toUpper as upper;
        func separator(values List[string]) string { values.push("c");return "|"; }
        func main(){
            assert(s.contains("A猫😀B", "猫😀"));
            assert(!s.contains("a.b", "a*b"));
            assert(s.startsWith("猫😀", "猫"));
            assert(s.endsWith("猫😀", "😀"));
            assert(s.contains("", ""));
            assert(s.startsWith("", ""));
            assert(s.endsWith("", ""));
            assert(!s.contains("", "x"));
            assert_eq(s.trim("\u{85}\u{a0}\u{2003}猫\u{3000}\t\n"), "猫");
            assert_eq(s.trim("\u{200b}猫\u{200b}"), "\u{200b}猫\u{200b}");
            assert_eq(s.toLower("İΟΣ ΣΣ AΣ'A AΣ'"), "i\u{307}ος σς aσ'a aς'");
            assert_eq(upper("Straße ﬃ 猫😀"), "STRASSE FFI 猫😀");
            assert_eq(s.toLower(""), "");assert_eq(upper(""), "");
            assert_eq(s.replace("猫猫a猫", "猫", "😀"), "😀😀a😀");
            assert_eq(s.replace("a.b.a", ".", "$"), "a$b$a");
            assert_eq(s.replace("aaa", "aa", "b"), "ba");
            assert_eq(s.replace("猫😀", "", "-"), "-猫-😀-");
            assert_eq(s.replace("", "", "x"), "x");
            assert_eq(s.replace("abc", "z", ""), "abc");
            assert_eq(s.join(s.split("猫😀", ""), "|"), "|猫|😀|");
            assert_eq(s.join(s.split("", ""), "|"), "|");
            assert_eq(s.join(s.split("", ","), "|"), "");
            assert_eq(s.join(s.split("::a::::", "::"), "|"), "|a||");
            assert_eq(s.join(["猫", "😀", ""], "、"), "猫、😀、");
            assert_eq(s.join(Array[string,2](["a", "b"]), ""), "ab");
            assert_eq(s.join([], "x"), "");
            const empty List[string]=[];assert_eq(s.join(empty, "x"), "");
            const growing=["a", "b"];
            assert_eq(s.join(growing,separator(growing)), "a|b");
            assert_eq(growing.len(),3);
            const parts=["ignored", "猫", "😀", "ignored"];
            assert_eq(s.join(parts[1:3], "|"), "猫|😀");
            assert_eq(s.join(Array[string,0]([]), "x"), "");
            std.io.println(s.join(s.split("猫😀猫", "猫"), "|"));
        }
    "#,
    );
}

#[test]
fn unicode_case_and_split_match_rust_over_a_corpus() {
    for text in [
        "",
        "ASCII",
        "猫😀",
        "Straße",
        "İIıi",
        "Σ",
        "ΟΣ",
        "ΣΣ",
        "AΣ'A",
        "AΣ'",
        "AΣ\u{301}",
        "AΣ\u{301}A",
        "AΣ\u{200d}A",
        "ᾈﬃǅ",
        "\0\u{85}\u{a0}",
    ] {
        let source = format!(
            "func main(){{assert_eq(std.string.toLower({}),{});assert_eq(std.string.toUpper({}),{});}}",
            quote(text),
            quote(&text.to_lowercase()),
            quote(text),
            quote(&text.to_uppercase())
        );
        both(&source);
        for separator in ["", "猫", "Σ", ".", "aa", "😀"] {
            let expected = text.split(separator).collect::<Vec<_>>().join("|");
            both(&format!(
                "func main() string{{const actual=std.string.join(std.string.split({},{}),\"|\");assert_eq(actual,{});return actual;}}",
                quote(text),
                quote(separator),
                quote(&expected)
            ));
        }
    }
}

#[test]
fn math_scalar_functions_promote_inputs_to_f64_and_use_rust_semantics() {
    both(
        r#"
        use std.math as m;use std.math.pow as power;
        func main(){
            const f float64=m.floor(float32(-1.2));assert_eq(f,-2.0);
            const c float64=m.ceil(int8(-2));assert_eq(c,-2.0);
            assert_eq(m.ceil(-1.2),-1.0);
            assert_eq(m.round(2.5),3.0);assert_eq(m.round(-2.5),-3.0);
            assert_eq(m.round(2.49),2.0);assert_eq(m.round(-2.49),-2.0);
            assert_eq(power(int8(2),float32(3)),8.0);
            assert_eq(m.pow(9,0.5),3.0);
            assert_eq(m.sin(0),0.0);assert_eq(m.cos(uint64(0)),1.0);
            assert_eq(m.exp(int16(0)),1.0);assert_eq(m.log(1),0.0);
            assert_eq(m.sqrt(4),2.0);assert_eq(m.abs(int8(-3)),int8(3));
            assert(m.isNaN(m.log(-1)));assert(m.isNaN(m.sqrt(-1)));
            assert(!m.isFinite(m.log(0)));assert(!m.isNaN(m.log(0)));
            assert(!m.isFinite(m.exp(1000)));
            assert(m.isFinite(uint64(18446744073709551615)));
            assert(!m.isNaN(uint64(18446744073709551615)));
            assert(m.isFinite(float32(1)));assert(!m.isNaN(int8(1)));
            std.io.println(m.log(m.exp(1)));
        }
    "#,
    );
}

#[test]
fn min_max_keep_exact_numeric_types_and_first_argument_literal_context() {
    let module = both(
        r#"
        use std.math as m;
        func main(){
            const a int8=m.min(int8(-3),2);assert_eq(a,int8(-3));
            const b uint8=m.max(uint8(250),255);assert_eq(b,uint8(255));
            const c int16=m.min(int16(3),-2);assert_eq(c,int16(-2));
            const d uint16=m.max(uint16(2),65535);assert_eq(d,uint16(65535));
            const e int32=m.min(int32(-5),3);assert_eq(e,int32(-5));
            const f uint32=m.max(uint32(2),4294967295);assert_eq(f,uint32(4294967295));
            const same int64=4;const g int=m.min(same,5);assert_eq(g,4);
            const h uint64=m.min(uint64(18446744073709551615),18446744073709551614);
            assert_eq(h,uint64(18446744073709551614));
            assert_eq(m.max(uint64(9223372036854775808),9223372036854775809),uint64(9223372036854775809));
            assert_eq(m.min(uint64(9223372036854775808),1),uint64(1));
            const i float32=m.min(float32(1.0000001192092896),1.000000238418579);
            assert_eq(i,float32(1.0000001192092896));
            const j float64=m.max(float64(2),1.0);assert_eq(j,2.0);
            const k float32=m.max(float32(16777216),16777217);assert_eq(k,float32(16777216));
            const nan=m.log(-1);const nan32=float32(nan);
            assert_eq(m.min(nan,3.0),3.0);assert_eq(m.min(3.0,nan),3.0);
            assert_eq(m.max(nan,3.0),3.0);assert_eq(m.max(3.0,nan),3.0);
            assert(m.isNaN(m.min(nan,nan)));assert(m.isNaN(m.max(nan,nan)));
            assert_eq(m.min(nan32,3.0),float32(3));assert_eq(m.max(float32(3),nan32),float32(3));
            assert(m.isNaN(m.max(nan32,nan32)));
            std.io.println(h);std.io.println(i);
        }
    "#,
    );
    let main = &module.functions[module.entry as usize];
    let result_types: Vec<_> = main
        .code
        .iter()
        .filter_map(|i| match &i.op {
            Op::Builtin {
                dst,
                builtin: Builtin::Min | Builtin::Max,
                ..
            } => Some(main.registers[*dst as usize].clone()),
            _ => None,
        })
        .collect();
    assert!(result_types.contains(&ValueType::Int {
        bits: 8,
        signed: true
    }));
    assert!(result_types.contains(&ValueType::Int {
        bits: 64,
        signed: false
    }));
    assert!(result_types.contains(&ValueType::Float { bits: 32 }));
}

#[test]
fn standard_exports_are_validated_from_the_builtin_metadata() {
    for &builtin in yuz::stdlib::BUILTINS {
        let import = format!("std.{}", builtin.name().replace("::", "."));
        compile(&format!("use {import} as unused;func main(){{}}")).unwrap();
        let error = compile(&format!("use {import}.missing;func main(){{}}")).unwrap_err();
        assert!(error.message.contains("unknown standard"), "{error}");
    }
    for import in [
        "std.string.lower",
        "std.math.isnan",
        "std.string.starts_with",
        "std.math.min.extra",
    ] {
        assert!(compile(&format!("use {import};func main(){{}}")).is_err());
    }
}

#[test]
fn checker_rejects_wrong_arity_types_ref_and_type_arguments() {
    use Builtin::*;
    for &builtin in yuz::stdlib::BUILTINS {
        let (args, first, type_checked) = match builtin {
            Contains | StartsWith | EndsWith | Split | IndexOf | LastIndexOf => {
                (vec!["\"a\"", "\"b\""], "\"a\"", true)
            }
            Replace => (vec!["\"a\"", "\"b\"", "\"c\""], "\"a\"", true),
            Trim | ToLower | ToUpper | TrimStart | TrimEnd | Chars => {
                (vec!["\"a\""], "\"a\"", true)
            }
            Join => (vec!["[\"a\"]", "\",\""], "[\"a\"]", true),
            Pow | Min | Max | Atan2 => (vec!["1", "2"], "1", true),
            Assert => (vec!["true"], "true", true),
            AssertEq => (vec!["1", "2"], "1", true),
            Print | Println => (vec!["1"], "1", false),
            _ => (vec!["1"], "1", true),
        };
        let name = format!("std.{}", builtin.name().replace("::", "."));
        let mut too_many = args.clone();
        too_many.push("1");
        let too_few = &args[..args.len() - 1];
        let mut ref_args = args.clone();
        ref_args[0] = "ref value";
        let mut invalid = vec![
            format!("func main(){{{name}({});}}", too_many.join(",")),
            format!("func main(){{{name}({});}}", too_few.join(",")),
            format!("func main(){{{name}[int]({});}}", args.join(",")),
            format!(
                "func main(){{var value={first};{name}({});}}",
                ref_args.join(",")
            ),
        ];
        if type_checked {
            let mut wrong_type = args.clone();
            wrong_type[0] = if builtin == Assert { "1" } else { "false" };
            invalid.push(format!("func main(){{{name}({});}}", wrong_type.join(",")));
        }
        for source in invalid {
            assert!(compile(&source).is_err(), "accepted {source}");
        }
    }
    for call in [
        "std.math.min(int8(1),int16(2))",
        "std.math.max(float32(1),float64(2))",
        "std.math.min(1,uint64(2))",
        "std.math.max(uint64(2),-1)",
        "std.math.min(int8(1),128)",
        "std.math.max(uint8(1),256)",
        "std.string.join([1],\",\")",
        "std.string.join([\"a\"],false)",
        "std.string.replace(\"a\",false,\"b\")",
        "std.math.pow(2,\"3\")",
        "std.math.min(float32(1),float32(2))[int]",
    ] {
        let source = format!("func main(){{{call};}}");
        assert!(compile(&source).is_err(), "accepted {source}");
    }
}

#[test]
fn all_scalar_math_helpers_are_eligible_while_string_stays_vm() {
    let module = both(
        r#"
        func oldNative(v float64) float64{return std.math.sqrt(std.math.abs(v));}
        func minVm(a uint64,b uint64) uint64{return std.math.min(a,b);}
        func maxVm32(a float32,b float32) float32{return std.math.max(a,b);}
        func finiteVm(v float64) bool{return std.math.isFinite(v);}
        func nanVm(v float64) bool{return std.math.isNaN(v);}
        func floorVm(v float64) float64{return std.math.floor(v);}
        func sinVm(v float64) float64{return std.math.sin(v);}
        func powVm(a float64,b float64) float64{return std.math.pow(a,b);}
        func atan2Vm(a float32,b int8) float64{return std.math.atan2(a,b);}
        func remVm(a float64,b float64) float64{return a%b;}
        func stringVm(s string) string{return std.string.toUpper(s);}
        func main(){assert_eq(oldNative(-4.0),2.0);assert_eq(floorVm(1.5),1.0);assert_eq(minVm(uint64(2),uint64(3)),uint64(2));assert_eq(maxVm32(float32(1),float32(2)),float32(2));assert(finiteVm(1.0));assert(nanVm(std.math.log(-1)));assert_eq(sinVm(0.0),0.0);assert_eq(powVm(2.0,3.0),8.0);assert_eq(atan2Vm(float32(0),int8(0)),0.0);assert_eq(remVm(7.5,3.0),1.5);assert_eq(stringVm("猫ß"),"猫SS");}
    "#,
    );
    let eligible = yuz::jit::emit::eligible_functions(&module).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| module.functions[*id as usize].name.as_str())
        .collect();
    // Immutable String helpers and string assert_eq are native eligible now, so
    // stringVm and main (whose only calls/builtins are native eligible) join
    // the scalar math helpers in the eligible chain.
    assert_eq!(eligible.len(), 12);
    for expected in [
        "oldNative",
        "minVm",
        "maxVm32",
        "finiteVm",
        "nanVm",
        "floorVm",
        "sinVm",
        "powVm",
        "atan2Vm",
        "remVm",
        "stringVm",
        "main",
    ] {
        assert!(
            names.contains(&expected),
            "helper {expected} should be native eligible"
        );
    }
    assert_eq!(yuz::jit::emit::emit(&module).unwrap().functions, eligible);
}

#[test]
fn malformed_builtin_bytecode_is_rejected_before_dispatch_output_or_allocation() {
    use vm::execute::{MemoryStats, NativeDispatcher, Options, Value};
    use vm::ir::{Constant, FORMAT_VERSION, Function, FunctionId, Instruction};
    use yuz::ast::{Diagnostic, Span};
    struct Hook(usize);
    impl NativeDispatcher for Hook {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0 += 1;
            Ok(None)
        }
    }
    let ins = |op| Instruction {
        op,
        span: Span::default(),
    };
    let unit = ValueType::Unit;
    let string = ValueType::String;
    let original = Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![
            Function {
                name: "main".into(),
                params: vec![],
                return_type: unit.clone(),
                registers: vec![
                    unit.clone(),
                    ValueType::Bool,
                    ValueType::int(),
                    ValueType::Int {
                        bits: 8,
                        signed: true,
                    },
                    ValueType::Int {
                        bits: 64,
                        signed: false,
                    },
                    ValueType::Float { bits: 32 },
                    ValueType::float(),
                    string.clone(),
                    ValueType::List {
                        element: Box::new(string.clone()),
                    },
                    ValueType::Array {
                        element: Box::new(string.clone()),
                        len: 1,
                    },
                    ValueType::Slice {
                        element: Box::new(string),
                    },
                    ValueType::Char,
                    ValueType::List {
                        element: Box::new(ValueType::Char),
                    },
                ],
                code: vec![
                    ins(Op::Call {
                        dst: 0,
                        function: 1,
                        args: vec![],
                    }),
                    ins(Op::Constant {
                        dst: 7,
                        value: Constant::String("effect".into()),
                    }),
                    ins(Op::Builtin {
                        dst: 0,
                        builtin: Builtin::Println,
                        args: vec![7],
                    }),
                    ins(Op::Return { src: 0 }),
                ],
                preserve: vec![],
                span: Span::default(),
            },
            Function {
                name: "probe".into(),
                params: vec![],
                return_type: unit.clone(),
                registers: vec![unit],
                code: vec![
                    ins(Op::Constant {
                        dst: 0,
                        value: Constant::Unit,
                    }),
                    ins(Op::Return { src: 0 }),
                ],
                preserve: vec![],
                span: Span::default(),
            },
        ],
        layouts: Vec::new(),
    };
    vm::verify::verify(&original).unwrap();
    for &builtin in yuz::stdlib::BUILTINS {
        use Builtin::*;
        let (dst, args) = match builtin {
            Print | Println => (0, vec![7]),
            Assert => (0, vec![1]),
            AssertEq => (0, vec![2, 2]),
            Abs => (3, vec![3]),
            Min | Max => (3, vec![3, 3]),
            Pow | Atan2 => (6, vec![2, 5]),
            Sqrt | Floor | Ceil | Round | Sin | Cos | Exp | Log | Tan | Asin | Acos | Atan
            | Log10 | Log2 | Sinh | Cosh | Tanh | Trunc => (6, vec![2]),
            IsFinite | IsNaN => (1, vec![4]),
            Contains | StartsWith | EndsWith | IndexOf | LastIndexOf => (2, vec![7, 7]),
            Trim | ToLower | ToUpper | TrimStart | TrimEnd => (7, vec![7]),
            Replace => (7, vec![7, 7, 7]),
            Split => (8, vec![7, 7]),
            Chars => (12, vec![7]),
            Join => (7, vec![10, 7]),
        };
        let mut too_many = args.clone();
        too_many.push(0);
        let mut out_of_bounds = args.clone();
        out_of_bounds[0] = u32::MAX;
        let mut wrong_type = args.clone();
        wrong_type[0] = 0;
        let mut cases = vec![
            Op::Builtin {
                dst,
                builtin,
                args: vec![],
            },
            Op::Builtin {
                dst,
                builtin,
                args: too_many,
            },
            Op::Builtin {
                dst: u32::MAX,
                builtin,
                args: args.clone(),
            },
            Op::Builtin {
                dst: if dst == 0 { 1 } else { 0 },
                builtin,
                args: args.clone(),
            },
            Op::Builtin {
                dst,
                builtin,
                args: out_of_bounds,
            },
        ];
        if !matches!(builtin, Print | Println) {
            cases.push(Op::Builtin {
                dst,
                builtin,
                args: wrong_type,
            });
        }
        if matches!(builtin, Min | Max) {
            for other in [2, 4, 5, 6] {
                cases.push(Op::Builtin {
                    dst,
                    builtin,
                    args: vec![3, other],
                });
            }
        }
        if builtin == Join {
            for base in [8, 9, 7] {
                cases.push(Op::Builtin {
                    dst,
                    builtin,
                    args: vec![base, 7],
                });
            }
            cases.push(Op::Builtin {
                dst,
                builtin,
                args: vec![10, 2],
            });
        }
        for op in cases {
            let mut module = original.clone();
            // Unreachable bytecode is still structurally/type verified.
            module.functions[0].code.push(ins(op.clone()));
            assert!(vm::verify::verify(&module).is_err(), "{op:?}");
            let mut hook = Hook(0);
            let stats = MemoryStats::default();
            let error = vm::execute::execute_with_native_and_memory_stats(
                &module,
                &Options::default(),
                &mut hook,
                &stats,
            )
            .unwrap_err();
            assert!(error.message.contains("verification"), "{op:?}: {error}");
            assert_eq!(hook.0, 0, "{op:?}");
            assert_eq!(
                (
                    stats.live_bytes(),
                    stats.live_allocations(),
                    stats.peak_live_bytes()
                ),
                (0, 0, 0),
                "{op:?}"
            );
        }
    }
}

#[test]
fn old_builtin_serde_names_and_ir_imports_remain_compatible() {
    for (json, builtin) in [
        ("\"Abs\"", Builtin::Abs),
        ("\"Sqrt\"", Builtin::Sqrt),
        ("\"Println\"", Builtin::Println),
    ] {
        assert_eq!(
            serde_json::from_str::<vm::ir::Builtin>(json).unwrap(),
            builtin
        );
        assert_eq!(serde_json::to_string(&builtin).unwrap(), json);
    }
}

#[test]
fn replacement_and_trim_differential_corpus_match_rust() {
    for text in [
        "",
        "aaaa",
        "猫😀猫",
        "a.b.a",
        "İΣ\0",
        "\u{85}\u{a0}\u{2003}x\u{3000}",
        "\u{200b}x\u{200b}",
    ] {
        both(&format!(
            "func main(){{assert_eq(std.string.trim({}),{});}}",
            quote(text),
            quote(text.trim())
        ));
        for from in ["", "aa", "猫", ".", "z", "Σ"] {
            for to in ["", "$", "😀"] {
                both(&format!(
                    "func main(){{assert_eq(std.string.replace({},{},{}),{});}}",
                    quote(text),
                    quote(from),
                    quote(to),
                    quote(&text.replace(from, to))
                ));
            }
        }
    }
}

#[test]
fn standard_functions_and_module_aliases_reexport_via_existing_loader() {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/stdlib-foundation-reexport")
        .join(std::process::id().to_string());
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("exports.yuz"),"export use std.string as text;export use std.string.toUpper as upper;export use std.math.min as minimum;").unwrap();
    let source = "use app.exports.text as s;use app.exports.upper as loud;use app.exports.minimum as smallest;func main(){assert_eq(s.join(s.split(\"猫😀\",\"\"),\"|\"),\"|猫|😀|\");assert_eq(loud(\"ß\"),\"SS\");assert_eq(smallest(uint64(18446744073709551615),18446744073709551614),uint64(18446744073709551614));}";
    let program = yuz::modules::load(source, "main.yuz", &dir, "app").unwrap();
    yuz::check::check(&program).unwrap();
    let expected = runtime::execute(&program).unwrap();
    let module = vm::lower::lower(&program, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    assert_eq!(
        vm::execute::execute(&module).unwrap().stdout,
        expected.stdout
    );
}
