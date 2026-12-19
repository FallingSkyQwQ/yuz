use yuz::ast::{Expr, ExprKind, Item, Program, StmtKind};
use yuz::lexer::{TokenKind, lex};
use yuz::{compile, parser, runtime, vm};

const HIGH: u64 = 1_u64 << 63;
const MAX: u64 = u64::MAX;

fn both(source: &str) -> vm::ir::Module {
    let program = compile(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference = runtime::execute(&program).unwrap();
    let module = vm::lower::lower(&program, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    let bytecode = vm::execute::execute(&module).unwrap();
    assert_eq!(bytecode.stdout, reference.stdout, "{source}");
    module
}
fn reject(source: &str, needle: &str) {
    let error = compile(source).unwrap_err();
    assert!(
        error.message.contains(needle),
        "{source}: expected {needle}, got {error}"
    );
}
fn initializer(program: &Program, index: usize) -> &Expr {
    let main = program
        .items
        .iter()
        .find_map(|item| match item {
            Item::Function(function) if function.name == "main" => Some(function),
            _ => None,
        })
        .expect("function");
    let StmtKind::Let { value, .. } = &main.body[index].kind else {
        panic!("initializer")
    };
    value
}

#[test]
fn lexer_preserves_full_u64_in_every_radix_and_rejects_overflow() {
    for (text, value) in [
        ("9223372036854775808", HIGH),
        ("18_446_744_073_709_551_615", MAX),
        ("0xffff_ffff_ffff_ffff", MAX),
        ("0o1777777777777777777777", MAX),
        (
            "0b1111111111111111111111111111111111111111111111111111111111111111",
            MAX,
        ),
    ] {
        let tokens = lex(text).unwrap();
        assert_eq!(tokens[0].kind, TokenKind::Int(value));
        assert_eq!(tokens[0].span.start, 0);
        assert_eq!(tokens[0].span.end, text.len());
    }
    for text in [
        "18446744073709551616",
        "0x10000000000000000",
        "0o2000000000000000000000",
        "0b10000000000000000000000000000000000000000000000000000000000000000",
    ] {
        assert!(
            lex(text).unwrap_err().message.contains("too large"),
            "{text}"
        );
        reject(
            &format!("func main(){{const x uint64={text};}}"),
            "too large",
        );
        reject(&format!("func main(){{const x=-{text};}}"), "too large");
    }
}

#[test]
fn ast_serialization_preserves_unsigned_magnitude_and_literal_spans() {
    let source = "func main(){const 名 uint64=18446744073709551615;const hi uint64=(9223372036854775808);const min=-9223372036854775808;const small=9223372036854775807;}";
    let program = compile(source).unwrap();
    assert_eq!(initializer(&program, 0).kind, ExprKind::UInt(MAX));
    assert_eq!(initializer(&program, 1).kind, ExprKind::UInt(HIGH));
    assert_eq!(initializer(&program, 2).kind, ExprKind::Int(i64::MIN));
    assert_eq!(initializer(&program, 3).kind, ExprKind::Int(i64::MAX));
    for (index, text) in [
        "18446744073709551615",
        "(9223372036854775808)",
        "-9223372036854775808",
        "9223372036854775807",
    ]
    .iter()
    .enumerate()
    {
        let span = initializer(&program, index).span;
        assert_eq!(&source[span.start..span.end], *text);
    }
    let json = serde_json::to_string(&program).unwrap();
    assert!(json.contains("\"UInt\":18446744073709551615"));
    let restored: Program = serde_json::from_str(&json).unwrap();
    assert_eq!(restored, program);
    assert_eq!(runtime::execute(&restored).unwrap().stdout, "");
}

#[test]
fn high_literals_require_explicit_uint64_context_not_default_inference() {
    for body in [
        "const x=9223372036854775808;",
        "var x=18446744073709551615;",
        "std.io.println(18446744073709551615);",
        "const xs=[18446744073709551615];",
        "const x=18446744073709551615+1;",
        "const x=1+18446744073709551615;",
        "const x int64=9223372036854775808;",
        "const x uint32=18446744073709551615;",
        "const x float64=18446744073709551615;",
        "const x int64?=9223372036854775808;",
        "const xs List[int64]=[18446744073709551615];",
        "const xs=Array[uint32,1]([18446744073709551615]);",
        "18446744073709551615;",
    ] {
        reject(&format!("func main(){{{body}}}"), "uint64 context");
    }
    reject(
        "func id[T](x T) T{return x;}func main(){id(18446744073709551615);}",
        "uint64 context",
    );
    reject(
        "func f(x int64){}func main(){f(9223372036854775808);}",
        "uint64 context",
    );
    reject(
        "func f() int64{return 9223372036854775808;}func main(){}",
        "uint64 context",
    );
    reject(
        "struct S{x int64;}func main(){const x=S{x:9223372036854775808};}",
        "uint64 context",
    );
}

#[test]
fn default_integer_and_signed_minimum_remain_int64() {
    let source = "func main() int64 {const x=9223372036854775807;const min=-(9223372036854775808);assert_eq(min,-9223372036854775808);std.io.println(min);return x;}";
    both(source);
    let program = compile(source).unwrap();
    assert!(matches!(
        runtime::execute(&program).unwrap().value,
        runtime::Value::Int(i64::MAX)
    ));
    assert_eq!(initializer(&program, 1).kind, ExprKind::Int(i64::MIN));
}

#[test]
fn negative_boundaries_and_unsigned_negative_initializers_are_rejected() {
    for magnitude in ["9223372036854775809", "18446744073709551615"] {
        for expression in [format!("-{magnitude}"), format!("-({magnitude})")] {
            for ty in ["int64", "uint64", "int64?", "uint64?"] {
                reject(
                    &format!("func main(){{const x {ty}={expression};}}"),
                    "negative integer literal",
                );
            }
            reject(
                &format!("func main(){{const x=int64({expression});}}"),
                "negative integer literal",
            );
        }
    }
    for ty in ["uint8", "uint16", "uint32", "uint64", "uint64?"] {
        for expression in [
            "-1",
            "-(1)",
            "-9223372036854775808",
            "-(9223372036854775808)",
        ] {
            reject(
                &format!("func main(){{const x {ty}={expression};}}"),
                "does not fit",
            );
        }
    }
    both(
        "func main(){const x int64=-9223372036854775808;const y int64=9223372036854775807;std.io.println(x);std.io.println(y);}",
    );
}

#[test]
fn typed_returns_arguments_assignment_lists_and_arrays_run_in_both_engines() {
    both(
        r#"
        func identity(x uint64) uint64 {return x;}
        func maximum() uint64 {return 18446744073709551615;}
        func first(xs List[uint64]) uint64 {return xs[0];}
        func fixed(xs Array[uint64,2]) uint64 {return xs[1];}
        func main(){
            var high uint64=9223372036854775808;
            high=18446744073709551615;
            const xs List[uint64]=[9223372036854775808,18446744073709551615];
            const a=Array[uint64,2]([9223372036854775808,18446744073709551615]);
            assert_eq(high,maximum());
            assert_eq(identity(18446744073709551615),maximum());
            assert_eq(first([18446744073709551615]),maximum());
            assert_eq(fixed(Array[uint64,2]([9223372036854775808,18446744073709551615])),maximum());
            std.io.println(high);std.io.println(xs[0]);std.io.println(a[1]);
        }
    "#,
    );
}

#[test]
fn nullable_and_field_contexts_run_in_reference_without_implicit_cross_type_casts() {
    // Nullable/struct values are an existing reference-only language subset.
    let source = r#"
        struct Numbers { high uint64; maybe uint64?; values List[uint64]; }
        func value() uint64? {return 18446744073709551615;}
        func echo(x uint64?) uint64? {return x;}
        func main(){
            var high uint64?=9223372036854775808;
            high=18446744073709551615;
            const n=Numbers{high:18446744073709551615,maybe:9223372036854775808,values:[18446744073709551615]};
            const xs List[uint64?]=[9223372036854775808,18446744073709551615,null];
            const a=Array[uint64?,2]([18446744073709551615,null]);
            assert_eq(high,value());assert_eq(echo(18446744073709551615),value());
            assert_eq(n.high,n.values[0]);assert_eq(n.maybe,xs[0]);assert_eq(a[0],value());
            std.io.println(n.high);std.io.println(high);std.io.println(xs[0]);
        }
    "#;
    let execution = runtime::execute(&compile(source).unwrap()).unwrap();
    assert_eq!(
        execution.stdout,
        "18446744073709551615\n18446744073709551615\n9223372036854775808\n"
    );
    reject("func main(){const x uint64=1;const y int64=x;}", "expected");
    reject("func main(){const x int64=1;const y uint64=x;}", "expected");
    reject(
        "func main(){const y float64=uint64(18446744073709551615);}",
        "expected",
    );
}

#[test]
fn explicit_numeric_conversions_consume_unsigned_raw_magnitude() {
    both(
        r#"
        func main(){
            const max uint64=18446744073709551615;
            assert_eq(uint64(18446744073709551615),max);
            assert_eq(int8(18446744073709551615),int8(-1));
            assert_eq(int16(18446744073709551615),int16(-1));
            assert_eq(int32(18446744073709551615),int32(-1));
            assert_eq(int64(18446744073709551615),-1);
            assert_eq(uint8(18446744073709551615),uint8(255));
            assert_eq(uint16(18446744073709551615),uint16(65535));
            assert_eq(uint32(18446744073709551615),uint32(4294967295));
            assert_eq(int64(9223372036854775808),-9223372036854775808);
            assert_eq(int8(9223372036854775808),int8(0));
            assert_eq(float64(18446744073709551615),18446744073709551616.0);
            assert_eq(float32(18446744073709551615),float32(18446744073709551616.0));
            assert_eq(float64(9223372036854775808),9223372036854775808.0);
            assert_eq(uint64(-1),max);
            std.io.println(max);std.io.println(int8(18446744073709551615));std.io.println(float64(18446744073709551615));
        }
    "#,
    );
}

#[test]
fn high_bit_comparison_accepts_context_from_either_typed_operand() {
    both(
        r#"
        func low() uint64 {return 1;}
        func id[T](x T) T{return x;}
        func main(){
            const high uint64=9223372036854775808;
            const max uint64=18446744073709551615;
            const xs=Array[uint64,1]([9223372036854775808]);
            assert(max>high);assert(high<max);
            assert(high<18446744073709551615);assert(18446744073709551615>high);
            assert(9223372036854775808==high);assert(max>=18446744073709551615);
            assert(18446744073709551615>low());assert(18446744073709551615>xs[0]);
            assert(18446744073709551615>id[uint64](1));
            assert((18446744073709551615-1)>high);
            std.io.println(max>high);
        }
    "#,
    );
}

#[test]
fn uint64_arithmetic_wraps_and_uses_unsigned_division_remainder_and_shifts() {
    both(
        r#"
        func main(){
            const max uint64=18446744073709551615;
            const high uint64=9223372036854775808;
            const zero uint64=18446744073709551615+1;
            const wrap uint64=9223372036854775808*2;
            const half uint64=(9223372036854775807+1)/2;
            assert_eq(zero,uint64(0));assert_eq(wrap,uint64(0));
            assert_eq(half,uint64(4611686018427387904));
            assert_eq(max+1,uint64(0));assert_eq(high*2,uint64(0));
            assert_eq(uint64(0)-1,max);
            assert_eq(max/2,uint64(9223372036854775807));assert_eq(max%2,uint64(1));
            assert_eq(max>>63,uint64(1));assert_eq(high<<1,uint64(0));
            assert_eq(max^high,uint64(9223372036854775807));
            std.io.println(zero);std.io.println(wrap);std.io.println(half);std.io.println(max/2);
        }
    "#,
    );
}

#[test]
fn generic_uint64_instances_share_typed_constants_in_reference_and_vm() {
    let module = both(
        r#"
        func id[T](x T) T{return x;}
        func relay[T](x T) T{return id[T](x);}
        func first[T](xs Array[T,2]) T{return xs[0];}
        func main(){
            const high uint64=9223372036854775808;
            assert_eq(id[uint64](18446744073709551615),uint64(18446744073709551615));
            assert_eq(id(high),high);
            assert_eq(relay[uint64](18446744073709551615),uint64(18446744073709551615));
            assert_eq(first[uint64](Array[uint64,2]([18446744073709551615,9223372036854775808])),uint64(18446744073709551615));
            std.io.println(id[uint64](18446744073709551615));std.io.println(relay(high));
        }
    "#,
    );
    assert_eq!(
        module
            .functions
            .iter()
            .filter(|f| f.name.starts_with("id$"))
            .count(),
        1
    );
    let scalar = module
        .functions
        .iter()
        .position(|f| f.name.starts_with("id$"))
        .unwrap();
    assert!(
        yuz::jit::emit::eligible_functions(&module)
            .unwrap()
            .contains(&(scalar as u32))
    );
}

#[test]
fn package_and_vm_serialization_keep_u64_constants_and_source_spans() {
    let source = "func main(){const 名 uint64=18446744073709551615;std.io.println(名);}";
    let program = compile(source).unwrap();
    let module = both(source);
    let json = serde_json::to_string(&module).unwrap();
    let restored: vm::ir::Module = serde_json::from_str(&json).unwrap();
    assert_eq!(module, restored);
    assert_eq!(
        vm::execute::execute(&restored).unwrap().stdout,
        "18446744073709551615\n"
    );
    let constant = module
        .functions
        .iter()
        .flat_map(|f| &f.code)
        .find(|ins| {
            matches!(
                ins.op,
                vm::ir::Op::Constant {
                    value: vm::ir::Constant::Int(MAX),
                    ..
                }
            )
        })
        .unwrap();
    assert_eq!(
        &source[constant.span.start..constant.span.end],
        "18446744073709551615"
    );
    let mut package = yuz::artifact::Package::new(
        program,
        "uint.yuz".into(),
        source.into(),
        Default::default(),
    );
    package.bytecode = Some(module);
    package.representation = "register-bytecode".into();
    package.validate().unwrap();
    let restored: yuz::artifact::Package =
        serde_json::from_str(&serde_json::to_string(&package).unwrap()).unwrap();
    restored.validate().unwrap();
    assert_eq!(restored.program, package.program);
    assert_eq!(restored.bytecode, package.bytecode);
    let Item::Function(main) = restored
        .program
        .items
        .iter()
        .find(|item| matches!(item, Item::Function(function) if function.name == "main"))
        .unwrap()
    else {
        panic!()
    };
    assert_eq!(main.span.source, 0);
}

#[test]
fn parser_accepts_large_magnitude_before_checker_applies_context_policy() {
    let program = parser::parse("func main(){const x=18446744073709551615;}").unwrap();
    assert_eq!(initializer(&program, 0).kind, ExprKind::UInt(MAX));
    assert!(
        yuz::check::check(&program)
            .unwrap_err()
            .message
            .contains("uint64 context")
    );
    assert!(
        vm::lower::lower(&program, "main")
            .unwrap_err()
            .to_string()
            .contains("uint64 context")
    );
}
#[test]
fn uint64_context_survives_nested_literal_arithmetic_and_generic_calls() {
    both(
        r#"
        func id[T](x T) T{return x;}
        func small(x uint64) uint64{return x;}
        func pick[T](a T,b T) T{return b;}
        func half() uint64{return (9223372036854775807+1)/2;}
        func main(){
            const expected uint64=4611686018427387904;
            const high uint64=9223372036854775808;
            assert_eq(small((9223372036854775807+1)/2),expected);
            assert_eq(half(),expected);
            assert_eq(id[uint64]((9223372036854775807+1)/2),expected);
            assert_eq(pick(uint64(0),(9223372036854775807+1)/2),expected);
            assert(((9223372036854775807+1)/2)<high);
            assert_eq(((9223372036854775807+1)/2)+expected,high);
            std.io.println(id[uint64]((9223372036854775807+1)/2));
        }
    "#,
    );
}

#[test]
fn all_positive_high_bit_boundaries_have_unsigned_values_and_scalar_ir() {
    for value in [HIGH, HIGH + 1, HIGH + 255, MAX - 1, MAX] {
        let source = format!("func main() uint64{{const x uint64={value};return x;}}");
        let module = both(&source);
        let reference = runtime::execute(&compile(&source).unwrap()).unwrap();
        assert_eq!(reference.stdout, "");
        assert!(
            matches!(reference.value, runtime::Value::Integer{value:raw,bits:64,unsigned:true} if raw as u64==value)
        );
        assert!(
            yuz::jit::emit::eligible_functions(&module)
                .unwrap()
                .contains(&module.entry)
        );
    }
}
#[test]
fn reference_typed_callables_and_generic_fields_keep_uint64_literal_context() {
    let source = r#"
        struct Box[T]{value T;func echo[U](x U) U{return x;}}
        func id[T](x T) T{return x;}
        func main(){
            const b Box[uint64]=Box{value:18446744073709551615};
            const c Box[uint64]=Box{value:(9223372036854775807+1)/2};
            const expected uint64=4611686018427387904;
            const f func(uint64) uint64=id;
            const g func(uint64) uint64=func(x){return 18446744073709551615;};
            assert_eq(f(18446744073709551615),b.value);
            assert_eq(f((9223372036854775807+1)/2),expected);
            assert_eq(g(9223372036854775808),b.value);
            assert_eq(c.value,expected);
            assert_eq(b.echo[uint64]((9223372036854775807+1)/2),expected);
            const xs List[uint64?]=[(9223372036854775807+1)/2,null];
            const a=Array[uint64?,1]([(9223372036854775807+1)/2]);
            assert_eq(xs[0],a[0]);
            std.io.println(b.value);std.io.println(c.value);std.io.println(xs[0]);
        }
    "#;
    let execution = runtime::execute(&compile(source).unwrap()).unwrap();
    assert_eq!(
        execution.stdout,
        "18446744073709551615\n4611686018427387904\n4611686018427387904\n"
    );
}

#[test]
fn unsigned_literal_source_id_and_utf8_boundaries_are_validated_in_packages() {
    let source = "func main(){const 名 uint64=18446744073709551615;}";
    let loaded = yuz::modules::load_project(
        source,
        "uint.yuz",
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")),
        "app",
    )
    .unwrap();
    assert_eq!(initializer(&loaded.program, 0).kind, ExprKind::UInt(MAX));
    let mut package = yuz::artifact::Package::new(
        loaded.program,
        "uint.yuz".into(),
        source.into(),
        Default::default(),
    );
    package.sources = loaded.sources;
    let source_id = package
        .sources
        .add("other.yuz".into(), source.into())
        .unwrap();
    let Item::Function(main) = package.program.items.last_mut().unwrap() else {
        panic!()
    };
    let StmtKind::Let { value, .. } = &mut main.body[0].kind else {
        panic!()
    };
    value.span.source = source_id;
    package.validate().unwrap();
    let restored: yuz::artifact::Package =
        serde_json::from_str(&serde_json::to_string(&package).unwrap()).unwrap();
    restored.validate().unwrap();
    assert_eq!(initializer(&restored.program, 0).span.source, source_id);
    let mut invalid = restored.clone();
    let Item::Function(main) = invalid.program.items.last_mut().unwrap() else {
        panic!()
    };
    let StmtKind::Let { value, .. } = &mut main.body[0].kind else {
        panic!()
    };
    value.span.source = 99;
    assert!(invalid.validate().unwrap_err().contains("source identity"));
    let mut invalid = restored;
    let Item::Function(main) = invalid.program.items.last_mut().unwrap() else {
        panic!()
    };
    let StmtKind::Let { value, .. } = &mut main.body[0].kind else {
        panic!()
    };
    value.span.start = source.find('名').unwrap() + 1;
    assert!(invalid.validate().unwrap_err().contains("source span"));
}

#[test]
fn obtaining_uint64_context_does_not_execute_rhs_during_lowering_or_twice_at_runtime() {
    let source = r#"
        func right() uint64 {std.io.println("right");return 1;}
        func main(){const zero=18446744073709551615+right();std.io.println(zero);}
    "#;
    let module = both(source);
    assert_eq!(vm::execute::execute(&module).unwrap().stdout, "right\n0\n");
    let main = &module.functions[module.entry as usize];
    let constant = main
        .code
        .iter()
        .position(|ins| {
            matches!(
                ins.op,
                vm::ir::Op::Constant {
                    value: vm::ir::Constant::Int(MAX),
                    ..
                }
            )
        })
        .unwrap();
    let call = main
        .code
        .iter()
        .position(|ins| matches!(ins.op, vm::ir::Op::Call { .. }))
        .unwrap();
    assert!(constant < call);
}

#[test]
fn numeric_rhs_context_keeps_failure_before_rhs_effects() {
    let source = "func right() uint64{std.io.println(\"right\");return 1;}func main(){const result=(1/0)+right();}";
    let program = compile(source).unwrap();
    let module = vm::lower::lower(&program, "main").unwrap();
    let main = &module.functions[module.entry as usize];
    let divide = main
        .code
        .iter()
        .position(|i| {
            matches!(
                i.op,
                vm::ir::Op::Binary {
                    op: yuz::ast::BinaryOp::Div,
                    ..
                }
            )
        })
        .unwrap();
    let call = main
        .code
        .iter()
        .position(|i| matches!(i.op, vm::ir::Op::Call { .. }))
        .unwrap();
    assert!(divide < call);
    assert!(
        runtime::execute(&program)
            .unwrap_err()
            .message
            .contains("division by zero")
    );
    assert!(
        vm::execute::execute(&module)
            .unwrap_err()
            .message
            .contains("division by zero")
    );
}

#[test]
fn numeric_context_does_not_coerce_null_comparisons_or_lose_nullable_widths() {
    let source = "struct P{x int8;child P?;}func main(){var n int8?=null;assert(n==null);const value=n??127;assert_eq(value+1,int8(-128));const p P?=null;const field=p?.child?.x??127;assert_eq(field+1,int8(-128));n=1;assert(n!=null);}";
    runtime::execute(&compile(source).unwrap()).unwrap();
    let invalid =
        parser::parse("func main(){const a int8=1;const b int16=2;const value=a+b;}").unwrap();
    assert!(
        runtime::execute(&invalid)
            .unwrap_err()
            .message
            .contains("widths must match")
    );
}
