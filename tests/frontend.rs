use yuz::ast::*;
use yuz::lexer::{TokenKind as K, lex};
use yuz::parser::parse;

fn function(source: &str) -> Function {
    let mut program = parse(source).unwrap_or_else(|e| panic!("{source}: {e}"));
    let Item::Function(function) = program.items.remove(0) else {
        panic!("expected function")
    };
    function
}
fn expression(source: &str) -> Expr {
    let f = function(&format!("func main() {{ const value = {source}; }}"));
    let StmtKind::Let { value, .. } = f.body.into_iter().next().unwrap().kind else {
        panic!()
    };
    value
}

#[test]
fn declarations_imports_and_hidden_receivers() {
    let p = parse("export use std.io as io; interface Printable { func print() string; } interface Other {} export struct Point impl Printable, Other { export x float; y float32; func print() string { return \"point\"; } } export func add(ref a int32,b uint64) int throws { return a + b; }").unwrap();
    let Item::Use(u) = &p.items[0] else { panic!() };
    assert_eq!(u.path, ["std", "io"]);
    assert_eq!(u.alias.as_deref(), Some("io"));
    assert!(u.public);
    let Item::Interface(i) = &p.items[1] else {
        panic!()
    };
    assert!(i.methods[0].body.is_empty());
    let receiver = &i.methods[0].params[0];
    assert_eq!(receiver.name, "this");
    assert_eq!(receiver.ty, Type::named("Self"));
    assert!(receiver.mutable);
    let Item::Struct(s) = &p.items[3] else {
        panic!()
    };
    assert!(s.public && s.fields[0].public);
    assert_eq!(s.fields[1].ty, Type::named("float32"));
    let Item::Impl(inherent) = &p.items[4] else {
        panic!()
    };
    assert!(inherent.interface.is_none());
    assert_eq!(inherent.methods[0].params[0].name, receiver.name);
    assert_eq!(inherent.methods[0].params[0].ty, receiver.ty);
    assert!(inherent.methods[0].params[0].mutable);
    for (index, interface) in [(5, "Printable"), (6, "Other")] {
        let Item::Impl(marker) = &p.items[index] else {
            panic!()
        };
        assert_eq!(marker.target, Type::named("Point"));
        assert_eq!(marker.interface, Some(Type::named(interface)));
        assert!(marker.methods.is_empty());
    }
    let Item::Function(f) = &p.items[7] else {
        panic!()
    };
    assert!(f.public && f.throws && f.params[0].mutable);
    assert_eq!(f.params[0].ty, Type::named("int32"));
    assert_eq!(f.params[1].ty, Type::named("uint64"));
    assert_eq!(f.return_type, Type::named("int"));
}

#[test]
fn collections_generics_and_arithmetic_index_disambiguation() {
    let f = function("func identity[T Printable,U](value T) T { return value; }");
    assert_eq!(f.generics[0].bounds, [Type::named("Printable")]);
    assert!(f.generics[1].bounds.is_empty());
    let f = function(
        "func f(items List[int],view View[T],fixed Array[float32,3],maybe pkg.Item?) { var x int = 1; const y = [1,2]; identity[int](ref x); }",
    );
    assert_eq!(
        f.params[0].ty,
        Type::Named("List".into(), vec![Type::named("int")])
    );
    assert_eq!(f.params[1].ty, Type::Slice(Box::new(Type::named("T"))));
    assert_eq!(
        f.params[2].ty,
        Type::Array(Box::new(Type::named("float32")), 3)
    );
    assert_eq!(
        f.params[3].ty,
        Type::Nullable(Box::new(Type::named("pkg::Item")))
    );
    assert!(matches!(
        f.body[0].kind,
        StmtKind::Let {
            mutable: true,
            ty: Some(_),
            ..
        }
    ));
    let StmtKind::Expr(Expr {
        kind: ExprKind::Call {
            type_args, args, ..
        },
        ..
    }) = &f.body[2].kind
    else {
        panic!()
    };
    assert_eq!(type_args, &[Type::named("int")]);
    assert!(args[0].mutable);
    assert!(matches!(expression("[1,2]").kind, ExprKind::Vec(v) if v.len() == 2));
    let ExprKind::Cast { expr, ty } = expression("Array[int,3]([1,2,3])").kind else {
        panic!()
    };
    assert_eq!(ty, Type::Array(Box::new(Type::named("int")), 3));
    assert!(matches!(expr.kind, ExprKind::Vec(v) if v.len() == 3));
    let ExprKind::Call {
        callee, type_args, ..
    } = expression("items[index + 1](x)").kind
    else {
        panic!()
    };
    assert!(type_args.is_empty());
    assert!(
        matches!(callee.kind, ExprKind::Index { index, .. } if matches!(index.kind, ExprKind::Binary { op: BinaryOp::Add, .. }))
    );
    assert!(
        matches!(expression("identity[List[View[int]]](x)").kind, ExprKind::Call { type_args, .. } if type_args.len() == 1)
    );
    assert!(matches!(
        expression("a < b && c > d").kind,
        ExprKind::Binary {
            op: BinaryOp::And,
            ..
        }
    ));
    assert!(
        matches!(expression("pkg.Point { x: 1 }").kind, ExprKind::Struct { name, .. } if name == ["pkg", "Point"])
    );
}

#[test]
fn nullable_coalescing_and_throwing_syntax() {
    let ExprKind::Coalesce { left, right } = expression("a || b ?? object?.field ?? null").kind
    else {
        panic!()
    };
    assert!(matches!(
        left.kind,
        ExprKind::Binary {
            op: BinaryOp::Or,
            ..
        }
    ));
    let ExprKind::Coalesce { left, right } = right.kind else {
        panic!()
    };
    assert!(matches!(left.kind, ExprKind::SafeField { name, .. } if name == "field"));
    assert!(matches!(right.kind, ExprKind::Null));
    let f = function(
        "func f() throws { const value = try read(); try { throw value; } catch error { println(error); } return; }",
    );
    assert!(f.throws);
    assert!(matches!(
        f.body[0].kind,
        StmtKind::Let {
            value: Expr {
                kind: ExprKind::Try(_),
                ..
            },
            ..
        }
    ));
    let StmtKind::TryCatch {
        body,
        error,
        catch_body,
    } = &f.body[1].kind
    else {
        panic!()
    };
    assert_eq!(error, "error");
    assert!(matches!(body[0].kind, StmtKind::Throw(_)));
    assert_eq!(catch_body.len(), 1);
    assert!(
        matches!(expression("try read().value + 1").kind, ExprKind::Binary { left, .. } if matches!(left.kind, ExprKind::Try(_)))
    );
}

#[test]
fn closures_use_inferred_arrow_returns_or_func_blocks() {
    for (source, count) in [("x => x + 1", 1), ("(x,y) => x + y", 2), ("() => 1", 0)] {
        let ExprKind::Closure {
            params,
            return_type,
            throws,
            body,
        } = expression(source).kind
        else {
            panic!()
        };
        assert_eq!(params.len(), count);
        assert!(params.iter().all(|p| p.ty == Type::Infer));
        assert_eq!(return_type, Type::Infer);
        assert!(!throws);
        assert!(matches!(body[0].kind, StmtKind::Return(Some(_))));
    }
    let ExprKind::Closure {
        params,
        return_type,
        throws,
        body,
    } = expression("func(ref x int,y) int throws { return x + y; }").kind
    else {
        panic!()
    };
    assert!(params[0].mutable);
    assert_eq!(params[1].ty, Type::Infer);
    assert_eq!(return_type, Type::named("int"));
    assert!(throws);
    assert_eq!(body.len(), 1);
    assert!(matches!(
        expression("(x + 1) * 2").kind,
        ExprKind::Binary {
            op: BinaryOp::Mul,
            ..
        }
    ));
}

#[test]
fn switch_loops_and_parallel_use_existing_statement_ir() {
    let p = parse("enum State { running(int); idle; } func f() { switch value { case State.running(v): println(v); return; case State.idle: break; default: continue; } parallel { const job = spawn { return 3; }; } for i in 0..=3 { defer { finish(); } } while true { break; } loop { continue; } }").unwrap();
    let Item::Function(f) = &p.items[1] else {
        panic!()
    };
    let StmtKind::Match { arms, .. } = &f.body[0].kind else {
        panic!()
    };
    assert_eq!(
        arms[0].pattern,
        Pattern::Variant(
            vec!["State".into(), "running".into()],
            vec![Pattern::Binding("v".into())]
        )
    );
    assert_eq!(arms[0].body.len(), 2);
    assert_eq!(
        arms[1].pattern,
        Pattern::Variant(vec!["State".into(), "idle".into()], vec![])
    );
    assert_eq!(arms[2].pattern, Pattern::Wildcard);
    let StmtKind::Scope(body) = &f.body[1].kind else {
        panic!()
    };
    assert!(matches!(
        body[0].kind,
        StmtKind::Let {
            value: Expr {
                kind: ExprKind::Spawn(_),
                ..
            },
            ..
        }
    ));
    assert!(matches!(
        f.body[2].kind,
        StmtKind::For {
            iterable: Expr {
                kind: ExprKind::Range {
                    inclusive: true,
                    ..
                },
                ..
            },
            ..
        }
    ));
    assert!(matches!(f.body[3].kind, StmtKind::While { .. }));
    assert!(matches!(f.body[4].kind, StmtKind::Loop(_)));
}

#[test]
fn breaking_syntax_and_unrepresentable_constructs_are_rejected() {
    for source in [
        "fn f() {}",
        "pub func f() {}",
        "func f() { let x = 1; }",
        "func f(mut x int) {}",
        "func f(self int) {}",
        "func f(x dyn I) {}",
        "use std::io;",
        "func f[T]() -> T {}",
        "func f<T>() {}",
        "impl S {}",
        "func f() { value?; }",
        "func f() { scope {} }",
        "func f() { match x { _ => {} } }",
        "func f(x: int) {}",
        "struct S { x: int; }",
        "func f(x) {}",
        "func f() { return 1 }",
        "func f() { const x = if true {}; }",
        "const x = 1;",
        "var x = 1;",
        "func f() { const x = (1,2); }",
        "func f() { 1 }",
        "interface I { func f() {} }",
        "func f() { switch x { case S.a => {} } }",
        "func f() { switch x { default: default: } }",
        "func f() { try {} }",
    ] {
        assert!(
            parse(source).is_err(),
            "unexpected accepted source: {source}"
        );
    }
}

#[test]
fn lexer_spans_literals_and_nesting_bounds() {
    let source = "/* outer /* inner */ */ func 名() { const 文本 = \"猫\\n\"; null?.x ?? false; }";
    let tokens = lex(source).unwrap();
    assert_eq!(tokens[0].kind, K::Func);
    assert!(tokens.iter().any(|t| t.kind == K::SafeDot));
    assert!(tokens.iter().any(|t| t.kind == K::Coalesce));
    let text = tokens
        .iter()
        .find(|t| matches!(t.kind, K::String(_)))
        .unwrap();
    assert_eq!(text.kind, K::String("猫\n".into()));
    assert_eq!(&source[text.span.start..text.span.end], "\"猫\\n\"");
    assert_eq!(
        expression("-9223372036854775808").kind,
        ExprKind::Int(i64::MIN)
    );
    let source = "func 名() { return 文本 }";
    let error = parse(source).unwrap_err();
    assert_eq!(error.span.start, source.rfind('}').unwrap());
    assert!(error.render("u.yuz", source).starts_with("u.yuz:1:"));
    for source in [
        format!(
            "func f() {{ const x = {}0{}; }}",
            "(".repeat(100),
            ")".repeat(100)
        ),
        format!("func f() {{ const x = x{}; }}", "?.field".repeat(150)),
    ] {
        assert!(
            parse(&source)
                .unwrap_err()
                .message
                .contains("nesting limit")
        );
    }
}

#[test]
fn colon_slices_reuse_range_ast_and_preserve_indices() {
    for (source, has_start, has_end, inclusive) in [
        ("xs[a:b]", true, true, false),
        ("xs[:b]", false, true, false),
        ("xs[a:]", true, false, false),
        ("xs[:]", false, false, false),
        ("xs[a..b]", true, true, false),
        ("xs[..b]", false, true, false),
        ("xs[a..]", true, false, false),
        ("xs[..]", false, false, false),
        ("xs[a..=b]", true, true, true),
    ] {
        let ExprKind::Index { base, index } = expression(source).kind else {
            panic!("expected index: {source}");
        };
        assert!(matches!(base.kind, ExprKind::Path(p) if p == ["xs"]));
        let ExprKind::Range {
            start,
            end,
            inclusive: actual,
        } = index.kind
        else {
            panic!("expected range: {source}");
        };
        assert_eq!(start.is_some(), has_start, "{source}");
        assert_eq!(end.is_some(), has_end, "{source}");
        assert_eq!(actual, inclusive, "{source}");
        if let Some(start) = start {
            assert!(matches!(start.kind, ExprKind::Path(p) if p == ["a"]));
        }
        if let Some(end) = end {
            assert!(matches!(end.kind, ExprKind::Path(p) if p == ["b"]));
        }
    }
    for source in ["xs[0]", "xs[a]", "xs[a + 1]", "xs[indices[0]]"] {
        assert!(matches!(expression(source).kind,
            ExprKind::Index { index, .. } if !matches!(index.kind, ExprKind::Range { .. })));
    }
    let ExprKind::Index { index, .. } = expression("xs[a + 1:limits[0]]").kind else {
        panic!();
    };
    assert!(
        matches!(index.kind, ExprKind::Range { start: Some(start), end: Some(end), .. }
        if matches!(start.kind, ExprKind::Binary { .. }) && matches!(end.kind, ExprKind::Index { .. }))
    );
    assert!(matches!(expression("xs[:][0]").kind,
        ExprKind::Index { base, index } if matches!(base.kind, ExprKind::Index { .. })
        && matches!(index.kind, ExprKind::Int(0))));
    assert!(matches!(expression("xs[Point { x: 1 }.x:limit]").kind,
        ExprKind::Index { index, .. } if matches!(index.kind, ExprKind::Range { .. })));
}

#[test]
fn colon_slices_reject_steps_and_mixed_range_syntax() {
    for source in [
        "xs[a:b:c]",
        "xs[: : ]",
        "xs[: :c]",
        "xs[a: :c]",
        "xs[:b:]",
        "xs[a:b:]",
    ] {
        let error = parse(&format!("func main() {{ const value = {source}; }}")).unwrap_err();
        assert!(error.message.contains("slice step"), "{source}: {error}");
    }
    for source in [
        "xs[a..b:c]",
        "xs[a:b..c]",
        "xs[]",
        "a:b",
        "[a:b]",
        "xs[::]",
        "xs[::c]",
        "xs[a::c]",
    ] {
        assert!(
            parse(&format!("func main() {{ const value = {source}; }}")).is_err(),
            "{source}"
        );
    }
}
