use yuz::{ast::*, hir::*, vm};
fn function<'a>(checked: &'a CheckedProgram, name: &str) -> &'a Function {
    checked
        .program()
        .items
        .iter()
        .find_map(|i| match i {
            Item::Function(f) if f.name == name => Some(f),
            _ => None,
        })
        .unwrap()
}
fn collect_ids(value: &serde_json::Value, out: &mut Vec<u32>) {
    match value {
        serde_json::Value::Object(map) => {
            if let Some(id) = map.get("id") {
                out.push(id.as_u64().unwrap() as u32);
            }
            for v in map.values() {
                collect_ids(v, out);
            }
        }
        serde_json::Value::Array(values) => {
            for v in values {
                collect_ids(v, out);
            }
        }
        _ => {}
    }
}
fn overwrite_ids(value: &mut serde_json::Value) {
    match value {
        serde_json::Value::Object(map) => {
            if map.contains_key("id") {
                map.insert("id".into(), serde_json::json!(0));
            }
            for v in map.values_mut() {
                overwrite_ids(v);
            }
        }
        serde_json::Value::Array(values) => {
            for v in values {
                overwrite_ids(v);
            }
        }
        _ => {}
    }
}
#[test]
fn identity_survives_clones_moves_and_is_rebuilt_for_serialized_input() {
    let source = "func id[T](value T)T{return value;}func main(){const value=1;{const value=2;assert_eq(id(value),2);}assert_eq(value,1);}";
    let first = yuz::compile_checked(source).unwrap();
    let second = yuz::check::checked(first.program().clone()).unwrap();
    assert_eq!(first, second);
    let mut json = serde_json::to_value(first.program()).unwrap();
    let mut ids = vec![];
    collect_ids(&json, &mut ids);
    let count = ids.len();
    ids.sort_unstable();
    ids.dedup();
    assert_eq!(count, ids.len());
    overwrite_ids(&mut json);
    let ast: Program = serde_json::from_value(json).unwrap();
    assert_eq!(first, yuz::check::checked(ast).unwrap());
    for symbol in &first.semantics().symbols {
        assert_eq!(first.semantics().symbols[symbol.id.0 as usize], *symbol);
    }
    for binding in &first.semantics().bindings {
        assert!(
            first.semantics().regions[binding.region.0 as usize]
                .bindings
                .contains(&binding.id)
        );
    }
}
#[test]
fn nullable_refinements_use_binding_identity_and_do_not_destroy_outer_proofs() {
    let source = "func main(){const value int?=7;if value!=null{{const value string?=\"inner\";assert_eq(value??\"missing\",\"inner\");}assert_eq(value+1,8);assert_eq(value??0,7);}}";
    let checked = yuz::compile_checked(source).unwrap();
    let values: Vec<_> = checked
        .semantics()
        .bindings
        .iter()
        .filter(|b| b.name == "value")
        .collect();
    assert_eq!(values.len(), 2);
    assert_ne!(values[0].id, values[1].id);
    assert_ne!(values[0].region, values[1].region);
    for value in &values {
        assert!(
            checked
                .semantics()
                .expressions
                .values()
                .any(|e| e.resolution == Some(Resolution::Binding(value.id)))
        );
    }
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::execute::execute(&module).unwrap();
}
#[test]
fn generic_arguments_and_contextual_empty_values_are_checked_before_lowering() {
    let checked=yuz::compile_checked("func choose[T](empty List[T],value T)T{return value;}func main() int8{return choose([],int8(7));}").unwrap();
    let StmtKind::Return(Some(call)) = &function(&checked, "main").body[0].kind else {
        panic!()
    };
    let ExprKind::Call { callee, args, .. } = &call.kind else {
        panic!()
    };
    let m = checked.semantics();
    assert_eq!(
        m.expressions[&call.id].generic_args,
        vec![Type::named("int8")]
    );
    assert_eq!(m.expressions[&call.id].ty, Type::named("int8"));
    assert_eq!(
        m.expressions[&call.id].resolution,
        Some(Resolution::Symbol(m.symbol("choose").unwrap()))
    );
    assert!(matches!(m.expressions[&callee.id].ty, Type::Function(_)));
    assert_eq!(
        m.expressions[&args[0].value.id].ty,
        Type::Named("List".into(), vec![Type::named("int8")])
    );
    assert_eq!(
        vm::execute::execute(&vm::lower::lower_checked(&checked, "main").unwrap())
            .unwrap()
            .value
            .as_int(),
        Some(7)
    );
}
#[test]
fn aggregate_fields_methods_and_enum_tags_have_declaration_identity() {
    let checked=yuz::compile_checked("struct Box[T]{value T;func get() T{return this.value;}}enum Choice{none;some(int);}func main(){const box=Box{value:7};const method=box.get;assert_eq(method(),7);const choice=Choice.some(8);}").unwrap();
    let m = checked.semantics();
    let owner = m.symbol("Box").unwrap();
    assert!(m.expressions.values().any(|e| e.resolution
        == Some(Resolution::Field { owner, index: 0 })
        && e.ty == Type::named("T")));
    let method = m.symbol("Box::get").unwrap();
    assert!(
        m.expressions
            .values()
            .any(|e| e.resolution == Some(Resolution::Symbol(method))
                && matches!(e.ty, Type::Function(_)))
    );
    assert!(m.expressions.values().any(|e| e.resolution
        == Some(Resolution::Variant {
            owner: m.symbol("Choice").unwrap(),
            tag: 1
        })));
    // Method values now lower through the callable ABI; this fixture continues
    // to verify checked frontend declaration identity and VM acceptance.
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    vm::execute::execute(&module).unwrap();
}
#[test]
fn error_effects_ref_locations_and_cleanup_regions_are_preserved() {
    let checked=yuz::compile_checked("func fail() int throws{throw Error(\"business\");}func change(ref x int){x=2;}func main(){var x=1;defer{std.io.print(x);}change(ref x);try{try fail();}catch e{assert_eq(e.message(),\"business\");}}").unwrap();
    let m = checked.semantics();
    assert!(
        m.expressions
            .values()
            .any(|e| e.error_effect == ErrorEffect::MayThrow
                && e.resolution == Some(Resolution::Symbol(m.symbol("fail").unwrap())))
    );
    assert!(
        m.expressions
            .values()
            .any(|e| e.ownership == Ownership::Borrowed && e.category == ValueCategory::Location)
    );
    assert!(
        m.bindings
            .iter()
            .any(|b| b.name == "x" && b.mode == BindingMode::Ref)
    );
    let main = function(&checked, "main");
    let region = m.statement_regions[&main.body[1].id];
    assert!(
        m.regions[region.0 as usize]
            .defers
            .contains(&main.body[1].id)
    );
    assert!(
        m.regions[region.0 as usize]
            .bindings
            .iter()
            .any(|id| m.bindings[id.0 as usize].name == "x")
    );
}
#[test]
fn identical_statement_spans_cannot_alias_exhaustiveness_results() {
    let mut program=yuz::parser::parse("func select(x bool) int{switch x{case true:switch 2{case 1:return 1;}case false:return 2;}return 3;}func main()int{return select(false);}").unwrap();
    for item in &mut program.items {
        if let Item::Function(f) = item {
            for s in &mut f.body {
                s.span = Span::default();
            }
        }
    }
    let checked = yuz::check::checked(program).unwrap();
    let f = function(&checked, "select");
    let StmtKind::Match { arms, .. } = &f.body[0].kind else {
        panic!()
    };
    let inner = &arms[0].body[0];
    assert_ne!(f.body[0].id, inner.id);
    assert!(
        checked
            .semantics()
            .exhaustive_matches
            .contains(&f.body[0].id)
    );
    assert!(!checked.semantics().exhaustive_matches.contains(&inner.id));
    assert_eq!(
        vm::execute::execute(&vm::lower::lower_checked(&checked, "main").unwrap())
            .unwrap()
            .value
            .as_int(),
        Some(2)
    );
}

#[test]
fn explicit_interface_receivers_keep_dynamic_method_identity() {
    let checked=yuz::compile_checked("interface I{func get() int;}struct S impl I{func get() int{return 7;}}func read(x I)int{return x.get();}func main()int{return read(S{});}").unwrap();
    let m = checked.semantics();
    assert!(m.expressions.values().any(|e| e.resolution
        == Some(Resolution::InterfaceMethod {
            interface: m.symbol("I").unwrap(),
            method: m.symbol("I::get").unwrap(),
        })));
    assert!(
        m.expressions
            .values()
            .any(|e| e.resolution == Some(Resolution::Symbol(m.symbol("read").unwrap())))
    );
}
