use yuz::{ast::*, hir::*, vm};
fn main_function(checked: &CheckedProgram) -> &Function {
    checked
        .program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Function(f) if f.name == "main" => Some(f),
            _ => None,
        })
        .unwrap()
}
fn run(source: &str) -> vm::ir::Module {
    let checked = yuz::compile_checked(source).unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    vm::execute::execute(&module).unwrap();
    module
}
#[test]
fn parameters_and_declaration_nodes_have_explicit_binding_maps() {
    let checked = yuz::compile_checked("func first(x int)int{return x;}func second(x int)int{return x;}func main(){var x=1;for x in 0..2{assert(x<2);}switch x{case x:assert_eq(x,1);}try{throw Error(\"e\");}catch x{assert_eq(x.message(),\"e\");}}").unwrap();
    let m = checked.semantics();
    let a = &m.functions[&m.symbol("first").unwrap()];
    let b = &m.functions[&m.symbol("second").unwrap()];
    assert_ne!(a.params[0], b.params[0]);
    assert_eq!(m.bindings[a.params[0].0 as usize].region, a.region);
    let main = main_function(&checked);
    let local = m.statement_bindings[&main.body[0].id][0];
    let loop_var = m.statement_bindings[&main.body[1].id][0];
    let arm = m.match_arm_bindings[&(main.body[2].id, 0)][0];
    let error = m.statement_bindings[&main.body[3].id][0];
    assert_eq!(
        [local, loop_var, arm, error]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        4
    );
    for id in [local, loop_var, arm, error] {
        assert!(
            m.expressions
                .values()
                .any(|e| e.resolution == Some(Resolution::Binding(id)))
        );
    }
    vm::execute::execute(&vm::lower::lower_checked(&checked, "main").unwrap()).unwrap();
}
#[test]
fn nested_ref_projections_keep_root_identity_region_and_storage_type() {
    let checked = yuz::compile_checked("struct S{items Array[Array[int,2],2];}func accept(ref x int){}func main(){var s=S{items:Array[Array[int,2],2]([Array[int,2]([1,2]),Array[int,2]([3,4])])};accept(ref s.items[0][1]);}").unwrap();
    let main = main_function(&checked);
    let m = checked.semantics();
    let StmtKind::Expr(call) = &main.body[1].kind else {
        panic!()
    };
    let ExprKind::Call { args, .. } = &call.kind else {
        panic!()
    };
    let location = &m.expressions[&args[0].value.id];
    let p = location.place.as_ref().unwrap();
    let root = m.statement_bindings[&main.body[0].id][0];
    assert_eq!(p.root, root);
    assert_eq!(p.region, m.bindings[root.0 as usize].region);
    assert_eq!(p.storage_type, Type::named("int"));
    assert!(
        matches!(p.projections.as_slice(),[Projection::Field{owner,index:0},Projection::Index{..},Projection::Index{..}] if *owner==m.symbol("S").unwrap())
    );
    assert_eq!(location.ownership, Ownership::Borrowed);
    // This tests frontend location identity, not unimplemented ref VM execution.
}
#[test]
fn narrowed_value_reads_preserve_nullable_cell_layout_and_safe_reads_are_values() {
    let checked=yuz::compile_checked("struct S{x int;}func main(){const s S?=S{x:1};if s!=null{const value=s.x;}const safe=s?.x;const text=\"猫\";const c=text[0];}").unwrap();
    let m = checked.semantics();
    let owner = m.symbol("S").unwrap();
    let field = m
        .expressions
        .values()
        .find(|e| e.resolution == Some(Resolution::Field { owner, index: 0 }) && e.place.is_some())
        .unwrap();
    assert!(matches!(
        field.place.as_ref().unwrap().projections.as_slice(),
        [Projection::NullablePayload, Projection::Field { .. }]
    ));
    let main = main_function(&checked);
    let StmtKind::Let { value: safe, .. } = &main.body[2].kind else {
        panic!()
    };
    assert!(m.expressions[&safe.id].place.is_none());
    let StmtKind::Let {
        value: character, ..
    } = &main.body[4].kind
    else {
        panic!()
    };
    assert!(m.expressions[&character.id].place.is_none());
    assert_eq!(m.expressions[&character.id].category, ValueCategory::Value);
}
#[test]
fn slices_and_error_message_places_have_explicit_projection_kinds() {
    let checked=yuz::compile_checked("func main(){var xs=[1,2,3];const slice=xs[1:3];var e=Error(\"one\");e.message=\"two\";assert_eq(e.message,\"two\");}").unwrap();
    let main = main_function(&checked);
    let m = checked.semantics();
    let StmtKind::Let { value: slice, .. } = &main.body[1].kind else {
        panic!()
    };
    assert!(matches!(
        m.expressions[&slice.id]
            .place
            .as_ref()
            .unwrap()
            .projections
            .as_slice(),
        [Projection::Slice { .. }]
    ));
    let StmtKind::Assign { target, .. } = &main.body[3].kind else {
        panic!()
    };
    assert!(matches!(
        m.expressions[&target.id]
            .place
            .as_ref()
            .unwrap()
            .projections
            .as_slice(),
        [Projection::ErrorMessage]
    ));
    vm::execute::execute(&vm::lower::lower_checked(&checked, "main").unwrap()).unwrap();
}
#[test]
fn callable_results_are_values_not_the_callees_storage_location() {
    let checked = yuz::compile_checked(
        "func id(x int)int{return x;}func main(){const f=id;const result=f(1);}",
    )
    .unwrap();
    let main = main_function(&checked);
    let StmtKind::Let { value: call, .. } = &main.body[1].kind else {
        panic!()
    };
    let info = &checked.semantics().expressions[&call.id];
    assert!(matches!(info.resolution, Some(Resolution::Binding(_))));
    assert_eq!(info.category, ValueCategory::Value);
    assert!(info.place.is_none());
}
#[test]
fn lowering_consumes_checked_calls_and_template_generic_arguments() {
    let m = run(
        "func id[T](x T)T{return x;}func relay[T](x T)T{return id[T](x);}func main(){assert_eq(relay(int8(2)),int8(2));assert_eq(id[int](3),3);assert_eq(id[int64](4),4);assert_eq(id(5),5);}",
    );
    assert_eq!(
        m.functions.len(),
        4,
        "main, relay[int8], id[int8], id[int64]"
    );
    run("func assert(x int)int{return x+1;}func main(){if assert(2)!=3{panic(\"wrong target\");}}");
}
#[test]
fn shadowed_cells_catches_loop_headers_and_defer_registration_share_binding_identity() {
    let checked=yuz::compile_checked("func main(){var x=1;defer{std.io.print(x);}{var x=2;defer{std.io.print(x);}x=3;}x=4;for(var x=0;x<2;x+=1){assert(x<2);}try{throw Error(\"caught\");}catch x{assert_eq(x.message(),\"caught\");}}").unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    assert_eq!(vm::execute::execute(&module).unwrap().stdout, "34");
}

#[test]
fn closure_captures_are_identity_based_copies_or_shared_cells() {
    let checked=yuz::compile_checked("func main(){const stable=1;var shared=2;const read=()=>stable+shared;{var shared=3;const inner=()=>shared;assert_eq(inner(),3);}}").unwrap();
    let main = main_function(&checked);
    let m = checked.semantics();
    let stable = m.statement_bindings[&main.body[0].id][0];
    let shared = m.statement_bindings[&main.body[1].id][0];
    let StmtKind::Let { value: closure, .. } = &main.body[2].kind else {
        panic!()
    };
    assert_eq!(
        m.closures[&closure.id].captures,
        vec![
            Capture {
                binding: stable,
                mode: CaptureMode::Copy
            },
            Capture {
                binding: shared,
                mode: CaptureMode::SharedCell
            }
        ]
    );
    let StmtKind::Block(body) = &main.body[3].kind else {
        panic!()
    };
    let inner_shared = m.statement_bindings[&body[0].id][0];
    let StmtKind::Let { value: inner, .. } = &body[1].kind else {
        panic!()
    };
    assert_eq!(
        m.closures[&inner.id].captures,
        vec![Capture {
            binding: inner_shared,
            mode: CaptureMode::SharedCell
        }]
    );
    assert_ne!(shared, inner_shared);
}
#[test]
fn transitive_captures_do_not_capture_closure_owned_locals() {
    let checked=yuz::compile_checked("func main(){const outside=1;const outer=func(){var local=2;const inner=()=>outside+local;return inner();};}").unwrap();
    let main = main_function(&checked);
    let m = checked.semantics();
    let outside = m.statement_bindings[&main.body[0].id][0];
    let StmtKind::Let { value: outer, .. } = &main.body[1].kind else {
        panic!()
    };
    let ExprKind::Closure { body, .. } = &outer.kind else {
        panic!()
    };
    let local = m.statement_bindings[&body[0].id][0];
    let StmtKind::Let { value: inner, .. } = &body[1].kind else {
        panic!()
    };
    assert_eq!(
        m.closures[&outer.id].captures,
        vec![Capture {
            binding: outside,
            mode: CaptureMode::Copy
        }]
    );
    assert_eq!(
        m.closures[&inner.id].captures,
        vec![
            Capture {
                binding: outside,
                mode: CaptureMode::Copy
            },
            Capture {
                binding: local,
                mode: CaptureMode::SharedCell
            }
        ]
    );
    assert!(m.region_is_within(
        m.bindings[local.0 as usize].region,
        m.closures[&outer.id].region
    ));
}
#[test]
fn checking_a_throwing_closure_body_does_not_execute_its_error_effect() {
    let checked=yuz::compile_checked("func accept(cb func() throws){}func main(){accept(func() throws{throw Error(\"unused\");});}").unwrap();
    let main = main_function(&checked);
    let m = checked.semantics();
    let StmtKind::Expr(call) = &main.body[0].kind else {
        panic!()
    };
    let ExprKind::Call { args, .. } = &call.kind else {
        panic!()
    };
    assert_eq!(
        m.expressions[&call.id].error_effect,
        ErrorEffect::Infallible
    );
    assert_eq!(
        m.expressions[&args[0].value.id].error_effect,
        ErrorEffect::Infallible
    );
    let ExprKind::Closure { body, .. } = &args[0].value.kind else {
        panic!()
    };
    let StmtKind::Throw(value) = &body[0].kind else {
        panic!()
    };
    // Error construction is a value operation. The callable signature owns the throw effect.
    assert_eq!(
        m.expressions[&value.id].error_effect,
        ErrorEffect::Infallible
    );
    assert!(matches!(&m.expressions[&args[0].value.id].ty,Type::Function(f) if f.throws));
}
#[test]
fn task_capture_metadata_drives_verified_vm_lowering() {
    let checked = yuz::compile_checked(
        "func main(){const value=7;parallel{const task=spawn{return value;};}}",
    )
    .unwrap();
    let m = checked.semantics();
    let main = main_function(&checked);
    let value = m.statement_bindings[&main.body[0].id][0];
    let task = m.closures.values().find(|c| c.task_body).unwrap();
    assert_eq!(
        task.captures,
        vec![Capture {
            binding: value,
            mode: CaptureMode::Copy
        }]
    );
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    assert!(module.functions.iter().any(|f| {
        f.code
            .iter()
            .any(|i| matches!(i.op, vm::ir::Op::TaskSpawn { .. }))
    }));
}
