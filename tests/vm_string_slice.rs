use yuz::{
    ast::{ExprKind, Item, Span, StmtKind, Type},
    hir::ValueCategory,
    vm::{
        self,
        execute::{self, MemoryStats, Options},
        ir::{Constant, FORMAT_VERSION, Function, Instruction, LowerError, Module, Op, ValueType},
    },
};

fn checked(source: &str) -> yuz::hir::CheckedProgram {
    yuz::compile_checked(source).unwrap_or_else(|error| panic!("{source}\n{error}"))
}

fn lowered(checked: &yuz::hir::CheckedProgram, source: &str) -> Module {
    let module = vm::lower::lower_checked(checked, "main")
        .unwrap_or_else(|error| panic!("lower: {source}\n{error}"));
    vm::verify::verify(&module).unwrap_or_else(|error| panic!("verify: {source}\n{error}"));
    module
}

fn parity(source: &str) -> Module {
    let checked = checked(source);
    let module = lowered(&checked, source);
    let reference = yuz::runtime::execute(checked.program())
        .unwrap_or_else(|error| panic!("reference: {source}\n{error}"));
    let actual = execute::execute(&module).unwrap_or_else(|error| panic!("VM: {source}\n{error}"));
    assert_eq!(actual.stdout, reference.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    module
}

fn module_with_slice(
    base: ValueType,
    init: Op,
    dst: ValueType,
    end: Option<u32>,
    inclusive: bool,
) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "main".into(),
            params: vec![],
            return_type: dst.clone(),
            registers: vec![base, dst],
            code: vec![
                Instruction {
                    op: init,
                    span: Span::default(),
                },
                Instruction {
                    op: Op::Slice {
                        dst: 1,
                        base: 0,
                        start: None,
                        end,
                        inclusive,
                    },
                    span: Span::default(),
                },
                Instruction {
                    op: Op::Return { src: 1 },
                    span: Span::default(),
                },
            ],
            preserve: vec![],
            span: Span::default(),
        }],
        layouts: Vec::new(),
    }
}

#[test]
fn unicode_string_slices_cover_bounds_inclusive_and_chained_operations() {
    parity(
        r#"
        use std.string as s;
        func main() {
            const text = "A猫😀Bé";
            assert_eq(text.len(), 5);
            assert_eq(text[1:3], "猫😀");
            assert_eq(text[1..3], "猫😀");
            assert_eq(text[1..=3], "猫😀B");
            assert_eq(text[..2], "A猫");
            assert_eq(text[3..], "Bé");
            assert_eq(text[..], "A猫😀Bé");
            assert_eq(text[2:2], "");
            assert_eq(text[5:], "");
            assert_eq(text[..0], "");
            assert_eq(text[1..=1], "猫");
            assert_eq(text[..=2], "A猫😀");
            assert_eq(text[1:3][1:2], "😀");
            assert_eq(text[1:3].len(), 2);
            assert_eq(text[1:3][0], '猫');
            assert_eq(text[1:3] + "!", "猫😀!");
            assert(s.contains(text[1:3], "😀"));
            assert(!s.contains(text[..1], "猫"));
            std.io.println(text[1:3]);
            std.io.println(text[..=2]);
            std.io.println(text[4:]);
        }
        "#,
    );
}

#[test]
fn string_slices_pass_return_through_functions_and_typed_bindings() {
    parity(
        r#"
        func first(text string) string {
            return text[..=1];
        }
        func middle(text string) string {
            return text[1..3];
        }
        func tail(text string) string {
            const rest string = text[2:];
            return rest;
        }
        func wrap(text string) string {
            return "[" + text + "]";
        }
        func main() {
            const text string = "猫a😀b";
            const part string = middle(text);
            assert_eq(part, "a😀");
            assert(part == "a😀");
            assert(part != "猫a");
            assert_eq(first(text), "猫a");
            assert_eq(tail(text), "😀b");
            assert_eq(wrap(part), "[a😀]");
            assert_eq(middle("xa😀b"), "a😀");
            std.io.println(part);
            std.io.println(tail(text));
        }
        "#,
    );
}

#[test]
fn string_slice_checked_expressions_remain_plain_string_values() {
    let checked =
        checked("func main(){const text=\"猫😀\";const part string=text[1:3];const ch=text[0];}");
    let mut slice_id = None;
    for item in &checked.program().items {
        if let Item::Function(function) = item
            && function.name == "main"
        {
            for stmt in &function.body {
                if let StmtKind::Let { value, .. } = &stmt.kind
                    && let ExprKind::Index { index, .. } = &value.kind
                    && matches!(&index.kind, ExprKind::Range { .. })
                {
                    slice_id = Some(value.id);
                }
            }
        }
    }
    let expression = &checked.semantics().expressions[&slice_id.expect("string slice expression")];
    assert_eq!(expression.ty, Type::named("string"));
    assert_eq!(expression.category, ValueCategory::Value);
    assert!(expression.place.is_none());
}

#[test]
fn lowered_string_slices_use_string_registers_and_roundtrip_serialization() {
    let source = r#"
        func cut(text string) string { return text[1..3]; }
        func main() {
            const text = "猫a😀b";
            assert_eq(cut(text), "a😀");
            std.io.println(text[..=1]);
        }
    "#;
    let module = parity(source);
    let mut slices = 0;
    for function in &module.functions {
        for instruction in &function.code {
            if let Op::Slice { dst, base, .. } = &instruction.op {
                assert_eq!(function.registers[*dst as usize], ValueType::String);
                assert_eq!(function.registers[*base as usize], ValueType::String);
                slices += 1;
            }
        }
    }
    assert!(slices >= 2, "expected string slices, found {slices}");
    let encoded = serde_json::to_vec(&module).unwrap();
    let decoded: Module = serde_json::from_slice(&encoded).unwrap();
    vm::verify::verify(&decoded).unwrap();
    let expected = execute::execute(&module).unwrap();
    let actual = execute::execute(&decoded).unwrap();
    assert_eq!(actual.stdout, expected.stdout);
    assert_eq!(actual.value.to_string(), expected.value.to_string());
}

#[test]
fn string_slice_receipts_release_after_intermediate_and_returned_owners() {
    let module = parity(
        "func main(){const text=\"A猫😀B\";const slice=text[1..=2];assert_eq(slice,\"猫😀\");std.io.println(slice);}",
    );
    let stats = MemoryStats::default();
    let execution =
        execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert!(stats.peak_live_bytes() > 0);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    drop(execution);

    let returning = parity(
        "func cut(text string) string { return text[1..]; } func main() string { const text=\"A猫😀B\"; return cut(text); }",
    );
    let stats = MemoryStats::default();
    let result =
        execute::execute_with_memory_stats(&returning, &Options::default(), &stats).unwrap();
    let alias = result.value.clone();
    assert!(stats.live_allocations() > 0);
    assert!(stats.live_bytes() > 0);
    drop(result);
    assert!(stats.live_allocations() > 0);
    drop(alias);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn string_slice_runtime_bounds_fail_in_both_engines() {
    for source in [
        "func main(){const text=\"猫a😀\";const end=4;const slice=text[0:end];}",
        "func main(){const text=\"猫a😀\";const start=2;const end=1;const slice=text[start:end];}",
        "func main(){const text=\"猫a😀\";const start=4;const slice=text[start:];}",
        "func main(){const text=\"猫a😀\";const end=4;const slice=text[0..=end];}",
        "func main(){const text=\"猫a😀\";const start=-1;const slice=text[start:];}",
        "func main(){const text=\"猫a😀\";const end=-1;const slice=text[:end];}",
        "func main(){const text=\"猫a😀\";const end=-1;const slice=text[..=end];}",
    ] {
        let checked = checked(source);
        let module = lowered(&checked, source);
        let reference = yuz::runtime::execute(checked.program())
            .expect_err(&format!("reference accepted {source}"));
        assert!(!reference.message.is_empty(), "{source}");
        let vm_error = execute::execute(&module).expect_err(&format!("VM accepted {source}"));
        assert!(
            vm_error.message.contains("bounds")
                || vm_error.message.contains("negative")
                || vm_error.message.contains("integer"),
            "{source}: {vm_error}"
        );
    }
}

#[test]
fn string_slice_type_errors_and_immutable_location_rules_are_preserved() {
    for (source, needle) in [
        (
            "func main(){const text=\"abc\";const slice=text[0:1.5];}",
            "range endpoints require integers",
        ),
        (
            "func main(){const text=\"abc\";const slice=text[\"x\"];}",
            "string index requires an integer",
        ),
        (
            "func main(){const text=\"abc\";text[0:2]=\"x\";}",
            "immutable",
        ),
        ("func main(){var text=\"abc\";text[..]=\"x\";}", "immutable"),
        (
            "func main(){var text=\"abc\";text[0:2]+=\"x\";}",
            "immutable",
        ),
        (
            "func change(ref s string){}func main(){var text=\"abc\";change(ref text[1:3]);}",
            "immutable",
        ),
    ] {
        let error = yuz::compile_checked(source).unwrap_err();
        assert!(error.message.contains(needle), "{source}: {error}");
    }
}

#[test]
fn inclusive_string_slice_requires_an_end_at_parse_and_lower_layers() {
    let parse_error =
        yuz::compile_checked("func main(){const text=\"abc\";const slice=text[1..=];}")
            .unwrap_err();
    assert!(
        parse_error
            .message
            .contains("inclusive range requires an end"),
        "{parse_error}"
    );

    let mut program =
        yuz::parser::parse("func main(){const text=\"abc\";const slice=text[1..2];}").unwrap();
    for item in &mut program.items {
        if let Item::Function(function) = item
            && function.name == "main"
        {
            for stmt in &mut function.body {
                if let StmtKind::Let { value, .. } = &mut stmt.kind
                    && let ExprKind::Index { index, .. } = &mut value.kind
                    && let ExprKind::Range { end, inclusive, .. } = &mut index.kind
                {
                    *end = None;
                    *inclusive = true;
                }
            }
        }
    }
    let checked = yuz::check::checked(program).unwrap();
    let error = vm::lower::lower_checked(&checked, "main").unwrap_err();
    assert!(matches!(error, LowerError::Invalid(_)));
    assert!(
        error
            .diagnostic()
            .message
            .contains("inclusive slice needs an end"),
        "{error}"
    );
}

#[test]
fn collection_slicing_and_verifier_rejections_keep_their_contracts() {
    let module = parity(
        "func main(){const xs=[1,2,3,4];const view=xs[1:3];assert_eq(view.len(),2);assert_eq(view[0],2);assert_eq(view[1],3);std.io.println(view[1]);}",
    );
    let mut found = false;
    for function in &module.functions {
        for instruction in &function.code {
            if let Op::Slice { dst, .. } = &instruction.op {
                assert_eq!(
                    function.registers[*dst as usize],
                    ValueType::Slice {
                        element: Box::new(ValueType::int()),
                    }
                );
                found = true;
            }
        }
    }
    assert!(found);

    let base_error = vm::verify::verify(&module_with_slice(
        ValueType::String,
        Op::Constant {
            dst: 0,
            value: Constant::String("abc".into()),
        },
        ValueType::Slice {
            element: Box::new(ValueType::Char),
        },
        None,
        false,
    ))
    .unwrap_err();
    assert!(
        base_error
            .message
            .contains("string slice destination must be string"),
        "{base_error}"
    );

    let collection_error = vm::verify::verify(&module_with_slice(
        ValueType::List {
            element: Box::new(ValueType::Char),
        },
        Op::List {
            dst: 0,
            values: vec![],
        },
        ValueType::String,
        None,
        false,
    ))
    .unwrap_err();
    assert!(
        collection_error
            .message
            .contains("slice destination element type mismatch"),
        "{collection_error}"
    );

    let inclusive_error = vm::verify::verify(&module_with_slice(
        ValueType::String,
        Op::Constant {
            dst: 0,
            value: Constant::String("abc".into()),
        },
        ValueType::String,
        None,
        true,
    ))
    .unwrap_err();
    assert!(
        inclusive_error
            .message
            .contains("inclusive slice requires an end"),
        "{inclusive_error}"
    );
}
