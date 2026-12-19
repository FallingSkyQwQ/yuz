//! Small contract/reference checks; no CLI, native compiler, or pressure workload.
use std::collections::{BTreeMap, BTreeSet};
use yuz::stdlib::{
    BUILTINS, CallEffect, CallShapeError, HOST_CALLS, ParameterConstraint as P,
    ResultConstraint as R, SPECIAL_CALLS, StandardCall as S, WeakTargetKind,
};

#[test]
fn existing_exports_have_one_canonical_contract_and_import_identity() {
    let mut names = BTreeSet::new();
    for call in BUILTINS
        .iter()
        .copied()
        .map(S::Builtin)
        .chain(SPECIAL_CALLS.iter().copied())
        .chain(HOST_CALLS.iter().copied().map(S::Host))
    {
        assert!(names.insert(call.name()));
        assert_eq!(S::from_name(call.name()), Some(call));
        assert_eq!(S::from_name(&format!("std::{}", call.name())), Some(call));
        let import = format!(
            "use std.{} as unused;func main(){{}}",
            call.name().replace("::", ".")
        );
        yuz::compile(&import).unwrap();
        let contract = call.contract();
        assert_eq!(contract.check_shape(contract.arity(), false, 0), Ok(()));
        let too_few = contract.arity().saturating_sub(1);
        if contract.arity() > 0 {
            assert_eq!(
                contract.check_shape(too_few, false, 0),
                Err(CallShapeError::Arity {
                    expected: contract.arity(),
                    actual: too_few
                }),
            );
        }
        assert_eq!(
            contract.check_shape(contract.arity() + 1, false, 0),
            Err(CallShapeError::Arity {
                expected: contract.arity(),
                actual: contract.arity() + 1
            })
        );
        assert_eq!(
            contract.check_shape(contract.arity(), true, 0),
            Err(CallShapeError::RefArguments)
        );
        assert_eq!(
            contract.check_shape(contract.arity(), false, 1),
            Err(CallShapeError::GenericArguments)
        );
    }
    for unknown in [
        "std::std::Error",
        "Error::extra",
        "fs::read_text",
        "resource::readText::extra",
        "weak::get",
        "math::parse",
        "time::sleep",
        "process::shell",
    ] {
        assert_eq!(S::from_name(unknown), None, "{unknown}");
    }
}

#[test]
fn special_calls_distinguish_business_error_diagnostic_and_bottom_result() {
    for (call, parameter, result, effect) in [
        (S::Error, P::String, R::Error, CallEffect::None),
        (S::Panic, P::Any, R::Never, CallEffect::Diagnostic),
        (
            S::Weak,
            P::ManagedWeakTarget,
            R::WeakOfFirst,
            CallEffect::None,
        ),
        (S::ReadText, P::String, R::String, CallEffect::BusinessError),
        (
            S::ReadResourceText,
            P::String,
            R::String,
            CallEffect::BusinessError,
        ),
    ] {
        let contract = call.contract();
        assert_eq!(contract.parameters, &[parameter]);
        assert_eq!(contract.result, result);
        assert_eq!(contract.effect, effect);
        assert_eq!(
            contract.throws(),
            matches!(call, S::ReadText | S::ReadResourceText)
        );
        assert_eq!(contract.never_returns(), call == S::Panic);
    }
    for builtin in BUILTINS {
        assert!(!builtin.contract().throws());
        assert!(!builtin.contract().never_returns());
        assert_eq!(builtin.contract(), S::Builtin(*builtin).contract());
    }
    for kind in [
        WeakTargetKind::List,
        WeakTargetKind::View,
        WeakTargetKind::AnonymousClosure,
    ] {
        assert!(kind.is_supported());
    }
    for kind in [WeakTargetKind::NamedCallable, WeakTargetKind::Other] {
        assert!(!kind.is_supported());
    }
}

#[test]
fn preserving_math_and_view_string_constraints_do_not_widen() {
    use yuz::stdlib::Builtin as B;
    for builtin in [B::Min, B::Max] {
        let contract = builtin.contract();
        assert_eq!(contract.parameters, &[P::Numeric, P::NumericSameAsFirst]);
        assert_eq!(contract.result, R::SameAsFirst);
    }
    assert_eq!(B::Abs.contract().parameters, &[P::Numeric]);
    assert_eq!(B::Pow.contract().parameters, &[P::Numeric, P::Numeric]);
    assert_eq!(B::Pow.contract().result, R::Float64);
    assert_eq!(B::Join.contract().parameters, &[P::StringView, P::String]);
    assert_eq!(B::Split.contract().result, R::StringList);
    assert_eq!(B::Assert.contract().effect, CallEffect::Diagnostic);
    assert_eq!(B::AssertEq.contract().effect, CallEffect::Diagnostic);
}

#[test]
fn resource_aliases_preserve_utf8_empty_values_and_catchable_errors() {
    let program = yuz::compile(
        r#"
        use std.Error as Failure;
        use std.resource.readText as read;
        use std.weak as makeWeak;
        func main() string {
            try {
                assert_eq(read("unicode"), "猫😀\0");
                assert_eq(read("empty"), "");
            } catch e { panic("unexpected resource error"); }
            try { read("missing"); panic("unreachable"); }
            catch e { assert_eq(e.message(), "resource `missing` not found"); }
            try { read("invalid"); panic("unreachable"); }
            catch e { assert(e.message() != ""); }
            const values=[1];
            assert(makeWeak(values).get()!=null);
            const view=values[:];
            assert(makeWeak(view).get()!=null);
            const closure=()=>7;
            assert(makeWeak(closure).get()!=null);
            const error=Failure("ok猫");
            return error.message();
        }
    "#,
    )
    .unwrap();
    let resources = BTreeMap::from([
        ("unicode".into(), "猫😀\0".as_bytes().to_vec()),
        ("empty".into(), Vec::new()),
        ("invalid".into(), vec![0xff]),
    ]);
    let result = yuz::runtime::execute_with_resources(&program, &resources).unwrap();
    assert_eq!(result.value.as_str(), Some("ok猫"));
}

#[test]
fn panic_alias_is_not_a_business_error_and_accepts_nonstring_payloads() {
    for (name, import) in [
        ("panic", ""),
        ("std.panic", ""),
        ("fail", "use std.panic as fail;"),
    ] {
        let source = format!("{import}func main(){{try{{{name}(17);}}catch e{{assert(false);}}}}");
        let program = yuz::compile(&source).unwrap();
        let error = yuz::runtime::execute(&program).unwrap_err();
        assert!(error.message.starts_with("panic: 17"), "{error}");
    }
}

#[test]
fn checker_and_unchecked_reference_reject_malformed_special_calls() {
    for call in [
        "Error()",
        "panic()",
        "weak()",
        "std.fs.readText()",
        "std.resource.readText()",
        "Error(\"a\",\"b\")",
        "weak([1],[2])",
    ] {
        let source = format!("func main(){{try{{{call};}}catch e{{}}}}");
        assert!(yuz::compile(&source).is_err(), "checker accepted {call}");
        let program = yuz::parser::parse(&source).unwrap();
        let error = yuz::runtime::execute(&program).unwrap_err();
        assert!(error.message.contains("arguments"), "{call}: {error}");
    }
    for call in ["Error(1)", "std.fs.readText(1)", "std.resource.readText(1)"] {
        let source = format!("func main(){{try{{{call};}}catch e{{}}}}");
        assert!(yuz::compile(&source).is_err(), "checker accepted {call}");
        let error = yuz::runtime::execute(&yuz::parser::parse(&source).unwrap()).unwrap_err();
        assert!(error.message.contains("string"), "{call}: {error}");
    }
    for call in [
        "Error[int](\"x\")",
        "panic[int](\"x\")",
        "weak[int]([1])",
        "std.resource.readText[int](\"x\")",
        "std.fs.readText[int](\"x\")",
    ] {
        let source = format!("func main(){{try{{{call};}}catch e{{}}}}");
        assert!(yuz::compile(&source).is_err(), "checker accepted {call}");
        let error = yuz::runtime::execute(&yuz::parser::parse(&source).unwrap()).unwrap_err();
        assert!(
            error.message.contains("generic arguments"),
            "{call}: {error}"
        );
    }
    for name in [
        "Error",
        "panic",
        "weak",
        "std.resource.readText",
        "std.fs.readText",
    ] {
        let source = format!("func main(){{var value=\"x\";try{{{name}(ref value);}}catch e{{}}}}");
        assert!(yuz::compile(&source).is_err(), "checker accepted {name}");
        let error = yuz::runtime::execute(&yuz::parser::parse(&source).unwrap()).unwrap_err();
        assert!(error.message.contains("ref arguments"), "{name}: {error}");
    }
    for call in [
        "weak(1)",
        "weak(\"text\")",
        "weak(Array[int,1]([1]))",
        "weak(named)",
    ] {
        let source = format!("func named(){{}}func main(){{{call};}}");
        assert!(yuz::compile(&source).is_err(), "checker accepted {call}");
        let error = yuz::runtime::execute(&yuz::parser::parse(&source).unwrap()).unwrap_err();
        assert!(error.message.contains("weak requires"), "{call}: {error}");
    }
}

#[test]
fn callback_contracts_have_conditional_effects_and_share_contextual_types() {
    use yuz::{
        ast::{FunctionType, Type},
        stdlib::{HostCall, ParameterConstraint as P},
    };
    let any = HostCall::CollectionAny.contract();
    assert_eq!(any.callback_argument(), Some(1));
    assert!(!any.throws_with_callback(false));
    assert!(any.throws_with_callback(true));
    let fold = HostCall::CollectionFold.contract();
    assert_eq!(fold.callback_argument(), Some(2));
    let Type::Function(FunctionType {
        params,
        return_type,
        throws,
    }) = P::FoldStep
        .callback_hint(&Type::named("int"), Some(&Type::named("string")))
        .unwrap()
    else {
        panic!("function hint");
    };
    assert_eq!(params[0].ty, Type::named("string"));
    assert_eq!(params[1].ty, Type::named("int"));
    assert_eq!(*return_type, Type::named("string"));
    assert!(throws);
    assert!(params.iter().all(|param| !param.mutable));
    assert_eq!(
        HostCall::ParseUInt8.contract().result.concrete_type(),
        Some(Type::named("uint8"))
    );
    assert_eq!(
        HostCall::ProcessRun.contract().result.concrete_type(),
        Some(Type::named("process::Output"))
    );
    assert!(HostCall::ReadBytes.contract().throws_with_callback(false));
}

#[test]
fn versioned_host_call_serialization_keeps_named_width_variants() {
    use yuz::stdlib::HostCall;
    for call in HOST_CALLS {
        let encoded = serde_json::to_string(call).unwrap();
        let decoded: HostCall = serde_json::from_str(&encoded).unwrap();
        assert_eq!(&decoded, call);
    }
    assert_eq!(
        serde_json::to_string(&HostCall::ParseUInt8).unwrap(),
        "\"ParseUInt8\""
    );
    assert_eq!(
        serde_json::to_string(&HostCall::ParseFloat32).unwrap(),
        "\"ParseFloat32\""
    );
    // Serialization of a callback variant is not bytecode/VM eligibility.
    assert_eq!(
        serde_json::from_str::<HostCall>("\"CollectionSorted\"").unwrap(),
        HostCall::CollectionSorted
    );
}
