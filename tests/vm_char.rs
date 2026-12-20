fn module(source: &str) -> yuz::vm::ir::Module {
    yuz::vm::lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
fn unicode_scalars_and_string_indices_run_in_verified_bytecode() {
    let source = "func next(value char) char{return char(int(value)+1);}func main(){const text=\"A猫😀\";assert_eq(text.len(),3);assert_eq(text[1],'猫');assert_eq(int(text[2]),128512);assert('A'<'猫');assert(next('A')=='B');std.io.println(text[2]);const array=Array[char,2](['A','猫']);assert_eq(array[1],'猫');}";
    let program = yuz::compile(source).unwrap();
    let bytecode = yuz::vm::lower::lower(&program, "main").unwrap();
    yuz::vm::verify::verify(&bytecode).unwrap();
    assert_eq!(
        yuz::vm::execute::execute(&bytecode).unwrap().stdout,
        yuz::runtime::execute(&program).unwrap().stdout
    );
}
#[test]
fn invalid_unicode_conversions_and_string_bounds_fail() {
    for source in [
        "func main(){char(-1);}",
        "func main(){char(55296);}",
        "func main(){char(1114112);}",
        "func main(){const text=\"猫\";text[1];}",
    ] {
        let error = yuz::vm::execute::execute(&module(source)).unwrap_err();
        assert!(
            error.message.contains("Unicode scalar") || error.message.contains("bounds"),
            "{error}"
        );
    }
}
#[test]
fn char_native_hooks_are_type_checked_and_scalar_functions_are_eligible() {
    let module = module(
        "func identity(c char) char{return c;}func next(c char) char{return char(int(c)+1);}func main(){assert_eq(identity('猫'),'猫');assert_eq(next('A'),'B');}",
    );
    let eligible = yuz::jit::emit::eligible_functions(&module).unwrap();
    let names: Vec<&str> = eligible
        .iter()
        .map(|id| module.functions[*id as usize].name.as_str())
        .collect();
    assert_eq!(eligible.len(), 3);
    assert!(names.contains(&"identity"));
    assert!(names.contains(&"next"));
    assert!(
        names.contains(&"main"),
        "main uses only scalar assert_eq, which is now native eligible"
    );
    assert_eq!(yuz::jit::emit::emit(&module).unwrap().functions, eligible);
    let encoded = serde_json::to_vec(&module).unwrap();
    let decoded = serde_json::from_slice(&encoded).unwrap();
    yuz::vm::verify::verify(&decoded).unwrap();
    yuz::vm::execute::execute(&decoded).unwrap();
}

#[test]
fn string_index_assignment_and_ref_aliases_are_statically_rejected() {
    for source in [
        "func main(){var text=\"猫\";text[0]='A';}",
        "func change(ref c char){}func main(){var text=\"猫\";change(ref text[0]);}",
        "func main(){char(1.5);}",
        "func main(){float('A');}",
    ] {
        assert!(yuz::compile(source).is_err(), "{source}");
    }
}
