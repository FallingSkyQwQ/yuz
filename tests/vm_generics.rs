fn execute(source: &str) -> yuz::vm::ir::Module {
    let program = yuz::compile(source).unwrap();
    let module = yuz::vm::lower::lower(&program, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    assert_eq!(
        yuz::vm::execute::execute(&module).unwrap().stdout,
        yuz::runtime::execute(&program).unwrap().stdout
    );
    module
}
#[test]
fn scalar_instances_are_compiled_once_for_equivalent_inferred_and_explicit_types() {
    let module = execute(
        "func id[T](x T) T{return x;}func main(){assert_eq(id(7),7);assert_eq(id[int](8),8);assert_eq(id[int64](9),9);assert_eq(id(int8(7)),int8(7));assert_eq(id(true),true);assert_eq(id('猫'),'猫');std.io.println(id(10));}",
    );
    assert_eq!(module.functions.len(), 5);
    assert!(module.functions.iter().all(|f| {
        f.params
            .iter()
            .all(|p| p.ty != yuz::vm::ir::ValueType::Unit)
    }));
}
#[test]
fn nested_and_recursive_generic_calls_use_static_instances() {
    execute(
        "func id[T](x T) T{return x;}func relay[T](x T) T{return id[T](x);}func countdown[T](x T,n int) T{if n==0{return x;}return countdown[T](x,n-1);}func main(){assert_eq(relay(int8(7)),int8(7));assert_eq(countdown[int](9,5),9);std.io.println(relay(10));}",
    );
}
#[test]
fn array_and_view_element_types_specialize_into_bytecode() {
    execute(
        "func first[T](values Array[T,2]) T{return values[0];}func viewFirst[T](values View[T]) T{return values[0];}func main(){const a=Array[int8,2]([1,2]);assert_eq(first(a),int8(1));assert_eq(viewFirst[int8](a[:]),int8(1));std.io.println(first(Array[char,2](['猫','A'])));}",
    );
}
#[test]
fn specialization_never_executes_source_effects_and_preserves_real_spans() {
    let source = "func identity[T](x T) T{return x;}func main(){std.io.println(identity(7));}";
    let module = execute(source);
    let id = module
        .functions
        .iter()
        .find(|f| f.name.starts_with("identity$"))
        .unwrap();
    assert_eq!(id.span.start, 0);
    assert!(
        yuz::jit::emit::eligible_functions(&module)
            .unwrap()
            .iter()
            .any(|i| module.functions[*i as usize].name.starts_with("identity$"))
    );
}
