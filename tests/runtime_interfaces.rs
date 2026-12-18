use yuz::{compile, parser, runtime};

#[test]
fn checked_interface_parameters_preserve_concrete_method_dispatch() {
    let source = r#"
        interface Printable {func text() string;}
        struct Item impl Printable {value int;func text() string {return "item";}}
        func show(value Printable) string {return value.text();}
        func relay(value Printable) string {return show(value);}
        func main() {assert_eq(relay(Item{value:7}), "item");}
    "#;
    let program = compile(source).unwrap();
    runtime::execute(&program).unwrap();
}

#[test]
fn interface_coercion_checks_the_declared_implementation_instance() {
    let source = r#"
        interface Tag[T] {func value() T;}
        struct Number impl Tag[int] {func value() int {return 7;}}
        func accept(value Tag[int]) int {return value.value();}
        func main() {assert_eq(accept(Number{}), 7);}
    "#;
    // This runtime-level fixture is intentionally separate from the checked
    // path above: generic-interface checker support has its own regression gate.
    runtime::execute(&parser::parse(source).unwrap()).unwrap();
    let wrong = source.replace("value Tag[int]", "value Tag[string]");
    let error = runtime::execute(&parser::parse(&wrong).unwrap()).unwrap_err();
    assert!(error.message.contains("does not implement Tag"), "{error}");
}

#[test]
fn runtime_does_not_accept_unimplemented_interface_values() {
    let source = "interface I{func text() string;}struct S{func text() string{return \"s\";}}func accept(x I){}func main(){accept(S{});}";
    let error = runtime::execute(&parser::parse(source).unwrap()).unwrap_err();
    assert!(error.message.contains("does not implement I"), "{error}");
}
