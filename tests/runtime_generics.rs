fn run(source: &str) {
    let program = yuz::compile(source).unwrap();
    yuz::runtime::execute(&program).unwrap();
}
#[test]
fn concrete_interface_instances_infer_generic_function_arguments() {
    run(r#"
        interface Tag[T] {func value() T;}
        struct Number impl Tag[int] {func value() int{return 7;}}
        struct Text impl Tag[string] {func value() string{return "ok";}}
        func read[T](value Tag[T]) T {return value.value();}
        func main(){assert_eq(read(Number{}),7);assert_eq(read[int](Number{}),7);assert_eq(read(Text{}),"ok");}
    "#);
}
#[test]
fn generic_struct_methods_separate_owner_and_explicit_method_arguments() {
    run(r#"
        struct Box[T] {value T;func echo[U](other U) U{return other;}func get() T{return this.value;}}
        func main(){const b=Box{value:7};assert_eq(b.echo[string]("ok"),"ok");assert_eq(b.echo[int](9),9);assert_eq(b.get(),7);}
    "#);
}
#[test]
fn generic_receiver_dispatch_preserves_concrete_type_through_interfaces() {
    run(r#"
        interface Tag[T] {func value() T;}
        struct Box[T] impl Tag[T] {item T;func value() T{return this.item;}}
        func read[T](value Tag[T]) T {return value.value();}
        func fixed(value Tag[int]) int {return value.value();}
        func main(){assert_eq(read(Box{item:7}),7);assert_eq(fixed(Box{item:9}),9);}
    "#);
}
#[test]
fn multiple_interface_instances_use_explicit_type_arguments_to_select_one() {
    run(
        "interface Tag[T]{}struct S impl Tag[int],Tag[string]{}func marker[T](value Tag[T]) bool{return true;}func main(){assert(marker[int](S{}));assert(marker[string](S{}));}",
    );
}
