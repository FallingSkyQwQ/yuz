use yuz::vm::{execute, ir::LowerError, lower, verify};
fn module(src: &str) -> yuz::vm::ir::Module {
    let p = yuz::compile(src).unwrap();
    let m = lower::lower(&p, "main").unwrap();
    verify::verify(&m).unwrap();
    m
}
#[test]
fn typed_numeric_loops_calls_and_casts() {
    let src = "use std.io;func sum(n int) int{var s=0;for i in 0..n{s+=i;}return s;}func main(){io.println(sum(10));var x=int8(127);var y=x+1;io.println(y);}";
    let p = yuz::compile(src).unwrap();
    let m = module(src);
    assert_eq!(
        execute::execute(&m).unwrap().stdout,
        yuz::runtime::execute(&p).unwrap().stdout
    );
}
#[test]
fn zero_implementor_interface_lowers_and_invalid_is_distinct() {
    let p = yuz::compile(
        "interface Missing{func value() int;}func main(){var x Missing?=null;if x!=null{std.io.println(x.value());}std.io.println(7);}",
    )
    .unwrap();
    let m = lower::lower(&p, "main").unwrap();
    verify::verify(&m).unwrap();
    assert_eq!(execute::execute(&m).unwrap().stdout, "7\n");
    let p = yuz::parser::parse("func main(){missing();}").unwrap();
    assert!(matches!(
        lower::lower(&p, "main"),
        Err(LowerError::Invalid(_))
    ));
}
#[test]
fn recursion_uses_vm_frames() {
    let m = module(
        "func sum(n int) int{if n==0{return 0;}return n+sum(n-1);}func main() int{return sum(100);}",
    );
    assert_eq!(execute::execute(&m).unwrap().value.as_int(), Some(5050));
}
