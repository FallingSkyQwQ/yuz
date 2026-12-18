use yuz::compile;
fn reject(source: &str, needle: &str) {
    let e = compile(source).unwrap_err();
    assert!(
        e.message.contains(needle),
        "wanted {needle}, got {}",
        e.message
    );
}
#[test]
fn declarations_and_const_contents() {
    compile("func main(){const xs=[1];xs[0]=2;xs.push(3);}").unwrap();
    reject("func main(){const x=1;x=2;}", "const");
    reject("fn main(){}", "legacy");
}
#[test]
fn errors_are_checked() {
    reject(
        "func fail() throws{throw Error(\"bad\");}func main(){fail();}",
        "requires try",
    );
    reject(
        "func fail() throws{throw Error(\"bad\");}func main(){try fail();}",
        "requires throws",
    );
    compile("func fail() throws{throw Error(\"bad\");}func main(){try{fail();}catch e{std.io.println(e.message());}}").unwrap();
}
#[test]
fn nullable_values_require_stable_checks() {
    let prefix = "struct User{name string;}func find() User?{return null;}";
    reject(
        &format!("{prefix}func main(){{var u=find();std.io.println(u.name);}}"),
        "struct",
    );
    compile(&format!("{prefix}func main(){{var u=find();if u!=null{{std.io.println(u.name);}}std.io.println(u?.name??\"none\");}}")).unwrap();
}
#[test]
fn references_are_explicit() {
    compile("func inc(ref x int){x+=1;}func main(){var x=0;inc(ref x);}").unwrap();
    reject(
        "func inc(ref x int){}func main(){var x=0;inc(x);}",
        "requires",
    );
    reject(
        "func inc(ref x int){}func main(){const x=0;inc(ref x);}",
        "const",
    );
}
#[test]
fn closures_and_generics_infer_from_context() {
    compile("func identity[T](x T) T{return x;}func main(){const xs=[1,2];var ys=xs.map(x=>x*2);var zs=xs.filter(func(x){return x>0;});assert_eq(identity(ys[0]),2);}").unwrap();
}
#[test]
fn interface_methods_are_checked() {
    compile("interface Printable{func text() string;}struct Point impl Printable{x int;func text() string{return \"p\";}}func print[T Printable](x T){std.io.println(x.text());}func main(){print(Point{x:1});}").unwrap();
    reject(
        "interface P{func text() string;}struct X impl P{x int;}",
        "missing interface",
    );
}
#[test]
fn enum_switch_is_exhaustive() {
    compile("enum State{idle;running(int);}func main(){var s=State.running(1);switch s{case State.idle:case State.running(n):std.io.println(n);}}").unwrap();
    reject(
        "enum State{idle;running(int);}func main(){var s=State.idle;switch s{case State.idle:}}",
        "non-exhaustive",
    );
}
#[test]
fn primitive_types_and_returns() {
    reject("func main(){var n int8=128;}", "does not fit");
    compile("func main(){var n int8=-128;var x=int32(n);}").unwrap();
    reject("func f() int{var x=1;}", "return");
}
#[test]
fn no_untyped_null_or_implicit_throw() {
    reject("func main(){var x=null;}", "nullable type");
    reject("func main(){throw Error(\"x\");}", "requires throws");
    reject("func main(){var x=Some(1);}", "unknown function");
}
#[test]
fn task_effect_is_checked() {
    compile("func main(){var task=spawn{return 1;};var value=task.wait();}").unwrap();
    reject(
        "func fail() int throws{throw Error(\"x\");}func main(){var task=spawn{return try fail();};}",
        "requires throws",
    );
}
#[test]
fn weak_types_and_nullable_get_compile() {
    let p = yuz::compile(include_str!("../examples/weak.yuz")).unwrap();
    assert_eq!(yuz::runtime::execute(&p).unwrap().stdout, "3\ntrue\n");
    assert!(
        yuz::compile("func main(){const w=weak(1);}")
            .unwrap_err()
            .message
            .contains("weak requires")
    );
    let p=yuz::compile("func main(){const f=()=>7;const w=weak(f);var current=w.get();if current!=null{assert_eq(current(),7);}}").unwrap();
    yuz::runtime::execute(&p).unwrap();
    assert!(yuz::compile("func f(w Weak[int]){}").is_err());
}
