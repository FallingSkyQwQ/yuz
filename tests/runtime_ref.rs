use yuz::{compile, parser, runtime};
#[test]
fn checked_ref_projections_and_aggregate_rebinding_reach_caller_storage() {
    let source = r#"
        struct Point {x int;}
        func inc(ref value int) {value += 1;}
        func reset(ref point Point) {point = Point{x:10};}
        func replace(ref values List[int]) {values = [4,5];}
        func array(ref values Array[int,2]) {values = Array[int,2]([7,8]);}
        func relay(ref value int) {inc(ref value);}
        func main() {
            var point = Point{x:1};
            relay(ref point.x);
            assert_eq(point.x, 2);
            reset(ref point);
            assert_eq(point.x, 10);
            const points = [Point{x:2}];
            inc(ref points[0].x);
            assert_eq(points[0].x, 3);
            var values = [1,2];
            const alias = values;
            replace(ref values);
            assert_eq(values[0],4);
            assert_eq(alias[0],1);
            var fixed = Array[int,2]([1,2]);
            const copied = fixed;
            array(ref fixed);
            assert_eq(fixed[0],7);
            assert_eq(copied[0],1);
            const view = values[:];
            relay(ref view[1]);
            assert_eq(values[1],6);
        }
    "#;
    runtime::execute(&compile(source).unwrap()).unwrap();
}
#[test]
fn rejected_ref_aliases_do_not_coerce_the_shared_object() {
    for source in [
        "func change(ref x string?){x=null;}func main(){var x=\"a\";change(ref x);}",
        "func change(ref x View[int]){}func main(){var x=[1];change(ref x);}",
        "func change(ref x int){x=2;}func main(){const x=1;change(ref x);}",
        "func change(ref x int){x=2;}func main(){var x=[1];change(ref x[2]);}",
    ] {
        assert!(
            runtime::execute(&parser::parse(source).unwrap()).is_err(),
            "{source}"
        );
    }
}
#[test]
fn ref_parameter_captures_still_cannot_escape_as_closures() {
    let source = "func f(ref x int){const closure=()=>x;}func main(){var x=1;f(ref x);}";
    let error = runtime::execute(&parser::parse(source).unwrap()).unwrap_err();
    assert!(error.message.contains("must not escape"), "{error}");
}
