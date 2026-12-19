#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{execute, lower},
};
#[test]
#[ignore = "requires actual LLVM provider"]
fn c_for_step_continue_break_and_finite_loops_execute_as_native_scalar_code() {
    let source = "func sum(n int) int{var total=0;for var i=0;i<n;i+=1{switch i{case 1:continue;case 4:break;default:total+=i;}}return total;}func down(n int) int{var total=0;for ;n>0;n-=1{total+=n;}return total;}func main(){assert_eq(down(3),6);std.io.println(sum(8));}";
    let m = lower::lower(&yuz::compile(source).unwrap(), "main").unwrap();
    let expected = execute::execute(&m).unwrap();
    assert_eq!(expected.stdout, "5\n");
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 2);
    assert_eq!(report.native_calls, 2);
    let m = lower::lower(
        &yuz::compile("func count(n int) int{var i=0;for ;;i+=1{if i==n{break;}}return i;}func main() int{return count(1000);}").unwrap(),
        "main",
    ).unwrap();
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(
        &m,
        &execute::Options {
            call_depth_limit: Some(16),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(report.execution, expected);
    assert!(report.execution.steps > 128);
    assert_eq!(report.native_calls, 1);
}
