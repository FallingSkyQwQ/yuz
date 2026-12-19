#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{execute, lower},
};
#[test]
#[ignore = "requires actual LLVM provider"]
fn c_for_step_continue_break_and_budget_execute_as_native_scalar_code() {
    let source = "func sum(n int) int{var total=0;for var i=0;i<n;i+=1{switch i{case 1:continue;case 4:break;default:total+=i;}}return total;}func main(){std.io.println(sum(8));}";
    let m = lower::lower(&yuz::compile(source).unwrap(), "main").unwrap();
    let expected = execute::execute(&m).unwrap();
    assert_eq!(expected.stdout, "5\n");
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
    let m = lower::lower(
        &yuz::compile("func spin(){for ;;{}}func main(){spin();}").unwrap(),
        "main",
    )
    .unwrap();
    let error = native::execute_report(
        &m,
        &execute::Options {
            instruction_limit: 128,
            call_depth_limit: 16,
        },
    )
    .err()
    .unwrap();
    assert!(error.message.contains("instruction limit"));
}
