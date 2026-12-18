#![cfg(feature = "llvm-jit")]
use yuz::{jit::native, vm::execute};
fn module(source: &str) -> yuz::vm::ir::Module {
    yuz::vm::lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
#[test]
fn compile_failures_disable_only_the_failed_function_without_replaying_calls() {
    let m = module(
        "func first(n int) int{return n+1;}func second(n int) int{return n*2;}func main(){var total=0;for i in 0..8{total+=first(i);total+=second(i);}std.io.println(total);}",
    );
    let missing = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("missing-llvm-library-{}", std::process::id()));
    assert!(!missing.exists());
    let report = native::execute_tiered(
        &m,
        &Default::default(),
        native::TieringPolicy {
            hot_threshold: 2,
            max_compiled_functions: 8,
        },
        &missing,
    )
    .unwrap();
    assert_eq!(report.execution, execute::execute(&m).unwrap());
    assert_eq!(report.compilation_failures, 2);
    assert_eq!(report.native_calls, 0);
    assert_eq!(report.vm_calls, 16);
    assert_eq!(report.compiled_functions, 0);
    let error = report.last_compile_error.unwrap();
    assert!(error.message.contains("second"));
    assert_eq!(
        error.span,
        m.functions
            .iter()
            .find(|f| f.name == "second")
            .unwrap()
            .span
    );
}
#[test]
fn cold_functions_do_not_load_a_library_or_report_spurious_failures() {
    let m = module("func value(n int) int{return n+1;}func main(){std.io.println(value(7));}");
    let report = native::execute_tiered(
        &m,
        &Default::default(),
        native::TieringPolicy {
            hot_threshold: 64,
            max_compiled_functions: 8,
        },
        std::path::Path::new("__missing_llvm__"),
    )
    .unwrap();
    assert_eq!(report.compilation_failures, 0);
    assert_eq!(report.compiled_functions, 0);
    assert_eq!(report.native_calls, 0);
    assert_eq!(report.vm_calls, 1);
}
