#![cfg(feature = "llvm-jit")]
use std::{
    path::{Path, PathBuf},
    time::Duration,
};
use yuz::{
    jit::native,
    vm::{
        execute::{self, NativeDispatcher, Options, Value},
        lower,
    },
};

fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn missing_library() -> PathBuf {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("missing-async-llvm-library-{}", std::process::id()));
    assert!(!path.exists());
    path
}

fn function_id(module: &yuz::vm::ir::Module, name: &str) -> u32 {
    module
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap() as u32
}

fn int(value: u64) -> Value {
    Value::Int {
        value,
        bits: 64,
        signed: true,
    }
}

#[test]
fn async_missing_library_records_failures_once_and_preserves_vm_results() {
    let m = module(
        "func first(n int) int{return n+1;}func second(n int) int{return n*2;}func main(){var total=0;for i in 0..8{total+=first(i);total+=second(i);}std.io.println(total);}",
    );
    let expected = execute::execute(&m).unwrap();
    let path = missing_library();
    let report = native::execute_tiered_async(
        &m,
        &Options::default(),
        native::TieringPolicy {
            hot_threshold: 2,
            max_compiled_functions: 8,
        },
        &path,
    )
    .unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compilation_failures, 2);
    assert_eq!(report.native_calls, 0);
    assert_eq!(report.compiled_functions, 0);
    assert_eq!(report.vm_calls, 16);
    let error = report.last_compile_error.unwrap();
    let failed = m
        .functions
        .iter()
        .find(|f| error.message.starts_with(&format!("{}:", f.name)))
        .expect("last compile error names a failed function");
    assert_eq!(error.span, failed.span);
}

#[test]
fn async_dispatcher_drains_pending_jobs_and_disables_failed_function_once() {
    let m = module("func value(n int) int{return n+1;}func main(){for i in 0..4{value(i);}}");
    let expected = execute::execute(&m).unwrap();
    let path = missing_library();
    let mut dispatcher = native::TieredDispatcher::new_async(
        &m,
        &path,
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 4,
        },
    )
    .unwrap();
    let actual = execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap();
    assert_eq!(actual, expected);
    dispatcher.wait_for_pending();
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compiled_functions(), 0);
    assert_eq!(
        dispatcher.compilation_failures, 2,
        "value and the hot OSR-eligible main loop are each disabled once"
    );
    assert!(dispatcher.last_compile_error.is_some());
    assert_eq!(dispatcher.native_calls, 0);
    assert_eq!(dispatcher.poll_compilations(), 0);
    let again = execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap();
    assert_eq!(again, expected);
    dispatcher.wait_for_pending();
    assert_eq!(
        dispatcher.compilation_failures, 2,
        "disabled functions must not spawn or fail again"
    );
    assert_eq!(dispatcher.pending_compilations(), 0);
}

#[test]
fn async_zero_compilation_cap_does_not_spawn_workers() {
    let m = module("func value(n int) int{return n+1;}func main(){for i in 0..4{value(i);}}");
    let expected = execute::execute(&m).unwrap();
    let mut dispatcher = native::TieredDispatcher::new(
        &m,
        &missing_library(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 0,
        },
    )
    .unwrap()
    .with_async_compilation(true);
    let actual = execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap();
    assert_eq!(actual, expected);
    dispatcher.wait_for_pending();
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compiled_functions(), 0);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
    assert_eq!(dispatcher.native_calls, 0);
}

#[test]
fn synchronous_constructor_still_compiles_inline_without_pending_jobs() {
    let m = module("func value(n int) int{return n+1;}func main(){value(0);}");
    let value = function_id(&m, "value");
    let mut dispatcher = native::TieredDispatcher::new(
        &m,
        &missing_library(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 4,
        },
    )
    .unwrap();
    let mut steps = 0;
    let result = dispatcher.call(&m, value, &[int(1)], &mut steps).unwrap();
    assert!(result.is_none());
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compilation_failures, 1);
    assert!(dispatcher.last_compile_error.is_some());
    assert_eq!(dispatcher.native_calls, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn async_tiered_execution_matches_vm_for_hot_scalar_function() {
    let m = module(
        "use std.io;func next(n int) int{return n+1;}func main(){var total=0;for i in 0..1024{total+=next(i);}io.println(total);}",
    );
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_tiered_async(
        &m,
        &Options::default(),
        native::TieringPolicy {
            hot_threshold: 3,
            max_compiled_functions: 8,
        },
        &native::library_path().unwrap(),
    )
    .unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compilation_failures, 0);
    assert_eq!(report.compiled_functions, 1);
    assert!(
        report.native_calls <= 1021,
        "the spawning call and earlier calls stay on the VM"
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn background_compilation_eventually_installs_and_runs_natively() {
    let m = module("func next(n int) int{return n+1;}func main(){std.io.println(next(1));}");
    let next = function_id(&m, "next");
    let mut dispatcher = native::TieredDispatcher::new_async(
        &m,
        &native::library_path().unwrap(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 8,
        },
    )
    .unwrap();
    let mut steps = 0;
    let mut result = None;
    for _ in 0..2000 {
        dispatcher.poll_compilations();
        if let Some(value) = dispatcher.call(&m, next, &[int(41)], &mut steps).unwrap() {
            result = Some(value);
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(result.and_then(|value| value.as_int()), Some(42));
    dispatcher.wait_for_pending();
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert!(dispatcher.native_calls > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn wait_for_pending_installs_multiple_jobs_and_respects_compilation_cap() {
    let m = module(
        "func a(n int) int{return n+1;}func b(n int) int{return n+2;}func c(n int) int{return n+3;}func main(){a(0);b(0);c(0);}",
    );
    let a = function_id(&m, "a");
    let b = function_id(&m, "b");
    let c = function_id(&m, "c");
    let mut dispatcher = native::TieredDispatcher::new_async(
        &m,
        &native::library_path().unwrap(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 2,
        },
    )
    .unwrap();
    let mut steps = 0;
    assert!(
        dispatcher
            .call(&m, a, &[int(1)], &mut steps)
            .unwrap()
            .is_none()
    );
    assert!(
        dispatcher
            .call(&m, b, &[int(1)], &mut steps)
            .unwrap()
            .is_none()
    );
    assert_eq!(dispatcher.pending_compilations(), 2);
    assert!(
        dispatcher
            .call(&m, c, &[int(1)], &mut steps)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        dispatcher.pending_compilations(),
        2,
        "compiled plus pending jobs are bounded by max_compiled_functions"
    );
    dispatcher.wait_for_pending();
    assert_eq!(dispatcher.pending_compilations(), 0);
    assert_eq!(dispatcher.compiled_functions(), 2);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert_eq!(dispatcher.poll_compilations(), 0);
    assert_eq!(
        dispatcher
            .call(&m, a, &[int(40)], &mut steps)
            .unwrap()
            .unwrap()
            .as_int(),
        Some(41)
    );
    assert_eq!(
        dispatcher
            .call(&m, b, &[int(40)], &mut steps)
            .unwrap()
            .unwrap()
            .as_int(),
        Some(42)
    );
    assert!(
        dispatcher
            .call(&m, c, &[int(40)], &mut steps)
            .unwrap()
            .is_none()
    );
    assert_eq!(dispatcher.compiled_functions(), 2);
    assert!(dispatcher.native_calls >= 2);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn failed_background_worker_stays_on_vm_without_replaying() {
    let m = module("func value(n int) int{return n+1;}func main(){std.io.println(value(41));}");
    let expected = execute::execute(&m).unwrap();
    let path: &Path = Path::new("__missing_async_llvm_library__");
    let report = native::execute_tiered_async(
        &m,
        &Options::default(),
        native::TieringPolicy {
            hot_threshold: 1,
            max_compiled_functions: 8,
        },
        path,
    )
    .unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.native_calls, 0);
    assert_eq!(report.compiled_functions, 0);
    assert_eq!(report.compilation_failures, 1);
    assert_eq!(report.vm_calls, 1);
    assert!(report.last_compile_error.is_some());
}
