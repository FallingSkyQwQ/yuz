//! Small real-process/reference cases. No shell, compilation, or external tool.
//! Owner must schedule these serially with its resource guard; not run by worker.
fn quote(text: &str) -> String {
    serde_json::to_string(text).unwrap()
}
fn run(source: &str) -> yuz::runtime::Execution {
    yuz::runtime::execute(&yuz::parser::parse(source).unwrap()).unwrap()
}
#[test]
fn builtin_process_output_record_accepts_qualified_name_and_import_alias() {
    for ty in ["process.Output", "Output"] {
        let source = format!(
            r#"use std.process.Output as Output;func main() string{{
            const original {ty}={ty}{{code:null,success:false,stdout:"猫",stderr:""}};
            const copy=original;original.stdout="changed";return copy.stdout;
        }}"#
        );
        let result = run(&source);
        assert_eq!(result.value.as_str(), Some("猫"));
    }
}
#[test]
fn process_capture_and_nonzero_status_are_normal_results_without_shell() {
    let executable = std::env::current_exe().unwrap();
    let program = quote(executable.to_str().unwrap());
    run(&format!(
        r#"use std.process as process;func main(){{
        try{{
            const success=process.run({program},["--list"]);
            assert(success.success);assert(success.code!=null);assert(success.stdout!="");
            const failure=process.run({program},["--invalid-yuz-process-test-option"]);
            assert(!failure.success);assert(failure.code!=null);assert(failure.stderr!="");
        }}catch e{{panic(e.message());}}
    }}"#
    ));
}
#[test]
fn missing_program_is_business_error() {
    let missing = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/__yuz_missing_process_program__");
    assert!(!missing.exists());
    run(&format!(
        r#"func main(){{var caught=false;try{{std.process.run({},[]);panic("unreachable");}}catch e{{caught=true;assert(e.message()!="");}}assert(caught);}}"#,
        quote(missing.to_str().unwrap())
    ));
}
