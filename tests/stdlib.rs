use std::path::Path;
#[test]
fn unused_standard_imports_are_still_validated() {
    for import in [
        "std.noSuchModule",
        "std.io.noSuchExport",
        "std.math.sqrt.extra",
        "std",
    ] {
        let source = format!("use {import};func main(){{}}");
        let error = yuz::compile(&source).unwrap_err();
        assert!(error.message.contains("unknown standard"), "{error}");
        let error = yuz::modules::load(
            &source,
            "main.yuz",
            Path::new(env!("CARGO_MANIFEST_DIR")),
            "app",
        )
        .unwrap_err();
        assert!(error.contains("unknown standard"), "{error}");
    }
}
#[test]
fn modules_and_named_standard_exports_remain_usable() {
    let source = "use std.io.println as output;use std.math.sqrt as root;use std.fs;use std.resource;func main(){output(root(4));}";
    let program = yuz::compile(source).unwrap();
    assert_eq!(yuz::runtime::execute(&program).unwrap().stdout, "2\n");
}
