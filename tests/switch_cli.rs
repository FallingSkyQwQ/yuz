use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/switch-cli")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&path).unwrap();
    path
}
fn tool(path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(path)
        .args(args)
        .output()
        .unwrap()
}
fn success(output: &Output) {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn scalar_switch_and_stdlib_run_in_source_and_package_without_ast_fallback() {
    let dir = directory();
    std::fs::write(
        dir.join("main.yuz"),
        include_str!("../examples/switch-smoke.yuz"),
    )
    .unwrap();
    let source = tool(&dir, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    success(&source);
    assert_eq!(source.stdout, b"matched\n5\n");
    let stats: serde_json::Value = serde_json::from_slice(&source.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    let reference = tool(&dir, &["run", "main.yuz", "--engine", "reference"]);
    success(&reference);
    assert_eq!(reference.stdout, source.stdout);
    success(&tool(&dir, &["build", "main.yuz", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(dir.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let packaged = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    success(&packaged);
    assert_eq!(packaged.stdout, source.stdout);
    let stats: serde_json::Value = serde_json::from_slice(&packaged.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
}

#[test]
fn unmatched_scalar_switch_preserves_the_runtime_error_in_both_engines() {
    let dir = directory();
    std::fs::write(
        dir.join("main.yuz"),
        "func main(){switch 2{case 1:std.io.println(1);}std.io.println(9);}",
    )
    .unwrap();
    for engine in ["reference", "vm"] {
        let output = tool(&dir, &["run", "main.yuz", "--engine", engine]);
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .contains("non-exhaustive match: no arm matched")
        );
        assert!(!String::from_utf8_lossy(&output.stderr).contains("not supported"));
    }
}
