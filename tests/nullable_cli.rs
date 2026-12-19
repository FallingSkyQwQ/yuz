use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/nullable-cli")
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
        "stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
#[test]
fn nullable_smoke_runs_source_and_isolated_package_as_verified_vm() {
    let root = directory();
    std::fs::write(
        root.join("main.yuz"),
        include_str!("../examples/nullable-smoke.yuz"),
    )
    .unwrap();
    let source = tool(&root, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    success(&source);
    assert_eq!(source.stdout, "😀\nYuz\n6\n".as_bytes());
    let stats: serde_json::Value = serde_json::from_slice(&source.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    let reference = tool(&root, &["run", "main.yuz", "--engine", "reference"]);
    success(&reference);
    assert_eq!(reference.stdout, source.stdout);
    success(&tool(&root, &["build", "main.yuz", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(root.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let package = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    success(&package);
    assert_eq!(package.stdout, source.stdout);
    let stats: serde_json::Value = serde_json::from_slice(&package.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
}
