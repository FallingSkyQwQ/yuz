#![cfg(feature = "llvm-static")]
use std::{
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/linked-llvm-tests")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&path).unwrap();
    path
}
#[test]
fn linked_backend_uses_real_native_code_without_a_dynamic_library() {
    let output = Command::new(env!("CARGO_BIN_EXE_yuz"))
        .args(["run", "examples/compiler-smoke.yuz", "--stats"])
        .env("YUZ_LLVM_LIBRARY", "__intentionally_invalid_library__")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, "8274\n😀\n".as_bytes());
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "tiered");
    // Auto-tiered compilation is asynchronous: the spawning call stays on the
    // VM, and the worker may or may not finish before the short loop ends.
    assert!(stats["native_calls"].as_u64().unwrap() <= 65);
    assert_eq!(stats["compiled_functions"], 1);
    assert_eq!(stats["compilation_failures"], 0);
}
#[test]
fn single_file_experimental_program_keeps_linked_jit_and_licenses() {
    let dir = directory();
    let exe = dir.join(if cfg!(windows) { "app.exe" } else { "app" });
    let built = Command::new(env!("CARGO_BIN_EXE_yuz"))
        .args([
            "build",
            "examples/compiler-smoke.yuz",
            "--standalone",
            "--experimental-interpreter-only",
            "-o",
        ])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let isolated = directory();
    let relocated = isolated.join(exe.file_name().unwrap());
    std::fs::copy(&exe, &relocated).unwrap();
    let output = Command::new(&relocated)
        .arg("--stats")
        .current_dir(&isolated)
        .env("PATH", "")
        .env_remove("YUZ_LLVM_LIBRARY")
        .env_remove("YUZ_LLVM_PREFIX")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, "8274\n😀\n".as_bytes());
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    // Auto-tiered background jobs are drained before stats are reported.
    assert!(stats["native_calls"].as_u64().unwrap() <= 65);
    assert_eq!(stats["compiled_functions"], 1);
    assert_eq!(stats["engine"], "tiered");
    let licenses = Command::new(&relocated)
        .arg("--licenses")
        .current_dir(&isolated)
        .env("PATH", "")
        .output()
        .unwrap();
    assert!(licenses.status.success());
    assert!(String::from_utf8_lossy(&licenses.stdout).contains("Apache License"));
}
