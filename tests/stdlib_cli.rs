use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);

fn directory() -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/stdlib-cli")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&root).unwrap();
    root
}

fn write(path: impl AsRef<Path>, text: &str) {
    let path = path.as_ref();
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn tool(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(dir)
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

fn vm_receipt(output: &Output) {
    success(output);
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    assert!(stats["steps"].as_u64().unwrap() > 0);
}

#[test]
fn stdlib_smoke_runs_source_and_isolated_package_without_reference_fallback() {
    let root = directory();
    write(
        root.join("main.yuz"),
        include_str!("../examples/stdlib-smoke.yuz"),
    );
    let source = tool(&root, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    vm_receipt(&source);
    assert_eq!(source.stdout, "猫 / 😀 / Yuz\n猫|😀|Yuz\nok\n".as_bytes());
    let reference = tool(&root, &["run", "main.yuz", "--engine", "reference"]);
    success(&reference);
    assert_eq!(reference.stdout, source.stdout);
    success(&tool(&root, &["build", "main.yuz", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(root.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let packaged = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    vm_receipt(&packaged);
    assert_eq!(packaged.stdout, source.stdout);
}

#[test]
fn local_dependency_can_reexport_standard_modules_and_functions_into_a_package() {
    let root = directory();
    let app = root.join("app");
    let helper = root.join("helper");
    write(
        app.join("yuz.toml"),
        "[package]\nname='app'\n[dependencies]\nhelper={path='../helper'}\n",
    );
    write(helper.join("yuz.toml"), "[package]\nname='helper'\n");
    write(
        helper.join("src/index.yuz"),
        "export use std.string as text;export use std.string.join as combine;export use std.math.max as greatest;",
    );
    write(
        app.join("src/main.yuz"),
        r#"
        use helper.text;
        use helper.combine;
        use helper.greatest;
        func main() {
            const parts=text.split(text.trim(" 猫:😀 "),":");
            assert_eq(greatest(uint64(9223372036854775808),18446744073709551615),uint64(18446744073709551615));
            std.io.println(combine(parts,"+"));
        }
    "#,
    );
    let source = tool(&app, &["run", "--engine", "vm", "--stats"]);
    vm_receipt(&source);
    assert_eq!(source.stdout, "猫+😀\n".as_bytes());
    success(&tool(&app, &["build", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(app.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let packaged = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    vm_receipt(&packaged);
    assert_eq!(packaged.stdout, source.stdout);
}

#[test]
fn experimental_embedded_stdlib_program_runs_with_only_its_executable() {
    let root = directory();
    write(
        root.join("main.yuz"),
        include_str!("../examples/stdlib-smoke.yuz"),
    );
    let name = if cfg!(windows) {
        "stdlib.exe"
    } else {
        "stdlib"
    };
    success(&tool(
        &root,
        &[
            "build",
            "main.yuz",
            "--standalone",
            "--experimental-interpreter-only",
            "-o",
            name,
        ],
    ));
    let isolated = directory();
    let exe = isolated.join(name);
    std::fs::copy(root.join(name), &exe).unwrap();
    let output = Command::new(&exe)
        .current_dir(&isolated)
        .env("PATH", "")
        .env_remove("YUZ_LLVM_LIBRARY")
        .env_remove("YUZ_LLVM_PREFIX")
        .args(["--engine", "vm", "--stats"])
        .output()
        .unwrap();
    vm_receipt(&output);
    assert_eq!(output.stdout, "猫 / 😀 / Yuz\n猫|😀|Yuz\nok\n".as_bytes());
    assert_eq!(std::fs::read_dir(&isolated).unwrap().count(), 1);
}
