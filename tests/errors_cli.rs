use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/errors-cli")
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
fn verified_vm(output: &Output) {
    success(output);
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
}
#[test]
fn errors_and_cleanup_smoke_runs_source_reference_and_isolated_bytecode() {
    let root = directory();
    write(
        root.join("main.yuz"),
        include_str!("../examples/errors-smoke.yuz"),
    );
    let source = tool(&root, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    verified_vm(&source);
    assert_eq!(source.stdout, b"callee cleanup\nfailed\n2\n8256\ndone\n");
    let reference = tool(&root, &["run", "main.yuz", "--engine", "reference"]);
    success(&reference);
    assert_eq!(reference.stdout, source.stdout);
    success(&tool(&root, &["build", "main.yuz", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(root.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let packaged = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    verified_vm(&packaged);
    assert_eq!(packaged.stdout, source.stdout);
}
fn resource_fixture() -> PathBuf {
    let root = directory();
    write(
        root.join("yuz.toml"),
        "[package]\nname='app'\n[resources]\nmessage='message.txt'\nbad='bad.txt'\n",
    );
    write(root.join("message.txt"), "猫😀");
    std::fs::write(root.join("bad.txt"), [0xff]).unwrap();
    write(
        root.join("src/main.yuz"),
        r#"
        use std.resource;
        func load() string throws {defer{std.io.println("load cleanup");}return try resource.readText("message");}
        func main() {
            defer{std.io.println("exit");}
            try{std.io.println(load());}catch e{std.io.println("unexpected");}
            try{const bad=resource.readText("bad");std.io.println("unexpected");}catch e{assert(e.message()!="");std.io.println("invalid");}
            try{const absent=resource.readText("missing");std.io.println("unexpected");}catch e{assert_eq(e.message(),"resource `missing` not found");std.io.println("missing");}
        }
    "#,
    );
    root
}
#[test]
fn embedded_resources_and_utf8_errors_work_in_vm_without_original_files() {
    let root = resource_fixture();
    let source = tool(&root, &["run", "--engine", "vm", "--stats"]);
    verified_vm(&source);
    assert_eq!(
        source.stdout,
        "load cleanup\n猫😀\ninvalid\nmissing\nexit\n".as_bytes()
    );
    let reference = tool(&root, &["run", "--engine", "reference"]);
    success(&reference);
    assert_eq!(reference.stdout, source.stdout);
    success(&tool(&root, &["build", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(root.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let package = tool(&isolated, &["run", "app.yuzb", "--engine", "vm", "--stats"]);
    verified_vm(&package);
    assert_eq!(package.stdout, source.stdout);
    assert_eq!(std::fs::read_dir(&isolated).unwrap().count(), 1);
}
#[test]
fn experimental_resource_program_runs_as_only_an_executable_in_vm() {
    let root = resource_fixture();
    let name = if cfg!(windows) { "app.exe" } else { "app" };
    success(&tool(
        &root,
        &[
            "build",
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
    verified_vm(&output);
    assert_eq!(
        output.stdout,
        "load cleanup\n猫😀\ninvalid\nmissing\nexit\n".as_bytes()
    );
    assert_eq!(std::fs::read_dir(&isolated).unwrap().count(), 1);
}
#[test]
fn file_reads_report_catchable_utf8_and_missing_file_errors_without_ast() {
    let root = directory();
    write(root.join("text.txt"), "猫");
    std::fs::write(root.join("bad.txt"), [0xff]).unwrap();
    write(
        root.join("main.yuz"),
        r#"
        use std.fs;
        func main(){
            defer{std.io.println("exit");}
            try{std.io.println(fs.readText("text.txt"));}catch e{std.io.println("unexpected");}
            try{const bad=fs.readText("bad.txt");}catch e{assert(e.message()!="");std.io.println("invalid");}
            try{const absent=fs.readText("missing.txt");}catch e{assert(e.message()!="");std.io.println("missing");}
        }
    "#,
    );
    let source = tool(&root, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    verified_vm(&source);
    assert_eq!(source.stdout, "猫\ninvalid\nmissing\nexit\n".as_bytes());
    let reference = tool(&root, &["run", "main.yuz", "--engine", "reference"]);
    success(&reference);
    assert_eq!(source.stdout, reference.stdout);
}
