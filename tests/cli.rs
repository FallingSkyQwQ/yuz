use std::{
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn dir() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/cli-new")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn tool(d: &PathBuf, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(d)
        .args(args)
        .output()
        .unwrap()
}
fn auto_engine_name() -> &'static str {
    if cfg!(feature = "llvm-static")
        || (cfg!(feature = "llvm-jit") && std::env::var_os("YUZ_LLVM_LIBRARY").is_some())
    {
        "tiered"
    } else {
        "vm"
    }
}
fn ok(o: &Output) {
    assert!(
        o.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
}
#[test]
fn source_bytecode_and_standalone_agree() {
    let d = dir();
    std::fs::write(d.join("main.yuz"),"use std.io;func sum(n int) int{var s=0;for i in 0..n{s+=i;}return s;}func main(){io.println(sum(5));}").unwrap();
    let source = tool(&d, &["run", "main.yuz"]);
    ok(&source);
    assert_eq!(source.stdout, b"10\n");
    ok(&tool(&d, &["build", "main.yuz", "-o", "app.yuzb"]));
    let p = tool(&d, &["run", "app.yuzb", "--engine", "vm"]);
    ok(&p);
    assert_eq!(p.stdout, source.stdout);
    let exe = if cfg!(windows) { "app.exe" } else { "app" };
    ok(&tool(
        &d,
        &[
            "build",
            "main.yuz",
            "--standalone",
            "--experimental-interpreter-only",
            "-o",
            exe,
        ],
    ));
    let isolated = dir();
    let o = Command::new(d.join(exe))
        .current_dir(isolated)
        .env("PATH", "")
        .output()
        .unwrap();
    ok(&o);
    assert_eq!(o.stdout, source.stdout);
}
#[test]
fn embedded_resources_and_business_error_exit() {
    let d = dir();
    std::fs::create_dir(d.join("src")).unwrap();
    std::fs::write(
        d.join("yuz.toml"),
        "[package]\nname='app'\n[resources]\nmessage='message.txt'\n",
    )
    .unwrap();
    std::fs::write(d.join("message.txt"), "embedded").unwrap();
    std::fs::write(d.join("src/main.yuz"),"use std.io;use std.resource;func main() throws{io.println(try resource.readText(\"message\"));}").unwrap();
    let exe = if cfg!(windows) {
        "resource.exe"
    } else {
        "resource"
    };
    ok(&tool(
        &d,
        &[
            "build",
            "--standalone",
            "--experimental-interpreter-only",
            "-o",
            exe,
        ],
    ));
    let o = Command::new(d.join(exe))
        .current_dir(dir())
        .output()
        .unwrap();
    ok(&o);
    assert_eq!(o.stdout, b"embedded\n");
    std::fs::write(
        d.join("bad.yuz"),
        "func main() throws{throw Error(\"failed\");}",
    )
    .unwrap();
    let o = tool(&d, &["run", "bad.yuz"]);
    assert!(!o.status.success());
    assert!(String::from_utf8_lossy(&o.stderr).contains("failed"));
}
#[test]
fn build_rejects_invalid_source_and_overwrites() {
    let d = dir();
    let text = "func main(){const x=1;x=2;}";
    std::fs::write(d.join("bad.yuz"), text).unwrap();
    assert!(
        !tool(&d, &["build", "bad.yuz", "-o", "bad.yuzb"])
            .status
            .success()
    );
    assert!(!d.join("bad.yuzb").exists());
    std::fs::write(d.join("main.yuz"), "func main(){}").unwrap();
    assert!(
        !tool(&d, &["build", "main.yuz", "-o", "main.yuz"])
            .status
            .success()
    );
    assert_eq!(
        std::fs::read_to_string(d.join("main.yuz")).unwrap(),
        "func main(){}"
    );
    assert!(
        !tool(&d, &["build", "main.yuz", "--standalone"])
            .status
            .success()
    );
}
#[test]
fn tests_and_concise_version() {
    let d = dir();
    std::fs::write(
        d.join("tests.yuz"),
        "func test_a(){assert(true);}func test_b(){assert_eq(2+2,4);}",
    )
    .unwrap();
    let o = tool(&d, &["test", "tests.yuz"]);
    ok(&o);
    assert!(String::from_utf8_lossy(&o.stdout).contains("2 passed"));
    let version = tool(&d, &["--version"]);
    ok(&version);
    assert_eq!(String::from_utf8_lossy(&version.stdout).trim(), "yuz 0.2.0");
}

#[test]
fn build_cannot_overwrite_any_linked_source_file() {
    let d = dir();
    let dependency = "export func answer() int{return 7;}";
    std::fs::write(d.join("model.yuz"), dependency).unwrap();
    std::fs::write(
        d.join("main.yuz"),
        "use app.model.answer;func main(){answer();}",
    )
    .unwrap();
    for extra in [
        &[][..],
        &["--standalone", "--experimental-interpreter-only"][..],
    ] {
        let mut args = vec!["build", "main.yuz", "-o", "model.yuz"];
        args.extend_from_slice(extra);
        let output = tool(&d, &args);
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("cannot overwrite source"));
        assert_eq!(
            std::fs::read_to_string(d.join("model.yuz")).unwrap(),
            dependency
        );
    }
}

#[test]
fn execution_statistics_identify_vm_and_reference_engines_without_polluting_stdout() {
    let d = dir();
    std::fs::write(d.join("main.yuz"), "func main(){std.io.println(7);}").unwrap();
    let output = tool(&d, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, b"7\n");
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    assert_eq!(stats["native_calls"], 0);
    assert!(stats["steps"].as_u64().unwrap() > 0);
    std::fs::write(
        d.join("main.yuz"),
        "interface Missing{func value() int;}func main(){var x Missing?=null;if x!=null{std.io.println(x.value());}std.io.println(7);}",
    )
    .unwrap();
    let output = tool(&d, &["run", "main.yuz", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, b"7\n");
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    assert!(stats["fallback_reason"].is_null());
    let output = tool(&d, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, b"7\n");
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    assert!(stats["fallback_reason"].is_null());
    let output = tool(&d, &["run", "main.yuz", "--engine", "reference", "--stats"]);
    ok(&output);
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], "reference");
    assert_eq!(stats["reference_fallback"], false);
}

#[test]
fn unicode_scalar_programs_do_not_fall_back_to_reference() {
    let d = dir();
    std::fs::write(
        d.join("main.yuz"),
        "func main(){var text=\"A猫😀\";std.io.println(text[1]);}",
    )
    .unwrap();
    let output = tool(&d, &["run", "main.yuz", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, "猫\n".as_bytes());
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], auto_engine_name());
    assert_eq!(stats["reference_fallback"], false);
    if auto_engine_name() == "vm" {
        assert!(stats["vm_calls"].is_null());
    }
}

#[test]
fn typed_lists_and_generic_calls_really_execute_bytecode() {
    let d = dir();
    std::fs::write(d.join("main.yuz"),"func first[T](values List[T]) T{return values[0];}func main(){const values=[7];values.push(8);var total=0;for value in values{total+=value;}std.io.println(first(values)+total);}").unwrap();
    let output = tool(&d, &["run", "main.yuz", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, b"22\n");
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["engine"], auto_engine_name());
    assert_eq!(stats["reference_fallback"], false);
    assert!(stats["lowered_functions"].as_u64().unwrap() >= 2);
}

#[test]
fn compiler_smoke_runs_as_source_and_verified_package_without_ast_fallback() {
    let d = dir();
    std::fs::write(
        d.join("main.yuz"),
        include_str!("../examples/compiler-smoke.yuz"),
    )
    .unwrap();
    let source = tool(&d, &["run", "main.yuz", "--engine", "vm", "--stats"]);
    ok(&source);
    assert_eq!(source.stdout, "8274\n😀\n".as_bytes());
    let stats: serde_json::Value = serde_json::from_slice(&source.stderr).unwrap();
    assert_eq!(stats["reference_fallback"], false);
    ok(&tool(&d, &["build", "main.yuz", "-o", "app.yuzb"]));
    let isolated = dir();
    std::fs::copy(d.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    let package = tool(&isolated, &["run", "app.yuzb", "--engine", "vm"]);
    ok(&package);
    assert_eq!(package.stdout, source.stdout);
}

#[test]
fn unsigned_context_with_temporary_method_receiver_runs_in_bytecode() {
    let d = dir();
    std::fs::write(d.join("main.yuz"),"struct S{func value() uint64{return 1;}}func main(){std.io.println(18446744073709551615>S{}.value());}").unwrap();
    let output = tool(&d, &["run", "main.yuz", "--stats"]);
    ok(&output);
    assert_eq!(output.stdout, b"true\n");
    let stats: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(stats["reference_fallback"], false);
    assert_eq!(stats["engine"], "vm");
    let forced = tool(&d, &["run", "main.yuz", "--engine", "vm"]);
    ok(&forced);
    assert_eq!(forced.stdout, b"true\n");
}
