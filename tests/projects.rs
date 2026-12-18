use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/project-tests")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}
fn write(path: impl AsRef<Path>, source: &str) {
    let path = path.as_ref();
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, source).unwrap();
}
fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_yuz"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn success(output: Output) -> Output {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}
fn fixture() -> (PathBuf, PathBuf) {
    let root = directory();
    let app = root.join("app");
    let lib = root.join("numbers");
    write(
        app.join("yuz.toml"),
        "[package]\nname='app'\n[dependencies]\nnumbers={path='../numbers'}\n",
    );
    write(lib.join("yuz.toml"), "[package]\nname='numbers'\n");
    write(
        lib.join("src/index.yuz"),
        "export func add(a int,b int) int{return a+b;}func secret() int{return 99;}",
    );
    write(
        app.join("src/main.yuz"),
        "use numbers.add;func main(){std.io.println(add(3,4));}",
    );
    (app, lib)
}
#[test]
fn local_path_packages_run_and_package_without_the_sources() {
    let (app, _lib) = fixture();
    assert_eq!(
        success(run(&app, &["run", "--engine", "vm"])).stdout,
        b"7\n"
    );
    success(run(&app, &["build", "-o", "app.yuzb"]));
    let isolated = directory();
    std::fs::copy(app.join("app.yuzb"), isolated.join("app.yuzb")).unwrap();
    assert_eq!(
        success(run(&isolated, &["run", "app.yuzb", "--engine", "vm"])).stdout,
        b"7\n"
    );
}
#[test]
fn nonexported_names_are_private_across_packages() {
    let (app, _) = fixture();
    write(
        app.join("src/main.yuz"),
        "use numbers.secret;func main(){secret();}",
    );
    let output = run(&app, &["check"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("not exported"));
}
#[test]
fn dependency_paths_are_relative_to_each_manifest_and_cannot_form_package_cycles() {
    let (app, lib) = fixture();
    write(
        lib.join("yuz.toml"),
        "[package]\nname='numbers'\n[dependencies]\napp='../app'\n",
    );
    let output = run(&app, &["check"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("package dependency cycle"));
}
#[test]
fn transitive_packages_are_not_implicitly_visible_to_the_root() {
    let (app, lib) = fixture();
    let base = lib.parent().unwrap().join("base");
    write(base.join("yuz.toml"), "[package]\nname='base'\n");
    write(
        base.join("src/index.yuz"),
        "export func answer() int{return 9;}",
    );
    write(
        lib.join("yuz.toml"),
        "[package]\nname='numbers'\n[dependencies]\nbase='../base'\n",
    );
    write(
        app.join("src/main.yuz"),
        "use base.answer;func main(){answer();}",
    );
    let output = run(&app, &["check"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("does not depend"));
}
#[test]
fn cyclic_modules_can_reference_declared_functions() {
    let dir = directory();
    write(
        dir.join("main.yuz"),
        "use app.a.answer;func main(){std.io.println(answer());}",
    );
    write(
        dir.join("a.yuz"),
        "use app.b.helper;export func answer() int{return helper();}func seed() int{return 11;}",
    );
    write(
        dir.join("b.yuz"),
        "use app.a.seed;func helper() int{return seed();}",
    );
    assert_eq!(
        success(run(&dir, &["run", "main.yuz", "--engine", "vm"])).stdout,
        b"11\n"
    );
}
#[test]
fn package_keys_must_match_declarations() {
    let (app, lib) = fixture();
    write(lib.join("yuz.toml"), "[package]\nname='other'\n");
    let output = run(&app, &["check"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("must match declared package"));
}

#[test]
fn exported_aliases_can_reexport_own_and_transitive_package_symbols() {
    let (app, lib) = fixture();
    let base = lib.parent().unwrap().join("base");
    write(base.join("yuz.toml"), "[package]\nname='base'\n");
    write(
        base.join("src/index.yuz"),
        "export func answer() int{return 12;}",
    );
    write(
        lib.join("yuz.toml"),
        "[package]\nname='numbers'\n[dependencies]\nbase='../base'\n",
    );
    write(
        lib.join("src/internal.yuz"),
        "func secret() int{return 13;}",
    );
    write(
        lib.join("src/index.yuz"),
        "export use base.answer as fromBase;export use numbers.internal.secret as revealed;export use std.math.sqrt as root;",
    );
    write(
        app.join("src/main.yuz"),
        "use numbers.fromBase;use numbers.revealed;use numbers.root;func main(){assert_eq(fromBase(),12);assert_eq(revealed(),13);assert_eq(root(4),2.0);std.io.println(\"ok\");}",
    );
    assert_eq!(
        success(run(&app, &["run", "--engine", "vm"])).stdout,
        b"ok\n"
    );
}
#[test]
fn cyclic_reexports_are_rejected_instead_of_recursing_forever() {
    let dir = directory();
    write(dir.join("main.yuz"), "use app.a.f;func main(){f();}");
    write(dir.join("a.yuz"), "export use app.b.f;");
    write(dir.join("b.yuz"), "export use app.a.f;");
    let output = run(&dir, &["check", "main.yuz"]);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("re-export cycle"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn dependencies_may_expose_only_file_modules_and_keep_internal_names_private() {
    let (app, lib) = fixture();
    std::fs::remove_file(lib.join("src/index.yuz")).unwrap();
    write(
        lib.join("src/api/index.yuz"),
        "export func value() int{return helper();}func helper() int{return 21;}",
    );
    write(
        app.join("src/main.yuz"),
        "use numbers.api.value;func main(){std.io.println(value());}",
    );
    assert_eq!(
        success(run(&app, &["run", "--engine", "vm"])).stdout,
        b"21\n"
    );
}
#[test]
fn importing_a_dependency_preserves_its_source_diagnostics() {
    let (app, lib) = fixture();
    write(
        lib.join("src/index.yuz"),
        "export func add(a int,b int) int{\nreturn \"wrong\";\n}",
    );
    let output = run(&app, &["check"]);
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(&format!(
            "{}:2:",
            lib.join("src/index.yuz").canonicalize().unwrap().display()
        )),
        "{stderr}"
    );
}
