use std::{
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn dir() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/modules")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&d).unwrap();
    d
}
#[test]
fn file_modules_and_aliases_execute() {
    let d = dir();
    std::fs::write(d.join("config.yuz"), "export func answer() int{return 42;}").unwrap();
    let source =
        "use std.io as console;use app.config.answer as read;func main(){console.println(read());}";
    std::fs::write(d.join("main.yuz"), source).unwrap();
    let p = yuz::modules::load(source, d.join("main.yuz").to_str().unwrap(), &d, "app").unwrap();
    yuz::check::check(&p).unwrap();
    assert_eq!(yuz::runtime::execute(&p).unwrap().stdout, "42\n");
}
#[test]
fn imported_types_methods_and_errors_keep_namespace() {
    let d = dir();
    std::fs::write(d.join("model.yuz"),"struct Point{x int;func value() int{return this.x;}}export func origin() Point{return Point{x:7};}").unwrap();
    let src = "use app.model.origin;func main(){var p=origin();assert_eq(p.value(),7);}";
    let p = yuz::modules::load(src, "main.yuz", &d, "app").unwrap();
    yuz::check::check(&p).unwrap();
    yuz::runtime::execute(&p).unwrap();
}
#[test]
fn missing_and_foreign_modules_are_errors() {
    let d = dir();
    assert!(yuz::modules::load("use app.missing;func main(){}", "main.yuz", &d, "app").is_err());
    assert!(yuz::modules::load("use foreign.module;func main(){}", "main.yuz", &d, "app").is_err());
}

#[test]
fn linked_source_identity_reports_the_actual_dependency() {
    let d = dir();
    let dependency = d.join("broken.yuz");
    std::fs::write(
        &dependency,
        "export func answer() int {\n    return \"wrong\";\n}",
    )
    .unwrap();
    let source = "use app.broken.answer;func main(){answer();}";
    let loaded = yuz::modules::load_project(source, "main.yuz", &d, "app").unwrap();
    let error = yuz::check::check(&loaded.program).unwrap_err();
    let rendered = loaded.sources.render(&error);
    assert!(
        rendered.contains(&format!(
            "{}:2:",
            dependency.canonicalize().unwrap().display()
        )),
        "{rendered}"
    );
    let mut package = yuz::artifact::Package::new(
        loaded.program,
        "main.yuz".into(),
        source.into(),
        Default::default(),
    );
    package.sources = loaded.sources;
    let restored: yuz::artifact::Package =
        serde_json::from_slice(&serde_json::to_vec(&package).unwrap()).unwrap();
    assert_eq!(restored.render(&error), rendered);
}

#[test]
fn module_names_do_not_collide_with_valid_root_names_or_other_paths() {
    let d = dir();
    std::fs::write(d.join("a__b.yuz"), "export func f() int{return 1;}").unwrap();
    std::fs::create_dir_all(d.join("a")).unwrap();
    std::fs::write(d.join("a/b.yuz"), "export func f() int{return 2;}").unwrap();
    let source = "use app.a__b.f as first;use app.a.b.f as second;func app__a__b__f() int{return 3;}func main(){assert_eq(first(),1);assert_eq(second(),2);assert_eq(app__a__b__f(),3);}";
    let loaded = yuz::modules::load_project(source, "main.yuz", &d, "app").unwrap();
    yuz::check::check(&loaded.program).unwrap();
    yuz::runtime::execute(&loaded.program).unwrap();
}
