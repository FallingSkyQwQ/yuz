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
