//! Host/reference execution tests. Checker/VM integration is owned separately;
//! parsing directly here is deliberate, not evidence of compiled-path coverage.
use std::{
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

fn run(source: &str) -> yuz::runtime::Execution {
    yuz::runtime::execute(&yuz::parser::parse(source).unwrap()).unwrap()
}
fn quote(text: &str) -> String {
    serde_json::to_string(text).unwrap()
}
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let parent = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/stdlib-reference");
    std::fs::create_dir_all(&parent).unwrap();
    let root = parent.join(format!(
        "{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir(&root).unwrap();
    root
}
#[test]
fn filesystem_reference_reads_writes_bytes_and_lists_only_sorted_basenames() {
    let root = directory();
    let file = root.join("猫.txt");
    let nested = root.join("nested");
    let child = nested.join("child");
    let source = format!(
        r#"
        use std.fs as fs;
        func main() {{
            try {{
                fs.writeText({file},"猫😀\0");
                assert_eq(fs.readText({file}),"猫😀\0");
                fs.writeBytes({file},[0,128,255]);
                const bytes=fs.readBytes({file});
                assert_eq(bytes,[uint8(0),uint8(128),uint8(255)]);
                fs.writeText({file},"");assert_eq(fs.readBytes({file}).len(),0);
                fs.createDir({nested});fs.createDirAll({child});
                assert_eq(fs.readDir({root}),["nested","猫.txt"]);
            }} catch e {{panic(e.message());}}
            try {{fs.removeDir({nested});panic("must not recursively delete");}}
            catch e {{assert(e.message()!="");}}
            try {{fs.removeDir({child});fs.removeDir({nested});fs.removeFile({file});fs.removeDir({root});}}
            catch e {{panic(e.message());}}
        }}
    "#,
        file = quote(file.to_str().unwrap()),
        nested = quote(nested.to_str().unwrap()),
        child = quote(child.to_str().unwrap()),
        root = quote(root.to_str().unwrap())
    );
    run(&source);
    assert!(!root.exists());
}
#[test]
fn number_reference_has_all_exact_widths_and_sixtyfour_bit_aliases() {
    run(r#"
        use std.num as n; use std.num.parseInt as integer;
        func main(){
            try {
                assert_eq(n.parseInt8("-128"),int8(-128));assert_eq(n.parseInt16("32767"),int16(32767));
                assert_eq(n.parseInt32("-2147483648"),int32(-2147483648));assert_eq(n.parseInt64("9223372036854775807"),9223372036854775807);
                assert_eq(n.parseUInt8("255"),uint8(255));assert_eq(n.parseUInt16("65535"),uint16(65535));
                assert_eq(n.parseUInt32("4294967295"),uint32(4294967295));assert_eq(n.parseUInt64("18446744073709551615"),uint64(18446744073709551615));
                assert_eq(integer("7"),7);assert_eq(n.parseUInt("18446744073709551615"),uint64(18446744073709551615));
                assert_eq(n.parseFloat32("1.23456789"),float32(1.23456789));assert_eq(n.parseFloat64("1.25e2"),125.0);assert_eq(n.parseFloat("1.25"),1.25);
                assert_eq(n.format(n.parseFloat32("1.23456789")),"1.2345679");
                assert_eq(n.format(n.parseUInt64("18446744073709551615")),"18446744073709551615");
                assert_eq(n.format(n.parseInt8("-128")),"-128");
                assert(std.math.isNaN(n.parseFloat32("NaN")));assert(!std.math.isFinite(n.parseFloat64("-inf")));
                assert_eq(n.parseFloat32("1e-100"),float32(0));assert_eq(n.parseFloat64("1e-1000"),0.0);
            }catch e{panic(e.message());}
        }
    "#);
}
#[test]
fn parse_errors_are_catchable_and_never_truncate() {
    for (name, text) in [
        ("parseInt8", "128"),
        ("parseInt16", "32768"),
        ("parseInt32", "2147483648"),
        ("parseInt64", "9223372036854775808"),
        ("parseUInt8", "256"),
        ("parseUInt16", "65536"),
        ("parseUInt32", "4294967296"),
        ("parseUInt64", "18446744073709551616"),
        ("parseFloat32", "1e100"),
        ("parseFloat64", "1e1000"),
        ("parseInt", " 1"),
        ("parseUInt", "-1"),
        ("parseFloat", "１.０"),
    ] {
        run(&format!(
            "func main(){{var caught=false;try{{std.num.{name}({});panic(\"unreachable\");}}catch e{{caught=true;assert(e.message()!=\"\");}}assert(caught);}}",
            quote(text)
        ));
    }
}
#[test]
fn read_only_environment_and_clocks_have_reference_paths() {
    let key = format!(
        "__YUZ_STDLIB_TEST_MISSING_{}_{}__",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    );
    assert!(std::env::var_os(&key).is_none());
    run(&format!(
        r#"use std.env as env;use std.time as time;func main(){{
        try{{assert_eq(env.get({key}),null);assert(env.args().len()>0);assert(env.cwd()!="");assert(time.unixMillis()>0);}}
        catch e{{panic(e.message());}}
        const a=time.monotonicMillis();const b=time.monotonicMillis();assert(b>=a);
        try{{env.get("invalid=key");panic("unreachable");}}catch e{{assert(e.message()!="");}}
    }}"#,
        key = quote(&key)
    ));
}
#[test]
fn malformed_new_host_calls_are_diagnostics_not_business_errors() {
    for expression in [
        "std.num.format(false)",
        "std.env.args(1)",
        "std.fs.writeBytes(\"unused\",[true])",
        "std.process.run(\"unused\",[1])",
    ] {
        let error=yuz::runtime::execute(&yuz::parser::parse(&format!("func main(){{try{{{expression};}}catch e{{panic(\"must not catch diagnostic\");}}}} ")).unwrap()).unwrap_err();
        assert!(
            !error.message.contains("must not catch diagnostic"),
            "{error}"
        );
    }
}

#[test]
fn invalid_byte_elements_cannot_truncate_an_existing_file() {
    let root = directory();
    let file = root.join("keep.txt");
    std::fs::write(&file, "keep").unwrap();
    let source = format!(
        "func main(){{std.fs.writeBytes({},[true]);}}",
        quote(file.to_str().unwrap())
    );
    assert!(yuz::runtime::execute(&yuz::parser::parse(&source).unwrap()).is_err());
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "keep");
    std::fs::remove_file(&file).unwrap();
    std::fs::remove_dir(&root).unwrap();
}
