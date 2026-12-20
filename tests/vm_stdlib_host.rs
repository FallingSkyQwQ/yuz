//! Small forced-VM standard helper receipts. No reference/AST execution here.
use std::{
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Options, Value},
    ir::*,
    lower, verify,
};
fn module(source: &str) -> Module {
    let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let m = lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    verify::verify(&m).unwrap();
    let m: Module = serde_json::from_slice(&serde_json::to_vec(&m).unwrap()).unwrap();
    verify::verify(&m).unwrap();
    m
}
fn run(source: &str) -> Module {
    let m = module(source);
    let stats = MemoryStats::default();
    drop(execute::execute_with_memory_stats(&m, &Options::default(), &stats).unwrap());
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    m
}
fn quote(path: &std::path::Path) -> String {
    serde_json::to_string(path.to_str().unwrap()).unwrap()
}
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn directory() -> PathBuf {
    let parent = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/stdlib-vm");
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
fn numeric_hosts_preserve_signed_unsigned_and_float_widths() {
    let m = run(r#"use std.num as n;func main(){try{
        assert_eq(n.parseInt8("-128"),int8(-128));assert_eq(n.parseInt16("-32768"),int16(-32768));
        assert_eq(n.parseInt32("-2147483648"),int32(-2147483648));assert_eq(n.parseInt("-9223372036854775808"),-9223372036854775808);
        assert_eq(n.parseUInt8("255"),uint8(255));assert_eq(n.parseUInt16("65535"),uint16(65535));
        assert_eq(n.parseUInt32("4294967295"),uint32(4294967295));assert_eq(n.parseUInt("18446744073709551615"),18446744073709551615);
        assert_eq(n.parseFloat32("1.23456789"),float32(1.23456789));assert_eq(n.parseFloat("1.25e2"),125.0);
        assert_eq(n.format(n.parseInt8("-128")),"-128");assert_eq(n.format(n.parseUInt64("18446744073709551615")),"18446744073709551615");
        assert_eq(n.format(n.parseFloat32("1.23456789")),"1.2345679");
    }catch e{panic(e.message());}}"#);
    assert!(
        m.functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::HostCall { .. }))
    );
}
#[test]
fn business_errors_are_catchable_diagnostics_are_not_and_defer_runs() {
    run(r#"func main(){var clean=0;var caught=0;
        try{defer{clean+=1;}std.num.parseInt8("128");panic("not reached");}catch e{caught+=1;assert(e.message()!="");}
        try{std.num.parseFloat32("1e100");panic("not reached");}catch e{caught+=1;}
        try{std.env.get("invalid=key");panic("not reached");}catch e{caught+=1;}
        assert_eq(clean,1);assert_eq(caught,3);}"#);
    let m = module(
        r#"func main(){try{std.num.format(7);}catch e{panic("must not catch allocation diagnostic");}}"#,
    );
    let stats = MemoryStats::default();
    let options = Options {
        limits: execute::ResourceLimits {
            string_bytes: Some(0),
            ..Default::default()
        },
        ..Default::default()
    };
    let error = execute::execute_with_memory_stats(&m, &options, &stats).unwrap_err();
    assert!(!error.message.contains("must not catch"), "{error}");
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn filesystem_hosts_use_exact_byte_views_sorted_dirs_and_empty_only_remove() {
    let root = directory();
    let file = root.join("猫.txt");
    let nested = root.join("nested");
    let child = nested.join("child");
    run(&format!(
        r#"use std.fs as f;func main(){{try{{
        f.writeText({file},"猫😀\0");assert_eq(f.readText({file}),"猫😀\0");
        const bytes List[uint8]=[0,128,255,7];f.writeBytes({file},bytes[1:3]);
        assert_eq(f.readBytes({file}),[uint8(128),uint8(255)]);
        f.writeText({file},"");assert_eq(f.readBytes({file}).len(),0);
        f.createDir({nested});f.createDirAll({child});assert_eq(f.readDir({root}),["nested","猫.txt"]);
    }}catch e{{panic(e.message());}}
    try{{f.removeDir({nested});panic("removed a nonempty directory");}}catch e{{assert(e.message()!="");}}
    try{{f.removeDir({child});f.removeDir({nested});f.removeFile({file});f.removeDir({root});}}catch e{{panic(e.message());}}
    }}"#,
        file = quote(&file),
        nested = quote(&nested),
        child = quote(&child),
        root = quote(&root)
    ));
    assert!(!root.exists());
}
#[test]
fn managed_host_functions_never_enter_scalar_native_dispatch_or_replay() {
    struct NoScalarHost;
    impl NativeDispatcher for NoScalarHost {
        fn call(
            &mut self,
            m: &Module,
            f: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, yuz::ast::Diagnostic> {
            panic!(
                "managed host function entered scalar dispatcher: {}",
                m.functions[f as usize].name
            )
        }
    }
    let m = module(
        r#"func clock()uint64{return std.time.monotonicMillis();}
        func number()int throws{return try std.num.parseInt("7");}
        func main(){assert(clock()<=clock());try{assert_eq(number(),7);}catch e{panic(e.message());}}"#,
    );
    let stats = MemoryStats::default();
    drop(
        execute::execute_with_native_and_memory_stats(
            &m,
            &Default::default(),
            &mut NoScalarHost,
            &stats,
        )
        .unwrap(),
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn environment_and_time_have_real_vm_results_without_global_mutation() {
    let key = format!(
        "__YUZ_VM_MISSING_{}_{}__",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    );
    assert!(std::env::var_os(&key).is_none());
    run(&format!(
        r#"func main(){{try{{assert_eq(std.env.get({key}),null);assert(std.env.args().len()>0);assert(std.env.cwd()!="");assert(std.time.unixMillis()>0);}}catch e{{panic(e.message());}}const a=std.time.monotonicMillis();assert(std.time.monotonicMillis()>=a);}}"#,
        key = serde_json::to_string(&key).unwrap()
    ));
}
#[test]
fn process_output_uses_the_canonical_record_layout_in_vm() {
    let binary = std::env::current_exe().unwrap();
    run(&format!(
        r#"use std.process.Output as Output;func main(){{try{{
        const output Output=std.process.run({binary},["--list"]);assert(output.success);assert_eq(output.code??-1,0);
        assert(std.string.contains(output.stdout,"process_output_uses_the_canonical_record_layout_in_vm"));
        var copied=output;copied.stdout="different";assert(output.stdout!="different");
        const failure=std.process.run({binary},["--__invalid_yuz_option"]);assert(!failure.success);assert((failure.code??0)!=0);
    }}catch e{{panic(e.message());}}
    try{{std.process.run({missing},[]);panic("unexpected launch");}}catch e{{assert(e.message()!="");}}}}"#,
        binary = quote(&binary),
        missing = quote(&binary.with_file_name("__missing_yuz_process__"))
    ));
}
#[test]
fn malformed_host_contracts_are_rejected_before_any_side_effect() {
    let m = module("func main(){const text=std.num.format(7);}");
    let pc = m.functions[0]
        .code
        .iter()
        .position(|i| matches!(i.op, Op::HostCall { .. }))
        .unwrap();
    for call in [
        yuz::stdlib::HostCall::ReadBytes,
        yuz::stdlib::HostCall::CollectionAny,
        yuz::stdlib::HostCall::UnixMillis,
    ] {
        let mut bad = m.clone();
        let Op::HostCall { call: actual, .. } = &mut bad.functions[0].code[pc].op else {
            unreachable!()
        };
        *actual = call;
        let stats = MemoryStats::default();
        let error =
            execute::execute_with_memory_stats(&bad, &Default::default(), &stats).unwrap_err();
        assert!(error.message.contains("bytecode verification"), "{error}");
        assert_eq!(stats.peak_live_bytes(), 0);
    }
}
#[test]
fn callback_hosts_use_verified_vm_callable_abi() {
    let checked = yuz::compile_checked(
        "func main(){std.io.println(std.collection.any([1],func(x int)bool{return x>0;}));}",
    )
    .unwrap();
    let module = lower::lower_checked(&checked, "main").unwrap();
    verify::verify(&module).unwrap();
    let actual = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
}
