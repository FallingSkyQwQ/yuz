//! Compiler semantic coverage, separate from VM/native host-call coverage.
use yuz::{ast::*, hir::*};
fn checked(source: &str) -> CheckedProgram {
    yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"))
}
fn local<'a>(p: &'a CheckedProgram, name: &str) -> &'a yuz::hir::Binding {
    p.semantics()
        .bindings
        .iter()
        .find(|b| b.name == name)
        .unwrap()
}
#[test]
fn every_numeric_parse_width_and_alias_has_a_concrete_checked_result() {
    for (call, ty) in [
        ("parseInt8", "int8"),
        ("parseInt16", "int16"),
        ("parseInt32", "int32"),
        ("parseInt64", "int64"),
        ("parseInt", "int64"),
        ("parseUInt8", "uint8"),
        ("parseUInt16", "uint16"),
        ("parseUInt32", "uint32"),
        ("parseUInt64", "uint64"),
        ("parseUInt", "uint64"),
        ("parseFloat32", "float32"),
        ("parseFloat64", "float64"),
        ("parseFloat", "float64"),
    ] {
        let p = checked(&format!(
            "use std.num as n;func main(){{try{{const parsed=n.{call}(\"1\");const text=n.format(parsed);}}catch e{{panic(e.message());}}}}"
        ));
        assert_eq!(local(&p, "parsed").ty, Type::named(ty));
        assert_eq!(local(&p, "text").ty, Type::named("string"));
        assert!(
            p.semantics()
                .expressions
                .values()
                .any(|e| e.error_effect == ErrorEffect::MayThrow)
        );
    }
}
#[test]
fn fs_environment_and_clock_contracts_are_checked_without_host_execution() {
    let p = checked(
        r#"use std.fs as fs;func main(){try{
        const bytes=fs.readBytes("never-opened");fs.writeBytes("never-written",[]);
        fs.writeText("never-written","");fs.createDir("never-created");fs.createDirAll("never-created");
        fs.removeFile("never-removed");fs.removeDir("never-removed");const files=fs.readDir("never-opened");
        const value=std.env.get("never-read");const args=std.env.args();const cwd=std.env.cwd();
        const wall=std.time.unixMillis();
    }catch e{panic(e.message());}const mono=std.time.monotonicMillis();}"#,
    );
    assert_eq!(
        local(&p, "bytes").ty,
        Type::Named("List".into(), vec![Type::named("uint8")])
    );
    assert_eq!(
        local(&p, "files").ty,
        Type::Named("List".into(), vec![Type::named("string")])
    );
    assert_eq!(
        local(&p, "value").ty,
        Type::Nullable(Box::new(Type::named("string")))
    );
    assert_eq!(local(&p, "mono").ty, Type::named("uint64"));
}
#[test]
fn nonthrowing_callbacks_preserve_collection_result_relations() {
    let p = checked(
        r#"use std.collection as c;func main(){const xs=[1,2];
        const any=c.any(xs,func(x)bool{return x>0;});const all=c.all(xs,func(x)bool{return x>0;});
        const found=c.find(xs,func(x)bool{return x==2;});
        const folded=c.fold(xs,"",func(acc,x)string{return acc+std.num.format(x);});
        const sorted=c.sorted(xs,func(a,b)bool{return a<b;});}"#,
    );
    assert_eq!(local(&p, "any").ty, Type::named("bool"));
    assert_eq!(local(&p, "all").ty, Type::named("bool"));
    assert_eq!(
        local(&p, "found").ty,
        Type::Nullable(Box::new(Type::named("int")))
    );
    assert_eq!(local(&p, "folded").ty, Type::named("string"));
    assert_eq!(
        local(&p, "sorted").ty,
        Type::Named("List".into(), vec![Type::named("int")])
    );
    assert!(
        p.semantics()
            .expressions
            .values()
            .all(|e| e.error_effect == ErrorEffect::Infallible)
    );
}
#[test]
fn empty_collection_can_infer_from_a_typed_callback_without_duplicate_captures() {
    let p = checked(
        r#"func main(){var count=0;
        const found=std.collection.find([],func(x int)bool{count+=1;return x>0;});
        const folded=std.collection.fold([],"",func(acc string,x int)string{return acc;});
        const sorted=std.collection.sorted([],func(a int,b int)bool{return a<b;});}"#,
    );
    assert_eq!(
        local(&p, "found").ty,
        Type::Nullable(Box::new(Type::named("int")))
    );
    assert_eq!(local(&p, "folded").ty, Type::named("string"));
    assert_eq!(p.semantics().closures.len(), 3);
    let count = local(&p, "count").id;
    assert_eq!(
        p.semantics()
            .closures
            .values()
            .filter(|c| c.captures.iter().any(|c| c.binding == count))
            .count(),
        1
    );
}
#[test]
fn throwing_callback_is_invocation_effect_not_closure_creation_effect() {
    let p = checked(
        r#"func main(){
        const callback=func(x int)bool throws{throw Error("no execution");};
        try{const result=std.collection.any([1],callback);}catch e{assert_eq(e.message(),"no execution");}}"#,
    );
    let callback = local(&p, "callback");
    assert!(matches!(&callback.ty,Type::Function(f) if f.throws));
    assert!(p.semantics().expressions.values().any(
        |e| matches!(e.resolution,Some(Resolution::Builtin(ref n)) if n=="collection::any")
            && e.error_effect == ErrorEffect::MayThrow
    ));
    for e in p.semantics().closures.keys() {
        assert_eq!(
            p.semantics().expressions[e].error_effect,
            ErrorEffect::Infallible
        );
    }
    let error = yuz::compile_checked(
        "func main(){std.collection.any([1],func(x int)bool throws{throw Error(\"e\");});}",
    )
    .unwrap_err();
    assert!(error.message.contains("fallible call"), "{error}");
}
#[test]
fn standard_shape_and_storage_type_errors_are_rejected_before_execution() {
    for expr in [
        "std.num.format(false)",
        "std.num.parseInt(1)",
        "std.num.parseInt[int](\"1\")",
        "std.env.args(1)",
        "std.fs.writeBytes(\"p\",[true])",
        "std.fs.writeBytes(\"p\",[int8(1)])",
        "std.process.run(\"p\",[1])",
        "std.collection.any([1],17)",
        "std.collection.any([1],func(x string)bool{return true;})",
        "std.collection.any([1],func(ref x int)bool{return true;})",
        "std.collection.any([1],func(x int)int{return 1;})",
        "std.collection.fold([1],\"\",func(acc int,x int)int{return x;})",
        "std.collection.sorted([1],func(a int,b int)int{return a;})",
    ] {
        assert!(
            yuz::compile_checked(&format!("func main(){{try{{{expr};}}catch e{{}}}}")).is_err(),
            "accepted {expr}"
        );
    }
    assert!(yuz::compile_checked("func main(){var x=1;std.num.format(ref x);}").is_err());
}
#[test]
fn standard_namespace_aliases_do_not_override_lexical_call_bindings() {
    let p = checked(
        "use std.num.parseInt as parse;func main(){const parse=func(x string)int{return 9;};const result=parse(\"not a number\");}",
    );
    let id = local(&p, "parse").id;
    assert!(
        p.semantics()
            .expressions
            .values()
            .any(|e| e.resolution == Some(Resolution::Binding(id)) && e.ty == Type::named("int"))
    );
    assert!(
        p.semantics()
            .expressions
            .values()
            .all(|e| e.error_effect == ErrorEffect::Infallible)
    );
}
#[test]
fn process_output_has_one_stable_schema_and_aliases_resolve_to_it() {
    let source = r#"use std.process.Output as Output;func take(x Output)std.process.Output{return x;}
        func main(){try{const result=std.process.run("never-launched",[]);const code=result.code;const ok=result.success;}
        catch e{panic(e.message());}const made=Output{code:null,success:true,stdout:"",stderr:""};const copied=take(made);}"#;
    let p = checked(source);
    assert_eq!(p, yuz::check::checked(p.program().clone()).unwrap());
    let owner = p.semantics().type_symbol("process::Output").unwrap();
    let record = &p.semantics().structs[&owner];
    assert_eq!(
        record
            .fields
            .iter()
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>(),
        ["code", "success", "stdout", "stderr"]
    );
    assert_eq!(local(&p, "result").ty, Type::named("process::Output"));
    assert_eq!(local(&p, "made").ty, Type::named("process::Output"));
    assert!(
        p.semantics()
            .expressions
            .values()
            .any(|e| e.resolution == Some(Resolution::Field { owner, index: 1 }))
    );
}
#[test]
fn ordinary_type_and_generic_names_win_over_record_import_aliases() {
    let p = checked(
        r#"use std.process.Output as Output;struct Output{value int;}
        func id[Output](x Output)Output{return x;}func main(){const x=Output{value:7};const y=id(x);}"#,
    );
    assert_eq!(local(&p, "x").ty, Type::named("Output"));
    assert_eq!(local(&p, "y").ty, Type::named("Output"));
}
#[test]
fn builtin_record_construction_and_fields_have_real_vm_layouts() {
    let p = checked(
        r#"use std.process.Output as Output;func main(){
        var a=Output{code:7,success:true,stdout:"kept",stderr:""};var b=a;b.stdout="changed";
        assert_eq(a.stdout,"kept");assert_eq(b.stdout,"changed");assert_eq(b.code??0,7);}"#,
    );
    let module = yuz::vm::lower::lower_checked(&p, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    let stats = yuz::vm::execute::MemoryStats::default();
    drop(
        yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats).unwrap(),
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
