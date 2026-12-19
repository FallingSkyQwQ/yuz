//! Canonical standard-record normalization across aliases, modules and artifacts.
use std::{
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};
use yuz::{
    artifact::{self, Package},
    ast::{Function, Item, Program, Span, Type},
    hir::{Binding, CheckedProgram},
    stdlib::PROCESS_OUTPUT_RECORD,
};

fn checked(source: &str) -> CheckedProgram {
    yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"))
}

fn local<'a>(p: &'a CheckedProgram, name: &str) -> &'a Binding {
    p.semantics()
        .bindings
        .iter()
        .find(|b| b.name == name)
        .unwrap_or_else(|| panic!("missing binding {name}"))
}

fn function<'a>(p: &'a CheckedProgram, name: &str) -> &'a Function {
    p.program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Function(f) if f.name == name => Some(f),
            _ => None,
        })
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn record_declarations(program: &Program) -> usize {
    program
        .items
        .iter()
        .filter(|item| matches!(item, Item::Struct(s) if s.name == "process::Output"))
        .count()
}

fn assert_process_output_schema(p: &CheckedProgram) {
    let owner = p
        .semantics()
        .type_symbol("process::Output")
        .expect("canonical process::Output type symbol");
    let record = &p.semantics().structs[&owner];
    assert_eq!(
        record
            .fields
            .iter()
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>(),
        ["code", "success", "stdout", "stderr"]
    );
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("target/record-module-tests")
            .join(format!(
                "{label}-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn write(path: &Path, source: &str) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(path, source).unwrap();
}

#[test]
fn qualified_and_aliased_process_output_roundtrip_through_checked_hir_vm_and_reference() {
    let sources = [
        r#"use std.process as p;func take(x p.Output) p.Output{return x;}
        func main(){var a=p.Output{code:7,success:true,stdout:"one",stderr:""};var b=a;b.stdout="two";
        assert_eq(a.stdout,"one");assert_eq(b.stdout,"two");assert_eq(b.code??0,7);const c=take(a);assert(c.success);}"#,
        r#"use std.process.Output;func take(x Output) Output{return x;}
        func main(){const a=Output{code:null,success:true,stdout:"kept",stderr:""};const b=take(a);assert_eq(b.stdout,"kept");}"#,
        r#"use std.process.Output as Out;func take(x std.process.Output) Out{return std.process.Output{code:3,success:true,stdout:"qualified",stderr:""};}
        func main(){const a=take(Out{code:null,success:false,stdout:"",stderr:""});assert_eq(a.stdout,"qualified");assert_eq(a.code??0,3);}"#,
        r#"use std.process as p;use p.Output as Output;
        func main(){const a Output=Output{code:null,success:true,stdout:"chain",stderr:""};assert_eq(a.stdout,"chain");}"#,
    ];
    for source in sources {
        let p = checked(source);
        assert_eq!(record_declarations(p.program()), 1, "{source}");
        assert_process_output_schema(&p);
        assert_eq!(
            local(&p, "a").ty,
            Type::named("process::Output"),
            "{source}"
        );
        let owner = p.semantics().type_symbol("process::Output").unwrap();
        assert!(
            p.semantics().expressions.values().any(|e| {
                matches!(e.resolution, Some(yuz::hir::Resolution::Field { owner: o, .. }) if o == owner)
            }),
            "{source}"
        );
        assert_eq!(
            yuz::check::checked(p.program().clone()).unwrap(),
            p,
            "{source}"
        );
        yuz::runtime::execute(p.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
        let module =
            yuz::vm::lower::lower_checked(&p, "main").unwrap_or_else(|e| panic!("{source}\n{e:?}"));
        yuz::vm::verify::verify(&module).unwrap();
        let stats = yuz::vm::execute::MemoryStats::default();
        drop(
            yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats)
                .unwrap_or_else(|e| panic!("{source}\n{e}")),
        );
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "{source}"
        );
    }
}

#[test]
fn signatures_closures_casts_and_nested_record_shapes_are_canonical() {
    let p = checked(
        r#"use std.process.Output as Output;
        struct Holder{record Output;maybe Output?;records List[Output];}
        func apply(callback func(Output) Output,value Output) Output{return callback(value);}
        func make() Output{return Output{code:1,success:true,stdout:"nested",stderr:""};}
        func nullable() Output?{return make();}
        func main(){
            const holder=Holder{record:make(),maybe:null,records:[make()]};
            const callback func(Output) Output=func(x Output) Output{return x;};
            const result=apply(callback,holder.record);
            const array=Array[Output,1]([result]);
            const copy=array[0];
            const maybe=nullable();
            if maybe!=null{assert_eq(maybe.stdout,"nested");}
            assert_eq(copy.stdout,"nested");
        }"#,
    );
    let record = Type::named("process::Output");
    let apply = function(&p, "apply");
    let Type::Function(signature) = &apply.params[0].ty else {
        panic!("callback parameter");
    };
    assert_eq!(signature.params.len(), 1);
    assert_eq!(signature.params[0].ty, record);
    assert_eq!(*signature.return_type, record);
    assert_eq!(apply.params[1].ty, record);
    assert_eq!(apply.return_type, record);
    let holder = p
        .program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Struct(s) if s.name == "Holder" => Some(s),
            _ => None,
        })
        .unwrap();
    assert_eq!(holder.fields[0].ty, record);
    assert_eq!(
        holder.fields[1].ty,
        Type::Nullable(Box::new(record.clone()))
    );
    assert_eq!(
        holder.fields[2].ty,
        Type::Named("List".into(), vec![record.clone()])
    );
    let Type::Function(callback) = &local(&p, "callback").ty else {
        panic!("closure binding type");
    };
    assert_eq!(callback.params[0].ty, record);
    assert_eq!(*callback.return_type, record);
    assert_eq!(local(&p, "result").ty, record);
    assert_eq!(
        local(&p, "array").ty,
        Type::Array(Box::new(record.clone()), 1)
    );
    assert_eq!(local(&p, "copy").ty, record);
    assert_eq!(local(&p, "maybe").ty, Type::Nullable(Box::new(record)));
    assert_eq!(record_declarations(p.program()), 1);
    assert_eq!(yuz::check::checked(p.program().clone()).unwrap(), p);
}

#[test]
fn user_types_generics_aliases_and_local_values_shadow_record_names_correctly() {
    let user = checked(
        r#"use std.process.Output as Output;struct Output{value int;}
        func main(){const x=Output{value:7};const y Output=x;assert_eq(y.value,7);}"#,
    );
    assert_eq!(local(&user, "x").ty, Type::named("Output"));
    assert_eq!(local(&user, "y").ty, Type::named("Output"));
    assert_eq!(record_declarations(user.program()), 1);
    assert!(user.program().items.iter().any(|item| {
        matches!(item, Item::Struct(s) if s.name == "Output" && s.fields.len() == 1 && s.fields[0].name == "value")
    }));
    assert_process_output_schema(&user);
    assert_eq!(yuz::check::checked(user.program().clone()).unwrap(), user);

    let generic = checked(
        r#"use std.process.Output as Output;
        func id[Output](x Output) Output{return x;}
        func make() Output{return Output{code:null,success:true,stdout:"ok",stderr:""};}
        func main(){
            const Output=9;
            const item Output=Output{code:1,success:true,stdout:"v",stderr:""};
            const same=Output;
            const record Output=make();
            assert_eq(Output,9);assert_eq(same,9);assert_eq(record.stdout,"ok");
            assert_eq(item.code??0,1);const copied=id[int](7);assert_eq(copied,7);
        }"#,
    );
    assert_eq!(function(&generic, "id").params[0].ty, Type::named("Output"));
    assert_eq!(function(&generic, "id").return_type, Type::named("Output"));
    assert_eq!(
        function(&generic, "make").return_type,
        Type::named("process::Output")
    );
    assert_eq!(local(&generic, "item").ty, Type::named("process::Output"));
    assert_eq!(local(&generic, "record").ty, Type::named("process::Output"));
    assert_eq!(local(&generic, "same").ty, Type::named("int"));
    assert_eq!(record_declarations(generic.program()), 1);
    assert_eq!(
        yuz::check::checked(generic.program().clone()).unwrap(),
        generic
    );

    let error = yuz::compile_checked(
        "use std.process as p;func ignore[p](x p.Output) int{return 0;}func main(){}",
    )
    .unwrap_err();
    assert!(error.message.contains("unknown type"), "{error}");

    let local_shadow = checked(
        r#"use std.process as p;func main(){
            const record p.Output=p.Output{code:null,success:true,stdout:"outer",stderr:""};
            const p=record;assert_eq(p.stdout,"outer");
        }"#,
    );
    assert_eq!(
        local(&local_shadow, "record").ty,
        Type::named("process::Output")
    );
    assert_eq!(local(&local_shadow, "p").ty, Type::named("process::Output"));
    assert_eq!(record_declarations(local_shadow.program()), 1);
    assert_eq!(
        yuz::check::checked(local_shadow.program().clone()).unwrap(),
        local_shadow
    );
}

#[test]
fn module_reexports_and_aliases_share_one_canonical_process_output_record() {
    let temp = TempDir::new("module-records");
    write(
        &temp.path().join("model.yuz"),
        r#"export use std.process.Output as Output;
        export func make() Output{return Output{code:1,success:true,stdout:"module",stderr:""};}
        export func take(x Output) Output{return x;}"#,
    );
    write(
        &temp.path().join("facade.yuz"),
        r#"export use app.model.Output as Output;
        export use app.model.make as make;
        export use app.model.take as take;"#,
    );
    write(
        &temp.path().join("worker.yuz"),
        r#"use std.process.Output as Output;
        export func stamp(x Output) Output{return x;}"#,
    );
    let source = r#"use std.process as p;
        use app.facade.Output as ExportedOutput;
        use app.facade.make;
        use app.facade.take;
        use app.worker.stamp;
        func useQualified(x p.Output) p.Output{return x;}
        func main(){
            var made ExportedOutput=make();
            const copied=take(made);
            const stamped=stamp(copied);
            made.stdout="changed";
            assert_eq(made.stdout,"changed");
            assert_eq(copied.stdout,"module");
            assert_eq(stamped.stdout,"module");
            assert(copied.success);
            const qualified=useQualified(stamped);
            assert_eq(qualified.stderr,"");
            const fresh=p.Output{code:null,success:false,stdout:"local",stderr:""};
            assert(!fresh.success);
        }"#;
    let main_path = temp.path().join("main.yuz");
    write(&main_path, source);
    let loaded =
        yuz::modules::load_project(source, main_path.to_str().unwrap(), temp.path(), "app")
            .unwrap();
    let checked = yuz::check::checked(loaded.program).unwrap();
    assert_eq!(record_declarations(checked.program()), 1);
    assert_process_output_schema(&checked);
    for name in ["made", "copied", "stamped", "qualified", "fresh"] {
        assert_eq!(
            local(&checked, name).ty,
            Type::named("process::Output"),
            "{name}"
        );
    }
    assert_eq!(
        yuz::check::checked(checked.program().clone()).unwrap(),
        checked
    );
    yuz::runtime::execute(checked.program()).unwrap();
    let module = yuz::vm::lower::lower_checked(&checked, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    let stats = yuz::vm::execute::MemoryStats::default();
    drop(
        yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats).unwrap(),
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn module_user_type_named_output_does_not_collide_with_the_standard_record() {
    let temp = TempDir::new("module-collision");
    write(
        &temp.path().join("model.yuz"),
        r#"export struct Output{value int;}
        export func makeUser() Output{return Output{value:4};}"#,
    );
    let source = r#"use app.model.Output as ModelOutput;
        use app.model.makeUser;
        func main(){
            const user ModelOutput=makeUser();
            assert_eq(user.value,4);
            const record std.process.Output=std.process.Output{code:null,success:true,stdout:"std",stderr:""};
            assert(record.success);
        }"#;
    let main_path = temp.path().join("main.yuz");
    write(&main_path, source);
    let loaded =
        yuz::modules::load_project(source, main_path.to_str().unwrap(), temp.path(), "app")
            .unwrap();
    let checked = yuz::check::checked(loaded.program).unwrap();
    assert_eq!(record_declarations(checked.program()), 1);
    assert_process_output_schema(&checked);
    let user_struct = checked
        .program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Struct(s) if s.name != "process::Output" => Some(s.name.clone()),
            _ => None,
        })
        .expect("flattened user struct");
    assert!(user_struct.starts_with("$yuz$"), "{user_struct}");
    assert_eq!(local(&checked, "user").ty, Type::named(user_struct));
    assert_eq!(local(&checked, "record").ty, Type::named("process::Output"));
    assert_eq!(
        yuz::check::checked(checked.program().clone()).unwrap(),
        checked
    );
    yuz::runtime::execute(checked.program()).unwrap();
}

#[test]
fn checked_program_serialization_and_artifact_packages_keep_the_record_declaration() {
    let source = r#"use std.process.Output as Output;
        func make() Output{return Output{code:2,success:true,stdout:"saved",stderr:""};}
        func main(){const x=make();assert_eq(x.stdout,"saved");}"#;
    let checked = checked(source);
    let program: Program =
        serde_json::from_slice(&serde_json::to_vec(checked.program()).unwrap()).unwrap();
    let rechecked = yuz::check::checked(program).unwrap();
    assert_eq!(rechecked, checked);
    assert_eq!(record_declarations(rechecked.program()), 1);

    let temp = TempDir::new("artifact-records");
    let direct_path = temp.path().join("direct.yuzb");
    let direct = Package::new(
        checked.program().clone(),
        "main.yuz".into(),
        source.into(),
        Default::default(),
    );
    artifact::write_package(&direct_path, &direct).unwrap();
    let restored = artifact::read_package(&direct_path).unwrap();
    assert_eq!(restored.program, direct.program);
    assert!(restored.checked.is_none());
    assert_eq!(
        yuz::check::checked(restored.program.clone()).unwrap(),
        checked
    );

    let module_source = r#"use std.process.Output as Output;
        func main(){const x=Output{code:null,success:true,stdout:"pkg",stderr:""};assert(x.success);}"#;
    let main_path = temp.path().join("main.yuz");
    write(&main_path, module_source);
    let loaded = yuz::modules::load_project(
        module_source,
        main_path.to_str().unwrap(),
        temp.path(),
        "app",
    )
    .unwrap();
    let linked_checked = yuz::check::checked(loaded.program).unwrap();
    let bytecode = yuz::vm::lower::lower_checked(&linked_checked, "main").unwrap();
    yuz::vm::verify::verify(&bytecode).unwrap();
    let mut package = Package::new(
        linked_checked.program().clone(),
        main_path.to_string_lossy().into_owned(),
        module_source.into(),
        Default::default(),
    );
    package.sources = loaded.sources;
    package.checked = Some(linked_checked.clone());
    package.bytecode = Some(bytecode);
    package.representation = "register-bytecode".into();
    let package_path = temp.path().join("module.yuzb");
    artifact::write_package(&package_path, &package).unwrap();
    let restored = artifact::read_package(&package_path).unwrap();
    assert_eq!(&restored.program, linked_checked.program());
    assert!(restored.checked.is_none());
    let bytecode = restored.bytecode.as_ref().expect("restored bytecode");
    yuz::vm::verify::verify(bytecode).unwrap();
    assert_eq!(
        yuz::check::checked(restored.program.clone()).unwrap(),
        linked_checked
    );
}

#[test]
fn conflicting_standard_record_declarations_are_rejected_and_spans_are_not_identity() {
    let mut program = yuz::parser::parse("func main(){}").unwrap();
    let mut identical = PROCESS_OUTPUT_RECORD.definition(Span::new(0, 0));
    identical.span = Span::new(1, 1);
    program.items.push(Item::Struct(identical));
    let accepted = yuz::check::checked(program).unwrap();
    assert_eq!(record_declarations(accepted.program()), 1);
    assert_eq!(
        yuz::check::checked(accepted.program().clone()).unwrap(),
        accepted
    );

    let mut program = yuz::parser::parse("func main(){}").unwrap();
    let mut conflicting = PROCESS_OUTPUT_RECORD.definition(Span::default());
    conflicting.fields[0].name = "exit".into();
    program.items.push(Item::Struct(conflicting));
    let error = yuz::check::checked(program).unwrap_err();
    assert!(
        error
            .message
            .contains("conflicting standard record declaration"),
        "{error}"
    );
}

#[test]
fn user_methods_and_receivers_canonicalize_process_output_signatures_and_bodies() {
    let p = checked(
        r#"use std.process.Output as Output;
        struct Holder{
            record Output;
            func take() Output{return this.record;}
            func replace(next Output) Output{const old=this.record;this.record=next;return old;}
        }
        func main(){
            var holder=Holder{record:Output{code:3,success:true,stdout:"old",stderr:""}};
            const got=holder.take();
            assert_eq(got.stdout,"old");
            const old=holder.replace(Output{code:null,success:false,stdout:"new",stderr:""});
            assert_eq(old.stdout,"old");
            assert_eq(holder.record.stdout,"new");
            assert(!holder.record.success);
        }"#,
    );
    let holder = p
        .program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Struct(s) if s.name == "Holder" => Some(s),
            _ => None,
        })
        .unwrap();
    assert_eq!(holder.fields[0].ty, Type::named("process::Output"));
    let implementation = p
        .program()
        .items
        .iter()
        .find_map(|item| match item {
            Item::Impl(i) => Some(i),
            _ => None,
        })
        .unwrap();
    let take = implementation
        .methods
        .iter()
        .find(|f| f.name == "take")
        .unwrap();
    assert_eq!(take.return_type, Type::named("process::Output"));
    let replace = implementation
        .methods
        .iter()
        .find(|f| f.name == "replace")
        .unwrap();
    assert_eq!(replace.params[1].ty, Type::named("process::Output"));
    assert_eq!(replace.return_type, Type::named("process::Output"));
    assert_eq!(local(&p, "got").ty, Type::named("process::Output"));
    assert_eq!(local(&p, "old").ty, Type::named("process::Output"));
    assert!(p.semantics().method_calls.len() >= 2);
    assert_eq!(record_declarations(p.program()), 1);
    assert_eq!(yuz::check::checked(p.program().clone()).unwrap(), p);
    yuz::runtime::execute(p.program()).unwrap();
    let module = yuz::vm::lower::lower_checked(&p, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    let stats = yuz::vm::execute::MemoryStats::default();
    drop(
        yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats).unwrap(),
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
