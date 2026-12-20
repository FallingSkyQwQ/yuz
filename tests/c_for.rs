use std::{path::PathBuf, process::Command};
use yuz::{compile, runtime, vm};
fn both(source: &str) -> vm::ir::Module {
    let p = compile(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let m = vm::lower::lower(&p, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    vm::verify::verify(&m).unwrap();
    let reference = runtime::execute(&p).unwrap_or_else(|e| panic!("reference {source}\n{e}"));
    let actual = vm::execute::execute(&m).unwrap_or_else(|e| panic!("vm {source}\n{e}"));
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    m
}
#[test]
fn three_clause_and_existing_range_collection_loops_coexist() {
    let m = both(include_str!("../examples/c-for-smoke.yuz"));
    assert_eq!(vm::execute::execute(&m).unwrap().stdout, "9\n9\n");
}
#[test]
fn parentheses_and_optional_step_semicolon_preserve_the_issue_spelling() {
    for header in [
        "var i=0;i<3;i+=1",
        "var i=0;i<3;i+=1;",
        "(var i=0;i<3;i+=1)",
        "(var i=0;i<3;i+=1;)",
    ] {
        both(&format!(
            "func main(){{var total=0;for {header}{{total+=i;}}assert_eq(total,3);}}"
        ));
    }
}
#[test]
fn each_clause_can_be_omitted_and_missing_condition_can_be_infinite() {
    for source in [
        "func main(){var i=0;for ;i<3;i+=1{}assert_eq(i,3);}",
        "func main(){var total=0;for var i=0;;i+=1{if i==3{break;}total+=i;}assert_eq(total,3);}",
        "func main(){var total=0;for var i=0;i<3;{total+=i;i+=1;}assert_eq(total,3);}",
        "func main(){for ;;{break;}for (;;;){break;}}",
        "func main(){for const i=0;i<1;{assert_eq(i,0);break;}}",
    ] {
        both(source);
    }
    let p = compile("func main() int{for ;;{}}").unwrap();
    vm::verify::verify(&vm::lower::lower(&p, "main").unwrap()).unwrap();
}
#[test]
fn init_runs_once_step_follows_continue_and_break_skips_step() {
    both(
        r#"
        func init(log List[int]) int{log.push(99);return 0;}
        func cond(i int,log List[int]) bool{log.push(i);return i<5;}
        func next(i int,log List[int]) int{log.push(10+i);return i+1;}
        func main(){const log List[int]=[];for var i=init(log);cond(i,log);i=next(i,log){if i==1{continue;}if i==3{break;}}assert_eq(log,[99,0,10,1,11,2,12,3]);}
    "#,
    );
    both(
        "func next() int{assert(false);return 0;}func value() int{for var i=0;i<3;i=next(){return i;}return 99;}func main(){assert_eq(value(),0);}",
    );
    both(
        "func next() int{assert(false);return 0;}func main(){for var i=0;false;i=next(){assert(false);}}",
    );
}
#[test]
fn header_scope_and_body_shadow_do_not_leak_or_change_the_step_binding() {
    both(
        "func main(){var i=99;var count=0;for var i=0;i<3;i+=1{var i=7;count+=i;}assert_eq(i,99);assert_eq(count,21);}",
    );
    assert!(compile("func main(){for var i=0;i<1;i+=1{}assert_eq(i,1);}").is_err());
    assert!(compile("func main(){for var i=i;i<1;i+=1{}}").is_err());
}
#[test]
fn nested_loops_and_switch_target_the_nearest_loop() {
    both(
        "func main(){var total=0;for var i=0;i<3;i+=1{for j in 0..3{if j==1{continue;}if j==2{break;}total+=i;}for var j=0;j<2;j+=1{if j==0{continue;}total+=10;}switch i{case 1:continue;default:total+=100;}}assert_eq(total,233);}",
    );
}
#[test]
fn nullable_conditions_refine_body_and_step_updates_the_nullable_binding() {
    both(
        "func main(){const values=[1,2,3];var item=values.pop();var total=0;for ;item!=null;item=values.pop(){total+=item;}assert_eq(total,6);assert(item==null);}",
    );
}
#[test]
fn numeric_widths_and_generics_are_kept_in_header_and_step() {
    both(
        "func count[T](value T) T{for var i=0;i<3;i+=1{const copy T=value;}return value;}func main(){assert_eq(count[int8](7),int8(7));var n=0;for var i uint64=9223372036854775808;i<9223372036854775811;i+=1{n+=1;}assert_eq(n,3);}",
    );
}
#[test]
fn malformed_headers_are_rejected_without_replacing_for_in() {
    for source in [
        "func main(){for var i=0 i<3;i+=1{}}",
        "func main(){for var i=0;i<3 i+=1{}}",
        "func main(){for var i=0;i<3;i+=1;}",
        "func main(){for (var i=0;i<3;i+=1 {}}",
        "func main(){for return;true;{}}",
        "func main(){for ;;var i=0{}}",
        "func main(){for var i=0;1;i+=1{}}",
        "func main(){for const i=0;i<3;i+=1{}}",
        "func main(){for var i=0;i<3;(i+1)=1{}}",
        "func main(){for ;;i++{}}",
    ] {
        assert!(compile(source).is_err(), "accepted {source}");
    }
    both("func main(){var n=0;for i in 0..3{n+=i;}assert_eq(n,3);}");
}
#[test]
fn reference_cleanup_precedes_step_and_header_cells_are_captured_lexically() {
    let p=compile("func main(){const log List[int]=[];for var i=0;i<3;i+=1{defer{log.push(100+i);}log.push(i);if i==2{break;}}assert_eq(log,[0,100,1,101,2,102]);}").unwrap();
    runtime::execute(&p).unwrap();
    let p = compile(
        "func main(){var f func() int=()=>99;for var i=0;i<3;i+=1{f=()=>i;}assert_eq(f(),3);}",
    )
    .unwrap();
    runtime::execute(&p).unwrap();
    let p = compile(
        "func main(){var total=0;defer{for var i=0;i<3;i+=1{total+=i;}assert_eq(total,3);}}",
    )
    .unwrap();
    runtime::execute(&p).unwrap();
}
#[test]
fn pure_scalar_c_for_kernel_stays_native_eligible() {
    let m = both(
        "func sum(n int) int{var total=0;for var i=0;i<n;i+=1{total+=i;}return total;}func main(){assert_eq(sum(5),10);}",
    );
    let ids = yuz::jit::emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = ids
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    assert_eq!(ids.len(), 2);
    assert!(names.contains(&"sum"));
    assert!(
        names.contains(&"main"),
        "main uses only scalar assert_eq and is native eligible"
    );
}
#[test]
fn packaged_c_for_source_keeps_real_vm_execution() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/c-for-cli")
        .join(std::process::id().to_string());
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("main.yuz"),
        include_str!("../examples/c-for-smoke.yuz"),
    )
    .unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yuz"))
            .current_dir(&root)
            .args(args)
            .output()
            .unwrap()
    };
    let source = run(&["run", "main.yuz", "--engine", "vm", "--stats"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    let stats: serde_json::Value = serde_json::from_slice(&source.stderr).unwrap();
    assert_eq!(stats["engine"], "vm");
    assert_eq!(stats["reference_fallback"], false);
    assert!(
        run(&["build", "main.yuz", "-o", "app.yuzb"])
            .status
            .success()
    );
    let package = run(&["run", "app.yuzb", "--engine", "vm"]);
    assert!(
        package.status.success(),
        "{}",
        String::from_utf8_lossy(&package.stderr)
    );
    assert_eq!(source.stdout, package.stdout);
}

#[test]
fn omitted_initializer_can_update_an_ordinary_parameter_without_changing_caller() {
    both(
        "func down(n int) int{var total=0;for ;n>0;n-=1{total+=n;}return total;}func main(){const value=3;assert_eq(down(value),6);assert_eq(value,3);}",
    );
}
