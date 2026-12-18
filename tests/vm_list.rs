fn execute(source: &str) -> yuz::vm::ir::Module {
    let program = yuz::compile(source).unwrap();
    let module = yuz::vm::lower::lower(&program, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    assert_eq!(
        yuz::vm::execute::execute(&module).unwrap().stdout,
        yuz::runtime::execute(&program).unwrap().stdout
    );
    module
}
#[test]
fn lists_share_headers_and_views_keep_backing_after_growth() {
    execute(
        "func main(){const values=[1,2];const alias=values;const view=values[:];values[0]=3;assert_eq(view[0],3);values.push(4);assert_eq(alias.len(),3);values[0]=5;assert_eq(view[0],3);assert_eq(alias[0],5);std.io.println(values);}",
    );
}
#[test]
fn empty_and_nested_lists_clone_independently() {
    execute(
        "func main(){const values List[List[int]]=[[],[1]];values[0].push(7);const copied=values.clone();values[1][0]=8;assert_eq(copied[1][0],1);copied[0].push(9);assert_eq(values[0].len(),1);std.io.println(copied);}",
    );
}
#[test]
fn list_and_view_iteration_use_fixed_value_snapshots() {
    execute(
        "func main(){const values=[1,2];var total=0;for value in values{values.push(9);total+=value;}assert_eq(total,3);assert_eq(values.len(),4);const view=values[:2];for value in view{values[0]=7;total+=value;}assert_eq(total,6);std.io.println(total);}",
    );
}
#[test]
fn generic_lists_and_views_compile_into_cached_instances() {
    execute(
        "func first[T](values List[T]) T{return values[0];}func main(){const values List[int8]=[];values.push(7);assert_eq(first(values),int8(7));const view View[int8]=values;assert_eq(view[0],int8(7));std.io.println(first[int8](values));}",
    );
}
#[test]
fn list_receipts_release_after_last_owners_and_iterator_exit() {
    let module = execute(
        "func main(){const values=[1,2];const alias=values;const view=values[:];values.push(3);for value in values{if value==2{break;}}}",
    );
    let stats = yuz::vm::execute::MemoryStats::default();
    let execution =
        yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats).unwrap();
    drop(execution);
    assert_eq!(stats.live_bytes(), 0);
    assert_eq!(stats.live_allocations(), 0);
    assert!(stats.peak_live_bytes() > 0);
}
