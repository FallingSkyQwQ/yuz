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

#[test]
fn returned_list_and_view_receipts_follow_their_last_owners() {
    for (source, allocations) in [
        ("func main() List[int]{return [1,2];}", 2),
        (
            "func main() View[int]{var values=[1,2];return values[:];}",
            1,
        ),
    ] {
        let module = execute(source);
        let stats = yuz::vm::execute::MemoryStats::default();
        let result =
            yuz::vm::execute::execute_with_memory_stats(&module, &Default::default(), &stats)
                .unwrap();
        let alias = result.value.clone();
        assert_eq!(stats.live_allocations(), allocations);
        drop(result);
        assert_eq!(stats.live_allocations(), allocations);
        drop(alias);
        assert_eq!(stats.live_allocations(), 0);
        assert_eq!(stats.live_bytes(), 0);
    }
}
#[test]
fn malformed_collection_operations_are_rejected_before_calls_or_effects() {
    use yuz::ast::{Diagnostic, Span};
    use yuz::vm::{
        execute::{NativeDispatcher, Options, Value},
        ir::*,
    };
    struct Hook(usize);
    impl NativeDispatcher for Hook {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0 += 1;
            Ok(None)
        }
    }
    let original = execute(
        "func id(values List[int]) List[int]{return values;}func main(){const values=[1];std.io.println(id(values).len());values.push(2);values.clone();}",
    );
    let main = &original.functions[original.entry as usize];
    let list = main
        .registers
        .iter()
        .position(|t| matches!(t, ValueType::List { .. }))
        .unwrap() as u32;
    let unit = main
        .registers
        .iter()
        .position(|t| *t == ValueType::Unit)
        .unwrap() as u32;
    for op in [
        Op::List {
            dst: unit,
            values: vec![],
        },
        Op::Push {
            dst: unit,
            base: list,
            value: unit,
        },
        Op::Clone {
            dst: list,
            src: unit,
        },
        Op::Snapshot {
            dst: list,
            src: list,
        },
    ] {
        let mut module = original.clone();
        module.functions[original.entry as usize]
            .code
            .push(Instruction {
                op,
                span: Span::default(),
            });
        let mut hook = Hook(0);
        assert!(
            yuz::vm::execute::execute_with_native(&module, &Options::default(), &mut hook).is_err()
        );
        assert_eq!(hook.0, 0);
    }
}
