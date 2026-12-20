use yuz::{
    ast::{Diagnostic, Span},
    hir::CheckedProgram,
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::*,
    },
};
fn checked(source: &str) -> (CheckedProgram, Module) {
    let checked = yuz::compile_checked(source).unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    (checked, module)
}
fn differential(source: &str) -> Module {
    let (checked, module) = checked(source);
    let actual = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    module
}
#[test]
fn constructors_evaluate_source_order_but_fields_use_declaration_layout() {
    let module = differential(
        "struct Point{z int;a int;}func mark(x int)int{std.io.print(x);return x;}func main()Point{const p=Point{a:mark(1),z:mark(2)};std.io.println(p);return p;}",
    );
    assert!(
        module
            .functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::Struct { .. }))
    );
    assert_eq!(
        execute::execute(&module).unwrap().stdout,
        "12Point { a: 1, z: 2 }\n"
    );
}
#[test]
fn by_value_calls_and_nested_fields_copy_arrays_but_share_lists() {
    differential(
        "struct Inner{x int;array Array[int,2];list List[int];}struct Outer{inner Inner;}func change(value Outer)Outer{value.inner.x=7;value.inner.array[0]=8;value.inner.list[0]=9;return value;}func main(){var original=Outer{inner:Inner{x:1,array:Array[int,2]([2,3]),list:[4]}};var copy=change(original);assert_eq(original.inner.x,1);assert_eq(original.inner.array[0],2);assert_eq(original.inner.list[0],9);assert_eq(copy.inner.x,7);assert_eq(copy.inner.array[0],8);copy.inner.x+=1;assert_eq(copy.inner.x,8);std.io.println(original);std.io.println(copy);}",
    );
}
#[test]
fn nested_array_and_struct_receiver_projections_modify_the_original_backing() {
    let module = differential(
        "struct Cell{x int;}func main(){var grid=Array[Array[Cell,1],1]([Array[Cell,1]([Cell{x:1}])]);grid[0][0].x=4;const snapshot=grid;grid[0][0].x=5;assert_eq(snapshot[0][0].x,4);assert_eq(grid[0][0].x,5);std.io.println(grid);}",
    );
    assert!(
        module.functions[0]
            .code
            .iter()
            .filter(|i| matches!(i.op, Op::ProjectIndex { .. }))
            .count()
            >= 2
    );
}
#[test]
fn generic_structs_and_phantom_arguments_keep_nominal_identity() {
    let module = differential(
        "struct Box[T]{value T;list List[T];}struct Tag[T]{id int;}func identity[T](value T)T{return value;}func main(){const original Box[int8]=Box{value:7,list:[8]};const copy=identity(original);assert_eq(copy.value,int8(7));const narrow Tag[int8]=Tag{id:1};const wide Tag[int64]=Tag{id:1};assert_eq(narrow.id,wide.id);std.io.println(copy);}",
    );
    let tags: Vec<_> = module
        .functions
        .iter()
        .flat_map(|f| &f.registers)
        .filter_map(|t| match t {
            ValueType::Struct {
                name, arguments, ..
            } if name == "Tag" => Some(arguments.clone()),
            _ => None,
        })
        .collect();
    assert!(tags.iter().any(|a| a
        == &[ValueType::Int {
            bits: 8,
            signed: true
        }]));
    assert!(tags.iter().any(|a| a == &[ValueType::int()]));
}
#[test]
fn nullable_struct_reads_and_return_snapshots_keep_array_value_semantics() {
    differential(
        "struct Box{x int;array Array[int,1];}func build()Box{var value=Box{x:1,array:Array[int,1]([2])};defer{value.x=3;value.array[0]=4;}return value;}func main(){const value Box?=build();if value!=null{assert_eq(value.x,1);assert_eq(value.array[0],2);}const present=value??Box{x:0,array:Array[int,1]([0])};assert_eq(present.x,1);std.io.println(present);}",
    );
}
#[test]
fn views_keep_old_array_storage_after_a_struct_field_is_rebound() {
    differential(
        "struct Box{array Array[int,2];}func main(){var value=Box{array:Array[int,2]([1,2])};const view=value.array[:];value.array[0]=3;assert_eq(view[0],3);value.array=Array[int,2]([4,5]);assert_eq(view[0],3);assert_eq(value.array[0],4);std.io.println(view);}",
    );
}
#[test]
fn list_clone_deeply_clones_struct_managed_fields_and_iteration_copies_values() {
    differential(
        "struct Box{x int;list List[int];}func main(){const values=[Box{x:1,list:[2]}];const cloned=values.clone();cloned[0].x=3;cloned[0].list[0]=4;assert_eq(values[0].x,1);assert_eq(values[0].list[0],2);for item in values{item.x=9;item.list[0]=8;}assert_eq(values[0].x,1);assert_eq(values[0].list[0],8);std.io.println(cloned);}",
    );
}
#[test]
fn returned_struct_receipts_follow_last_owner_and_failures_run_cleanup() {
    let (_, module) = checked(
        "struct Box{text string;array Array[int,1];}func main()Box{return Box{text:\"owned\",array:Array[int,1]([1])};}",
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(stats.live_allocations(), 3);
    let alias = result.value.clone();
    let fields = alias.fields().unwrap();
    drop(result);
    assert_eq!(stats.live_allocations(), 3);
    drop(alias);
    assert_eq!(stats.live_allocations(), 2);
    drop(fields);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    struct Witness(Vec<i64>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0.push(args[0].as_int().unwrap());
            Ok(Some(Value::Unit))
        }
    }
    let (_, module) = checked(
        "struct Box{x int;}func mark(x int){}func main(){const value=Box{x:7};defer{mark(value.x);}assert(false);}",
    );
    let mut witness = Witness(vec![]);
    assert!(
        execute::execute_with_native_and_memory_stats(
            &module,
            &Options::default(),
            &mut witness,
            &stats
        )
        .unwrap_err()
        .message
        .contains("assertion failed")
    );
    assert_eq!(witness.0, vec![7]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn every_field_opcode_checks_dead_operands_layouts_and_roundtrips() {
    let (_, module) = checked(
        "struct Box{x int;array Array[int,1];}func main(){var value=Box{x:1,array:Array[int,1]([2])};value.x+=1;value.array[0]=3;assert_eq(value.x,2);}",
    );
    let decoded: Module = serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    execute::execute(&decoded).unwrap();
    assert_eq!(decoded.version, FORMAT_VERSION);
    let mut old = decoded.clone();
    old.version = 4;
    assert!(
        vm::verify::verify(&old)
            .unwrap_err()
            .message
            .contains("version")
    );
    for project in [false, true] {
        let mut broken = decoded.clone();
        let op = &mut broken.functions[0]
            .code
            .iter_mut()
            .find(|i| matches!(i.op, Op::Field { .. } | Op::ProjectField { .. }))
            .unwrap()
            .op;
        let (dst, base) = match *op {
            Op::Field { dst, base, .. } | Op::ProjectField { dst, base, .. } => (dst, base),
            _ => unreachable!(),
        };
        *op = if project {
            Op::ProjectField {
                dst,
                base,
                field: u32::MAX,
            }
        } else {
            Op::Field {
                dst,
                base,
                field: u32::MAX,
            }
        };
        assert!(
            vm::verify::verify(&broken)
                .unwrap_err()
                .message
                .contains("field index")
        );
    }
    let mut broken = decoded.clone();
    let mut found = false;
    for ty in &mut broken.functions[0].registers {
        if let ValueType::Struct { fields, .. } = ty {
            fields[0].name = "different".into();
            found = true;
            break;
        }
    }
    assert!(found);
    assert!(
        vm::verify::verify(&broken)
            .unwrap_err()
            .message
            .contains("inconsistent nominal struct layout")
    );
    let mut broken = decoded.clone();
    broken.functions[0].code.push(Instruction {
        op: Op::StoreField {
            base: u32::MAX,
            field: 0,
            value: 0,
        },
        span: Span::default(),
    });
    assert!(vm::verify::verify(&broken).is_err());
}
#[test]
fn recursive_layouts_execute_while_projected_receivers_use_places() {
    let source = "struct Node{children List[Node];}func main(){const node=Node{children:[]};}";
    let checked = yuz::compile_checked(source).unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    drop(actual);
    drop(reference);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));

    let module = differential(
        "struct Box{x int;func get()int{return this.x;}func add(n int)int{this.x+=n;return this.x;}}struct Outer{value Box;}func main(){var outer=Outer{value:Box{x:1}};assert_eq(outer.value.get(),1);assert_eq(outer.value.add(4),5);assert_eq(outer.value.x,5);std.io.println(outer.value);}",
    );
    assert!(
        module
            .functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::PlaceField { .. }))
    );
}

#[test]
fn safe_struct_field_chains_short_circuit_and_keep_nullable_payloads() {
    differential(
        "struct Inner{x int?;}struct Outer{inner Inner?;array Array[int,1];}func make()Outer?{std.io.print(1);return Outer{inner:Inner{x:7},array:Array[int,1]([8])};}func main(){const present=make();assert_eq(present?.inner?.x??0,7);const field=present?.array??Array[int,1]([0]);assert_eq(field[0],8);const missing Outer?=null;assert(missing?.inner?.x==null);const nullable=Inner{x:null};assert(nullable?.x==null);std.io.println(present?.inner?.x??0);}",
    );
    differential(
        "struct Message{message string;func message()string{return \"method\";}}func main(){var value=Message{message:\"field\"};value.message+=\"!\";const maybe Message?=value;assert_eq(maybe?.message??\"missing\",\"field!\");std.io.println(value);}",
    );
}
#[test]
fn nested_standard_error_message_writes_replace_only_the_selected_value() {
    differential(
        "struct Box{error Error;}struct Outer{box Box;}func main(){var original=Outer{box:Box{error:Error(\"old\")}};const copy=original;original.box.error.message+=\"!\";assert_eq(original.box.error.message,\"old!\");assert_eq(copy.box.error.message,\"old\");const maybe Outer?=original;assert_eq(maybe?.box?.error?.message??\"missing\",\"old!\");std.io.println(original);}",
    );
}
#[test]
fn projected_index_bounds_precede_rhs_and_diagnostics_skip_catch_but_run_defer() {
    struct Witness(Vec<&'static str>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            Ok(Some(
                match module.functions[function as usize].name.as_str() {
                    "index" => {
                        self.0.push("index");
                        Value::Int {
                            value: u64::MAX,
                            bits: 64,
                            signed: true,
                        }
                    }
                    "rhs" => {
                        self.0.push("rhs");
                        Value::Int {
                            value: 9,
                            bits: 64,
                            signed: true,
                        }
                    }
                    "cleanup" => {
                        self.0.push("cleanup");
                        Value::Unit
                    }
                    _ => panic!("unexpected dispatcher entry"),
                },
            ))
        }
    }
    let (_, module) = checked(
        "struct Cell{x int;}func index()int{return -1;}func rhs()int{return 9;}func cleanup(){}func main(){const values=[Cell{x:1}];defer{cleanup();}try{values[index()].x=rhs();}catch e{panic(\"must not catch diagnostic\");}}",
    );
    let stats = MemoryStats::default();
    let mut witness = Witness(vec![]);
    let error = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    assert!(error.message.contains("negative index"), "{error}");
    assert_eq!(witness.0, vec!["index", "cleanup"]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn small_explicit_heap_policy_refunds_failed_struct_work_after_cleanup() {
    struct Witness(Vec<i64>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0.push(args[0].as_int().unwrap());
            Ok(Some(Value::Unit))
        }
    }
    let source = format!(
        "struct Box{{x int;}}struct Text{{value string;}}func cleanup(x int){{}}func main(){{const held=Box{{x:7}};defer{{cleanup(held.x);}}const later=Text{{value:\"{}\"}};}}",
        "x".repeat(2048)
    );
    let (_, module) = checked(&source);
    let stats = MemoryStats::default();
    let mut witness = Witness(vec![]);
    let options = Options {
        limits: execute::ResourceLimits {
            heap_bytes: Some(1024),
            ..Default::default()
        },
        ..Default::default()
    };
    assert!(
        execute::execute_with_native_and_memory_stats(&module, &options, &mut witness, &stats)
            .unwrap_err()
            .message
            .contains("configured limit")
    );
    assert_eq!(witness.0, vec![7]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    assert!(stats.peak_live_bytes() <= 1024);
}
