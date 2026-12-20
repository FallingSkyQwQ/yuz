//! Small forced-VM fixtures. The reference evaluator is only a comparison
//! oracle, never an execution fallback or an implementation of an enum opcode.
use yuz::{
    ast::{Diagnostic, Program, Span},
    hir::{CheckedPattern, CheckedProgram},
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::*,
    },
};

fn checked(source: &str) -> (CheckedProgram, Module) {
    let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let module =
        vm::lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{e}\n{source}"));
    vm::verify::verify(&module).unwrap();
    (checked, module)
}
fn parity(source: &str) -> Module {
    let (checked, module) = checked(source);
    let actual = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    module
}

#[test]
fn zero_payload_values_and_exhaustive_returns_use_enum_opcodes() {
    let module = parity(
        "enum State{idle;run(int);}func choose(value State)int{switch value{case State.idle:return 0;case State.run(n):return n;}}func main()State{assert_eq(choose(State.run(7)),7);assert_eq(choose(State.idle),0);std.io.println(State.idle);return State.run(8);}",
    );
    let code: Vec<_> = module.functions.iter().flat_map(|f| &f.code).collect();
    assert!(code.iter().any(|i| matches!(i.op, Op::Enum { .. })));
    assert!(code.iter().any(|i| matches!(i.op, Op::EnumTag { .. })));
    assert!(code.iter().any(|i| matches!(i.op, Op::EnumPayload { .. })));
    assert_eq!(execute::execute(&module).unwrap().stdout, "idle\n");
}

#[test]
fn constructor_arguments_evaluate_once_in_source_order() {
    let module = parity(
        "enum Pair{pair(int,int);empty;}func mark(n int)int{std.io.print(n);return n;}func main()Pair{const pair=Pair.pair(mark(1),mark(2));std.io.println(pair);return pair;}",
    );
    assert_eq!(execute::execute(&module).unwrap().stdout, "12pair(1, 2)\n");
}

#[test]
fn scalar_payload_widths_and_unicode_survive_enum_copies() {
    parity(
        "enum Data{value(char,float32,uint8);empty;}func main(){const data=Data.value('猫',1.25,uint8(7));const copy=data;assert_eq(copy,data);switch copy{case Data.value(c,f,n):assert_eq(c,'猫');assert_eq(f,float32(1.25));assert_eq(n,uint8(7));case Data.empty:panic(\"wrong\");}std.io.println(copy);}",
    );
}

#[test]
fn nested_payload_patterns_preserve_first_match_and_shadowed_bindings() {
    parity(
        "enum Inner{some(int);none;}enum Outer{item(Inner,string,bool);empty;}func choose(value Outer)int{const n=99;switch value{case Outer.item(Inner.some(1),\"cat\",true):return 1;case Outer.item(Inner.some(n),\"cat\",true):return n;case Outer.item(Inner.some(n),text,flag):assert_eq(n,4);assert_eq(text,\"dog\");assert_eq(flag,false);return n;default:return n;}}func main(){assert_eq(choose(Outer.item(Inner.some(2),\"cat\",true)),2);assert_eq(choose(Outer.item(Inner.some(4),\"dog\",false)),4);assert_eq(choose(Outer.empty),99);}",
    );
}

#[test]
fn payload_integer_patterns_do_not_wrap_into_the_payload_width() {
    parity(
        "enum Number{value(int8);missing;}func choose(value Number)int{switch value{case Number.value(255):return 99;case Number.value(-1):return 1;case Number.value(n):return int(n);case Number.missing:return 0;}}func main(){assert_eq(choose(Number.value(-1)),1);assert_eq(choose(Number.value(7)),7);}",
    );
}

#[test]
fn generic_enum_instantiations_and_phantom_arguments_keep_nominal_layouts() {
    let module = parity(
        "enum Choice[T]{some(T);none;}enum Tag[T]{empty;}func identity[T](value T)T{return value;}func choose[T](value Choice[T],fallback T)T{switch value{case Choice.some(n):return n;case Choice.none:return fallback;}}func main(){const narrow=Choice.some[int8](7);const other=Choice.some[int64](7);const a Tag[int8]=Tag.empty;const b Tag[int64]=Tag.empty;assert_eq(choose(identity(narrow),int8(0)),int8(7));assert_eq(choose(Choice.none[int64](),9),9);std.io.println(other);std.io.println(a);std.io.println(b);}",
    );
    let arguments: Vec<_> = module
        .functions
        .iter()
        .flat_map(|f| &f.registers)
        .filter_map(|t| match t {
            ValueType::Enum {
                name, arguments, ..
            } if name == "Tag" => Some(arguments),
            _ => None,
        })
        .collect();
    assert!(arguments.iter().any(|a| a.as_slice()
        == &[ValueType::Int {
            bits: 8,
            signed: true
        }]));
    assert!(
        arguments
            .iter()
            .any(|a| a.as_slice() == &[ValueType::int()])
    );
}

#[test]
fn enum_payload_copies_structs_and_arrays_but_shares_list_storage() {
    parity(
        "struct Box{x int;array Array[int,1];list List[int];}enum Choice{some(Box);none;}func main(){var original=Box{x:1,array:Array[int,1]([2]),list:[3]};const choice=Choice.some(original);original.x=4;original.array[0]=5;switch choice{case Choice.some(value):assert_eq(value.x,1);assert_eq(value.array[0],2);value.x=7;value.array[0]=8;value.list[0]=9;case Choice.none:panic(\"wrong\");}switch choice{case Choice.some(value):assert_eq(value.x,1);assert_eq(value.array[0],2);assert_eq(value.list[0],9);case Choice.none:panic(\"wrong\");}assert_eq(original.x,4);assert_eq(original.array[0],5);assert_eq(original.list[0],9);std.io.println(choice);}",
    );
}

#[test]
fn collection_clone_and_iteration_copy_enum_payload_values() {
    parity(
        "enum Entry{value(Array[int,1],List[int]);empty;}func main(){const source=[Entry.value(Array[int,1]([1]),[2])];const clone=source.clone();switch clone[0]{case Entry.value(array,list):array[0]=7;list[0]=8;case Entry.empty:}switch source[0]{case Entry.value(array,list):assert_eq(array[0],1);assert_eq(list[0],2);case Entry.empty:}for entry in source{switch entry{case Entry.value(array,list):array[0]=9;list[0]=10;case Entry.empty:}}switch source[0]{case Entry.value(array,list):assert_eq(array[0],1);assert_eq(list[0],10);case Entry.empty:}std.io.println(clone);}",
    );
}

#[test]
fn nullable_enum_storage_and_struct_enum_fields_use_value_snapshots() {
    parity(
        "enum State{value(Array[int,1]);idle;}struct Holder{state State;}func make()State{var state=State.value(Array[int,1]([1]));defer{state=State.idle;}return state;}func main(){const state State?=make();const present=state??State.idle;if state!=null{assert_eq(state,present);}var holder=Holder{state:present};const copy=holder;holder.state=State.idle;assert_eq(copy.state,present);const list=[present];const got=list.get(0)??State.idle;assert_eq(got,present);const popped=list.pop()??State.idle;assert_eq(popped,present);std.io.println(holder);}",
    );
}

#[test]
fn arm_defers_loop_transfers_and_return_snapshots_follow_vm_cleanup() {
    let module = parity(
        "enum State{value(int);idle;}func choose()State{var result=State.value(3);switch result{case State.value(n):defer{std.io.print(n);result=State.idle;}return result;case State.idle:return result;}}func main(){for i in 0..3{switch State.value(i){case State.value(0):defer{std.io.print(0);}continue;case State.value(1):defer{std.io.print(1);}break;default:std.io.print(9);}}std.io.println(choose());}",
    );
    assert_eq!(execute::execute(&module).unwrap().stdout, "013value(3)\n");
}

#[test]
fn business_error_unwind_cleans_enum_payload_owners() {
    let source = "enum State{value(string);idle;}func fail()State throws{const held=State.value(\"owned\");defer{std.io.print(held);}throw Error(\"boom\");}func main(){try{const result=fail();std.io.print(result);}catch e{std.io.print(e.message);}}";
    let module = parity(source);
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(result.stdout, "value(owned)boom");
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn returned_enum_receipts_follow_last_owner_and_inspection_handles() {
    let (_, module) = checked(
        "enum State{value(string,Array[int,1]);idle;}func main()State{return State.value(\"owned\",Array[int,1]([1]));}",
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(stats.live_allocations(), 3);
    let alias = result.value.clone();
    let (tag, payload) = alias.variant().unwrap();
    assert_eq!(tag, 0);
    drop(result);
    assert_eq!(stats.live_allocations(), 3);
    drop(alias);
    assert_eq!(stats.live_allocations(), 2);
    drop(payload);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn enum_functions_stay_on_managed_abi_and_never_replay_through_dispatcher() {
    struct Witness(Vec<String>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0
                .push(module.functions[function as usize].name.clone());
            Err(Diagnostic::new(
                "must not dispatch enum ABI",
                Span::default(),
            ))
        }
    }
    let (_, module) = checked(
        "enum State{value(int);idle;}func make()State{return State.value(7);}func consume(value State)int{switch value{case State.value(n):return n;case State.idle:return 0;}}func main()int{return consume(make());}",
    );
    let mut witness = Witness(vec![]);
    let result = execute::execute_with_native(&module, &Options::default(), &mut witness).unwrap();
    assert_eq!(result.value.as_int(), Some(7));
    assert!(witness.0.is_empty());
    // The LLVM dispatcher advertises the native aggregate ABI separately;
    // legacy/trusted custom dispatchers still never receive managed enum calls.
    assert!(
        !yuz::jit::emit(&module).unwrap().functions.is_empty(),
        "native enum functions are emitted for dispatchers that opt into aggregate ABI"
    );
}

#[test]
fn malformed_enum_layouts_and_dead_opcode_operands_are_rejected() {
    let (_, module) = checked(
        "enum State{value(int);idle;}func main()int{const state=State.value(7);switch state{case State.value(n):return n;case State.idle:return 0;}}",
    );
    let decoded: Module = serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    assert_eq!(decoded.version, FORMAT_VERSION);
    execute::execute(&decoded).unwrap();
    let mut old = decoded.clone();
    old.version = 4;
    assert!(
        vm::verify::verify(&old)
            .unwrap_err()
            .message
            .contains("version")
    );
    let mut broken = decoded.clone();
    for ty in &mut broken.functions[0].registers {
        if let ValueType::Enum { variants, .. } = ty {
            variants[0].name = "different".into();
            break;
        }
    }
    assert!(
        vm::verify::verify(&broken)
            .unwrap_err()
            .message
            .contains("inconsistent nominal enum layout")
    );
    for op in [
        Op::Enum {
            dst: u32::MAX,
            tag: 0,
            values: vec![],
        },
        Op::EnumTag {
            dst: u32::MAX,
            src: u32::MAX,
        },
        Op::EnumPayload {
            dst: u32::MAX,
            src: u32::MAX,
            tag: 0,
            index: 0,
        },
    ] {
        let mut broken = decoded.clone();
        broken.functions[0].code.push(Instruction {
            op,
            span: Span::default(),
        });
        assert!(vm::verify::verify(&broken).is_err());
    }
    for payload in [false, true] {
        let mut broken = decoded.clone();
        for instruction in &mut broken.functions[0].code {
            match &mut instruction.op {
                Op::Enum { tag, .. } if !payload => {
                    *tag = u32::MAX;
                    break;
                }
                Op::EnumPayload { index, .. } if payload => {
                    *index = u32::MAX;
                    break;
                }
                _ => {}
            }
        }
        assert!(vm::verify::verify(&broken).is_err());
    }
}

#[test]
fn payload_tag_mismatch_is_a_diagnostic_not_a_business_error() {
    struct Witness(Vec<String>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0
                .push(module.functions[function as usize].name.clone());
            Ok(Some(Value::Unit))
        }
    }
    let (_, mut module) = checked(
        "enum State{first(int);second(int);}func cleanup(){}func caught(){}func main(){defer{cleanup();}try{switch State.first(7){case State.first(n):std.io.print(n);case State.second(n):std.io.print(n);}}catch e{caught();}}",
    );
    for instruction in &mut module.functions[0].code {
        if let Op::EnumPayload { tag, .. } = &mut instruction.op {
            *tag = 1;
            break;
        }
    }
    vm::verify::verify(&module).unwrap();
    let stats = MemoryStats::default();
    let mut witness = Witness(vec![]);
    let error = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    assert!(
        error.message.contains("enum payload tag mismatch"),
        "{error}"
    );
    assert_eq!(witness.0, vec!["cleanup"]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn patterns_resolve_owners_and_each_arm_binding_identity_in_checked_hir() {
    let (checked, _) = checked(
        "enum State{value(int);idle;}func main(){const n=99;switch State.value(7){case State.value(n):assert_eq(n,7);case State.idle:}switch State.value(8){case State.value(n):assert_eq(n,8);default:}assert_eq(n,99);}",
    );
    let owner = checked.semantics().type_symbol("State").unwrap();
    let mut ids = Vec::new();
    for pattern in checked.semantics().match_arm_patterns.values() {
        if let CheckedPattern::Variant {
            owner: actual,
            tag: 0,
            payload,
        } = pattern
        {
            assert_eq!(*actual, owner);
            if let [CheckedPattern::Binding(id)] = payload.as_slice() {
                ids.push(*id);
            }
        }
    }
    assert_eq!(ids.len(), 2);
    assert_ne!(ids[0], ids[1]);
    for id in ids {
        assert_eq!(checked.semantics().bindings[id.0 as usize].name, "n");
    }
    for source in [
        "enum A{value(int);}enum B{value(int);}func main(){switch A.value(1){case B.value(n):}}",
        "enum Pair{value(int,int);}func main(){switch Pair.value(1,2){case Pair.value(n,n):}}",
    ] {
        assert!(yuz::compile_checked(source).is_err(), "{source}");
    }
}

#[test]
fn enum_aliases_and_local_type_name_shadows_resolve_without_backend_inference() {
    parity(
        "use State as Alias;enum State{value(int);idle;}struct Box{idle int;}func main(){const state=Alias.value(7);switch state{case Alias.value(n):assert_eq(n,7);case Alias.idle:}const empty=Alias.idle;assert_eq(empty,State.idle);const State=Box{idle:9};assert_eq(State.idle,9);assert_eq(Alias.idle,empty);}",
    );
}

#[test]
fn flattened_module_enum_names_keep_nominal_owner_and_constructor_resolution() {
    fn qualify(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::String(s) if s == "State" => *s = "models::State".into(),
            serde_json::Value::Array(values) => values.iter_mut().for_each(qualify),
            serde_json::Value::Object(values) => values.values_mut().for_each(qualify),
            _ => {}
        }
    }
    let program = yuz::parser::parse(
        "enum State{value(int);idle;}func choose(value State)int{switch value{case State.value(n):return n;case State.idle:return 0;}}func main()int{return choose(State.value(7));}",
    ).unwrap();
    let mut serialized = serde_json::to_value(program).unwrap();
    qualify(&mut serialized);
    let program: Program = serde_json::from_value(serialized).unwrap();
    let checked = yuz::check::checked(program).unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    assert_eq!(execute::execute(&module).unwrap().value.as_int(), Some(7));
    assert_eq!(
        yuz::runtime::execute(checked.program())
            .unwrap()
            .value
            .as_int(),
        Some(7)
    );
}

#[test]
fn recursive_enum_and_cross_aggregate_layouts_execute() {
    for source in [
        "enum Node{children(List[Node]);empty;}func main(){const node=Node.empty;}",
        "enum Node{child(Box);empty;}struct Box{node Node;}func main(){const node=Node.empty;}",
    ] {
        parity(source);
    }
}
