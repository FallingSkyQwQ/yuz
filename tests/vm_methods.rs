//! Small checked-source method fixtures. No interpreter participates in VM calls.
use yuz::{
    ast::{Diagnostic, Item, Span},
    hir::{BindingMode, CheckedProgram},
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::*,
    },
};
fn lower(checked: &CheckedProgram) -> Module {
    let module = vm::lower::lower_checked(checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    module
}
fn parity(source: &str) -> Module {
    let checked = yuz::compile_checked(source).unwrap();
    let module = lower(&checked);
    let result = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(result.stdout, reference.stdout);
    assert_eq!(result.value.to_string(), reference.value.to_string());
    module
}
#[test]
fn stable_local_and_temporary_receivers_mutate_fields_without_value_copy() {
    let module = parity(
        "struct Box{x int;func get()int{return this.x;}func add(n int)int{this.x+=n;return this.x;}}func make()Box{std.io.print(1);return Box{x:2};}func main(){const value=Box{x:3};const copy=value;assert_eq(value.add(4),7);assert_eq(value.get(),7);assert_eq(copy.get(),3);assert_eq(make().add(5),7);std.io.println(value);}",
    );
    assert!(
        module
            .functions
            .iter()
            .any(|f| f.code.iter().any(|i| matches!(i.op, Op::Method)))
    );
    assert!(
        module
            .functions
            .iter()
            .any(|f| f.code.iter().any(|i| matches!(i.op, Op::MethodCall { .. })))
    );
}
#[test]
fn static_form_calls_use_explicit_receiver_and_preserve_argument_order() {
    let module = parity(
        "use Box as Alias;struct Box{x int;func add(a int,b int)int{this.x+=a+b;return this.x;}}func mark(n int)int{std.io.print(n);return n;}func main(){var value=Box{x:1};assert_eq(Alias.add(ref value,mark(2),mark(3)),6);assert_eq(value.x,6);std.io.println(value);}",
    );
    assert_eq!(
        execute::execute(&module).unwrap().stdout,
        "23Box { x: 6 }\n"
    );
}
#[test]
fn owner_generics_and_method_generics_specialize_by_checked_identity() {
    parity(
        "struct Box[T]{value T;func get()T{return this.value;}func replace(value T)T{const old=this.value;this.value=value;return old;}func keep[U](value U)U{return value;}}func main(){var narrow Box[int8]=Box{value:7};assert_eq(narrow.replace(8),int8(7));assert_eq(narrow.get(),int8(8));assert_eq(narrow.keep[int64](9),int64(9));assert_eq(Box.replace[int8](ref narrow,10),int8(8));var wide Box[int64]=Box{value:11};assert_eq(wide.get(),int64(11));assert_eq(wide.keep[int8](12),int8(12));std.io.println(narrow);}",
    );
}
#[test]
fn ordinary_arguments_copy_aggregates_and_this_return_snapshots_precede_defers() {
    parity(
        "struct Box{x int;array Array[int,1];func consume(other Box){other.x=7;other.array[0]=8;this.x=9;}func snapshot()Box{defer{this.x=10;}return this;}}func main(){const value=Box{x:1,array:Array[int,1]([2])};const argument=Box{x:3,array:Array[int,1]([4])};value.consume(argument);assert_eq(argument.x,3);assert_eq(argument.array[0],4);const snapshot=value.snapshot();assert_eq(snapshot.x,9);assert_eq(value.x,10);std.io.println(snapshot);}",
    );
}
#[test]
fn method_errors_run_cleanup_once_and_preserve_caller_receiver() {
    let source = "struct Box{x int;func fail()int throws{defer{this.x+=1;}throw Error(\"boom\");}}func main(){const value=Box{x:1};try{value.fail();}catch e{assert_eq(e.message,\"boom\");}assert_eq(value.x,2);std.io.println(value);}";
    let module = parity(source);
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn recursive_methods_remain_in_explicit_vm_activations() {
    struct Witness;
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            Err(Diagnostic::new(
                "must not dispatch managed receiver ABI",
                Span::default(),
            ))
        }
    }
    let checked = yuz::compile_checked(
        "struct Counter{x int;func count(n int)int{this.x+=1;if n==0{return 0;}return this.count(n-1)+1;}}func main()int{const counter=Counter{x:0};const result=counter.count(5);assert_eq(counter.x,6);return result;}",
    ).unwrap();
    let module = lower(&checked);
    let result = execute::execute_with_native(&module, &Options::default(), &mut Witness).unwrap();
    assert_eq!(result.value.as_int(), Some(5));
}
#[test]
fn receiverless_checked_static_declarations_use_ordinary_calls() {
    // The current parser supplies this for every in-struct declaration. This
    // fixture tests checked declaration lowering, NOT new static source syntax.
    let mut program = yuz::parser::parse(
        "struct Factory{func twice(value int)int{return value+value;}}func main()int{return Factory.twice(7);}",
    ).unwrap();
    for item in &mut program.items {
        if let Item::Impl(owner) = item {
            owner.methods[0].params.remove(0);
        }
    }
    let checked = yuz::check::checked(program).unwrap();
    let module = lower(&checked);
    assert_eq!(execute::execute(&module).unwrap().value.as_int(), Some(14));
    assert!(
        !module
            .functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::MethodCall { .. }))
    );
}
#[test]
fn checked_method_metadata_keeps_receiver_and_generic_bindings_separate() {
    let checked = yuz::compile_checked(
        "struct Box[T]{value T;func keep[U](value U)U{return value;}}func main(){const box Box[int8]=Box{value:1};box.keep[int64](2);}",
    ).unwrap();
    let call = checked.semantics().method_calls.values().next().unwrap();
    assert_eq!(call.owner_args, vec![yuz::ast::Type::named("int8")]);
    assert_eq!(call.method_args, vec![yuz::ast::Type::named("int64")]);
    let function = &checked.semantics().functions[&call.method];
    let receiver = &checked.semantics().bindings[function.params[0].0 as usize];
    assert_eq!(receiver.mode, BindingMode::Receiver);
    assert!(!receiver.mutable);
}
#[test]
fn method_abi_roundtrip_and_dead_malformed_calls_are_verified() {
    let checked = yuz::compile_checked(
        "struct Box{x int;func get()int{return this.x;}}func main()int{const value=Box{x:7};return value.get();}",
    ).unwrap();
    let module = lower(&checked);
    let decoded: Module = serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    assert_eq!(decoded.version, FORMAT_VERSION);
    execute::execute(&decoded).unwrap();
    let mut copied = decoded.clone();
    for instruction in &mut copied.functions[0].code {
        if let Op::MethodCall {
            dst,
            function,
            receiver,
            args,
        } = &instruction.op
        {
            let mut all = vec![*receiver];
            all.extend(args);
            instruction.op = Op::Call {
                dst: *dst,
                function: *function,
                args: all,
            };
            break;
        }
    }
    assert!(
        vm::verify::verify(&copied)
            .unwrap_err()
            .message
            .contains("ordinary call")
    );
    let mut rebind = decoded.clone();
    let callee = rebind
        .functions
        .iter_mut()
        .find(|f| f.params.first().is_some_and(|p| p.mutable))
        .unwrap();
    callee.code.push(Instruction {
        op: Op::Copy { dst: 0, src: 0 },
        span: Span::default(),
    });
    assert!(
        vm::verify::verify(&rebind)
            .unwrap_err()
            .message
            .contains("rebind this")
    );
    let mut missing = decoded.clone();
    let callee = missing
        .functions
        .iter_mut()
        .find(|f| f.params.first().is_some_and(|p| p.mutable))
        .unwrap();
    callee.code.retain(|i| !matches!(i.op, Op::Method));
    assert!(vm::verify::verify(&missing).is_err());
    let mut dead = decoded;
    dead.functions[0].code.push(Instruction {
        op: Op::MethodCall {
            dst: u32::MAX,
            function: u32::MAX,
            receiver: u32::MAX,
            args: vec![],
        },
        span: Span::default(),
    });
    assert!(vm::verify::verify(&dead).is_err());
}
#[test]
fn projected_receivers_and_nested_this_use_places_while_bound_methods_stay_explicit() {
    let source = "struct Box{x int;func get()int{return this.x;}}func main(){const box=Box{x:1};const get=box.get;get();}";
    let checked = yuz::compile_checked(source).unwrap();
    assert!(matches!(
        vm::lower::lower_checked(&checked, "main"),
        Err(LowerError::Unsupported(_))
    ));
    parity(
        "struct Box{x int;func get()int{return this.x;}}struct Outer{box Box;}func main(){const outer=Outer{box:Box{x:7}};assert_eq(outer.box.get(),7);std.io.println(outer.box.get());}",
    );
    parity(
        "struct Box{x int;func get()int{return this.x;}}func main(){const list=[Box{x:3}];assert_eq(list[0].get(),3);std.io.println(list[0].get());}",
    );
    parity(
        "struct Inner{x int;}struct Box{inner Inner;func set(){this.inner.x=2;}}func main(){var box=Box{inner:Inner{x:1}};box.set();assert_eq(box.inner.x,2);std.io.println(box.inner.x);}",
    );
    assert!(
        yuz::compile_checked("struct Box{x int;func bad(){this=Box{x:2};}}func main(){}").is_err()
    );
}
