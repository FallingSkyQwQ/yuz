use yuz::{
    ast::{Item, Type},
    compile, parser, runtime,
};

fn run(source: &str) {
    let program = compile(source).unwrap_or_else(|e| panic!("compile: {e:?}\n{source}"));
    runtime::execute(&program).unwrap_or_else(|e| panic!("runtime: {e}\n{source}"));
}
fn reject(source: &str, needle: &str) {
    let error = compile(source).unwrap_err();
    assert!(
        error.message.contains(needle),
        "wanted {needle}, got {error}\n{source}"
    );
}
fn runtime_reject(source: &str, needle: &str) {
    let program = parser::parse(source).unwrap();
    let error = runtime::execute(&program).unwrap_err();
    assert!(
        error.message.contains(needle),
        "wanted {needle}, got {error}\n{source}"
    );
}

#[test]
fn explicit_function_types_keep_ref_return_effect_and_nested_shapes() {
    let program = parser::parse("func signature(cb func(int, ref int) int throws, nested func(func(int) int) func(int) int, xs List[func(int) int], maybe (func(int) int)?, array Array[func(int) int,2], view View[func(int) int]) {}").unwrap();
    let Item::Function(function) = &program.items[0] else {
        panic!()
    };
    let Type::Function(cb) = &function.params[0].ty else {
        panic!()
    };
    assert_eq!(cb.params.len(), 2);
    assert!(!cb.params[0].mutable);
    assert!(cb.params[1].mutable);
    assert_eq!(*cb.return_type, Type::named("int"));
    assert!(cb.throws);
    let Type::Function(nested) = &function.params[1].ty else {
        panic!()
    };
    assert!(matches!(nested.params[0].ty, Type::Function(_)));
    assert!(matches!(*nested.return_type, Type::Function(_)));
    assert!(
        matches!(&function.params[3].ty, Type::Nullable(t) if matches!(**t, Type::Function(_)))
    );
    yuz::check::check(&program).unwrap();
    let serialized = serde_json::to_string(&program).unwrap();
    assert!(!serialized.contains("__closure"));
    assert_eq!(program, serde_json::from_str(&serialized).unwrap());
    assert!(parser::parse("func f(x func(int) -> int){}").is_err());
}

#[test]
fn named_functions_and_anonymous_functions_share_callable_types() {
    run(r#"
        func add(x int) int {return x+1;}
        func apply(f func(int) int, x int) int {return f(x);}
        func choose() func(int) int {return add;}
        func main() {
            var f func(int) int=add;assert_eq(f(2),3);assert_eq(f,add);
            f=func(x) {return x+2;};assert_eq(apply(f,2),4);
            assert_eq(apply(add,3),4);assert_eq(apply(func(x){return x+3;},4),7);
            assert_eq(choose()(5),6);
            const inferred=add;assert_eq(inferred(8),9);
        }
    "#);
}

#[test]
fn collections_accept_named_callbacks_and_function_elements() {
    run(r#"
        func twice(x int) int {return x*2;}
        func positive(x int) bool {return x>0;}
        func main() {
            const xs=[-1,2,3];assert_eq(xs.map(twice),[-2,4,6]);
            assert_eq(xs.filter(positive),[2,3]);
            const callbacks List[func(int) int]=[twice,func(x){return x+1;}];
            assert_eq(callbacks[0](4),8);assert_eq(callbacks[1](4),5);
            const array=Array[func(int) int,2]([twice,twice]);assert_eq(array[1](3),6);
            const view View[func(int) int]=callbacks;assert_eq(view[0](2),4);
        }
    "#);
}

#[test]
fn generic_named_values_are_statically_instantiated_from_context() {
    run(r#"
        func identity[T](x T) T {var copy T=x;return copy;}
        func apply[T](f func(T) T, x T) T {return f(x);}
        func chosen() func(int8) int8 {return identity;}
        func main() {
            var f func(int8) int8=identity;assert_eq(f(7),int8(7));
            assert_eq(chosen()(8),int8(8));
            assert_eq(apply(identity,9),9);
            const callbacks List[func(int8) int8]=[identity];assert_eq(callbacks[0](6),int8(6));
            assert_eq([1,2].map(identity),[1,2]);
            var nullable func(int) int?=identity;assert_eq(nullable(3),3);
        }
    "#);
    reject(
        "func id[T](x T) T{return x;}func main(){const f=id;}",
        "function type context",
    );
    reject(
        "func id[T,U](x T) T{return x;}func main(){const f func(int) int=id;}",
        "cannot infer generic parameter",
    );
    reject(
        "func id[T](x T) T{return x;}func main(){const f func(int) string=id;}",
        "expected",
    );
    reject(
        "func id[T](x T) T{return x;}func main(){const f func(int8) int8=id;f(128);}",
        "does not fit",
    );
}

#[test]
fn generic_bounds_are_checked_for_named_function_values() {
    run(
        "interface Label{func text() string;}struct S impl Label{func text() string{return \"ok\";}}func id[T Label](x T) T{return x;}func main(){const f func(S) S=id;assert_eq(f(S{}).text(),\"ok\");}",
    );
    reject(
        "interface Label{}func id[T Label](x T) T{return x;}func main(){const f func(int) int=id;}",
        "does not implement",
    );
}

#[test]
fn method_function_values_use_the_same_types() {
    run(r#"
        struct Counter {value int;
            func add(x int) int {this.value+=x;return this.value;}
            func id[T](x T) T {return x;}
        }
        func apply(f func(int) int) int {return f(2);}
        func main() {
            var c=Counter{value:1};const bound func(int) int=c.add;
            assert_eq(apply(bound),3);assert_eq(c.value,3);
            const unbound func(ref Counter,int) int=Counter.add;
            assert_eq(unbound(ref c,4),7);
            const generic func(int8) int8=c.id;assert_eq(generic(9),int8(9));
        }
    "#);
}

#[test]
fn callable_struct_fields_do_not_fall_back_to_methods() {
    run(
        "struct Box{f func(int) int;}func plus(x int) int{return x+1;}func main(){const b=Box{f:plus};assert_eq(b.f(3),4);const f=b.f;assert_eq(f(4),5);}",
    );
    reject(
        "struct S{f int;}func f(x int) int{return x;}func main(){const s=S{f:1};s.f(2);}",
        "not callable",
    );
}

#[test]
fn lexical_locals_parameters_and_blocks_shadow_globals() {
    run(r#"
        func f(x int) int {return x+100;}
        func call(f func(int) int) int {return f(3);}
        func main() {
            assert_eq(f(1),101);
            {const f=func(x int) int {return x+1;};assert_eq(f(2),3);}
            assert_eq(f(2),102);assert_eq(call(func(x int){return x*2;}),6);
            const f=f;assert_eq(f(4),104);
        }
    "#);
    for source in [
        "func f(){}func main(){const f=1;f();}",
        "func f(){}func call(f int){f();}",
        "use std.math.abs as f;func main(){const f=1;f(2);}",
        "func int(x int) int{return x;}func main(){const int=0;int(1);}",
    ] {
        reject(source, "not callable");
    }
    runtime_reject("func f(){}func main(){const f=1;f();}", "non-function");
}

#[test]
fn module_aliases_and_imported_signature_types_respect_lexical_shadowing() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/callables")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("model.yuz"),"export struct S{x int;}export func id[T](x T) T{return x;}export func value(x int) int{return x+1;}").unwrap();
    let source = "use app.model.id;use app.model.value as f;use app.model.S;func call(f func(int) int) int{return f(2);}func main(){const typed func(S) S=id;assert_eq(typed(S{x:3}).x,3);const saved func(int) int=f;assert_eq(saved(4),5);{const f=func(x int){return x+2;};assert_eq(f(3),5);}assert_eq(f(1),2);assert_eq(call(saved),3);}";
    let program = yuz::modules::load(source, "main.yuz", &root, "app").unwrap();
    yuz::check::check(&program).unwrap();
    runtime::execute(&program).unwrap();
    let source = "use app.model.value as f;func main(){const f=1;f(2);}";
    let program = yuz::modules::load(source, "main.yuz", &root, "app").unwrap();
    assert!(
        yuz::check::check(&program)
            .unwrap_err()
            .message
            .contains("not callable")
    );
}

#[test]
fn ref_mode_and_storage_invariance_hold_for_every_callable() {
    run(r#"
        func inc(ref x int) {x+=1;}
        func apply(f func(ref int),ref x int) {f(ref x);}
        func make() func(ref int) {return inc;}
        func main(){var x=1;const f func(ref int)=inc;f(ref x);apply(f,ref x);
            const anon func(ref int)=func(ref n int){n+=1;};anon(ref x);make()(ref x);assert_eq(x,5);}
    "#);
    for source in [
        "func inc(ref x int){}func main(){inc(1);}",
        "func inc(ref x int){}func main(){const f func(ref int)=inc;f(1);}",
        "func inc(ref x int){}func main(){const f=inc;const x=1;f(ref x);}",
        "func inc(ref x int){}func main(){const f func(ref int)=inc;var x int?=1;if x!=null{f(ref x);}}",
        "func inc(ref x int){}func main(){const f func(ref int)=inc;var x int8=1;f(ref x);}",
        "func inc(ref x int){}func main(){const f=inc;f(ref (1+2));}",
        "func id(x int) int{return x;}func main(){const f=id;var x=1;f(ref x);}",
        "func main(){const f=func(ref x int){x+=1;};f(1);}",
        "func main(){const f=func(x int){return x;};var x=1;f(ref x);}",
        "func inc(ref x int){}func main(){const f func(int)=inc;}",
        "func main(){const f func(ref int)=func(x int){};}",
        "func inc(ref x int){}func main(){[1].map(inc);}",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
    runtime_reject(
        "func inc(ref x int){}func main(){const f func(ref int)=inc;f(1);}",
        "explicit ref",
    );
    runtime_reject(
        "func inc(ref x int){}func main(){const f func(ref int)=inc;const x=1;f(ref x);}",
        "const",
    );
}

#[test]
fn callable_parameters_are_invariant_but_returns_are_nullable_covariant() {
    run(
        "func id(x int) int{return x;}func main(){const f func(int) int?=id;assert_eq(f(2),2);const nullable func(int) int?=func(x int) int{return x;};assert_eq(nullable(3),3);}",
    );
    for source in [
        "func id(x int?) int{return x??0;}func main(){const f func(int) int=id;}",
        "func id(x int) int{return x;}func main(){const f func(int?) int=id;}",
        "func id(x int) int?{return x;}func main(){const f func(int) int=id;}",
        "func main(){const f func(int) int=func(x int?) int{return x??0;};}",
        "func main(){const f func(int?) int=func(x int) int{return x;};}",
        "func first(x View[int]){}func main(){const f func(List[int])=first;}",
    ] {
        reject(source, "expected");
    }
}

#[test]
fn nullable_callable_values_need_non_null_refinement() {
    run(
        "func id(x int) int{return x;}func main(){var f (func(int) int)?=null;f=id;if f!=null{assert_eq(f(2),2);}const g (func(int) int)?=id;if g!=null{assert_eq(g(3),3);}assert_eq((g??id)(4),4);}",
    );
    reject(
        "func main(){const f (func(int) int)?=null;f(1);}",
        "not callable",
    );
}

#[test]
fn throws_effect_compatibility_and_calls_are_strict() {
    run(r#"
        func plain(x int) int{return x;}
        func fail(x int) int throws {if x<0{throw Error("bad");}return x;}
        func useCallback(f func(int) int throws) int throws {return try f(2);}
        func main(){const f func(int) int throws=plain;const g func(int) int throws=fail;
            try{assert_eq(f(2),2);assert_eq(g(3),3);assert_eq(useCallback(plain),2);g(-1);}catch e {assert_eq(e.message(),"bad");}}
    "#);
    reject(
        "func fail(x int) int throws{return x;}func main(){const f func(int) int=fail;}",
        "expected",
    );
    reject(
        "func plain(x int) int{return x;}func main(){const f func(int) int throws=plain;f(2);}",
        "try",
    );
    reject(
        "func fail(x int) int throws{return x;}func main(){[1].map(fail);}",
        "try",
    );
    reject(
        "func main(){const f func(int) int=func(x int){throw Error(\"bad\");return x;};}",
        "expected",
    );
    run(
        "func main(){const f func(int) int throws=func(x){if x<0{throw Error(\"bad\");}return x;};try{assert_eq(f(2),2);}catch e{}} ",
    );
}

#[test]
fn weak_only_targets_anonymous_closures_not_named_instances() {
    run(r#"
        func main(){const c func(int) int=func(x){return x+1;};const alias func(int) int=c;
            const w Weak[func(int) int]=weak(c);assert_eq(w,weak(alias));
            const f=w.get();if f!=null{assert_eq(f(2),3);}
            var n=1;const shared func() int=()=>n;n=4;assert_eq(shared(),4);
            const snapshot=1;const copied func() int=()=>snapshot;assert_eq(copied(),1);}
    "#);
    reject(
        "func id(x int) int{return x;}func main(){const w=weak(id);}",
        "anonymous",
    );
    reject(
        "func id[T](x T) T{return x;}func main(){const f func(int) int=id;const w=weak(f);}",
        "anonymous",
    );
    runtime_reject(
        "func id[T](x T) T{return x;}func main(){const f func(int) int=id;const w=weak(f);}",
        "weak requires",
    );
    runtime_reject(
        "func f(ref x int) func() int {return ()=>x;}func main(){var x=1;f(ref x);}",
        "views must not escape",
    );
}

#[test]
fn specialized_named_instances_are_not_anonymous_runtime_values() {
    let program =
        compile("func id[T](x T) T{return x;}func main() func(int8) int8{return id;}").unwrap();
    assert!(matches!(
        runtime::execute(&program).unwrap().value,
        runtime::Value::FunctionInstance(_)
    ));
}

#[test]
fn higher_order_returns_keep_specialization_and_shared_capture_semantics() {
    run(r#"
        func identity[T](x T) T {var value T=x;return value;}
        func factory[T](x T) func(T) T {return identity;}
        func relay[T](f func(T) T) func(T) T {return f;}
        func counter() func() int {var n=1;return func(){n+=1;return n;};}
        func main(){const f=factory(int8(3));assert_eq(f(4),int8(4));
            const g=relay[int8](identity);assert_eq(g(5),int8(5));
            const c=counter();const alias=c;assert_eq(c(),2);assert_eq(alias(),3);}
    "#);
}

#[test]
fn generic_callable_ref_storage_uses_declared_signature_not_narrower_value() {
    run(r#"
        func id(x int) int {return x;}
        func keep[T](ref x T) T {return x;}
        func main(){var f func(int) int? throws=id;
            const g=keep(ref f);try{assert_eq(g(3),3);}catch e{}}
    "#);
    reject(
        "func take(ref f func(int) int){}func id(x int) int{return x;}func main(){var f func(int) int throws=id;take(ref f);}",
        "storage type must match exactly",
    );
}

#[test]
fn weak_typed_closure_aliases_preserve_identity_under_return_covariance() {
    run(r#"
        func main(){const c func(int) int=func(x int) int{return x;};
            const alias func(int) int?=c;
            const w Weak[func(int) int?]=weak(alias);
            assert_eq(w,weak(alias));const f=w.get();if f!=null{assert_eq(f(3),3);}}
    "#);
    reject(
        "struct S{func get() int{return 1;}}func main(){const s=S{};const w=weak(s.get);}",
        "anonymous",
    );
}

#[test]
fn generic_method_values_can_use_other_call_arguments_as_context() {
    run(r#"
        struct Box[T]{value T;func id[U](x U) U{return x;}}
        func apply[T](f func(T) T,x T) T{return f(x);}
        func main(){const box=Box{value:1};assert_eq(apply(box.id,int8(2)),int8(2));
            const unbound func(ref Box[int],int8) int8=Box.id;
            var b=Box{value:3};assert_eq(unbound(ref b,4),int8(4));}
    "#);
}

#[test]
fn null_coalescing_and_equality_keep_generic_callable_context() {
    run(
        "func id[T](value T) T{return value;}func main(){const f func(int8) int8=id;assert(f==id);var missing (func(int8) int8)?=null;const selected=missing??id;assert_eq(selected(127)+1,int8(-128));const w Weak[func(int8) int8]=weak(func(value int8) int8{return value;});const fallback=w.get()??id;assert_eq(fallback(127)+1,int8(-128));}",
    );
}
