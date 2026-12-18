use yuz::{compile, runtime};

fn accept(source: &str) {
    compile(source).unwrap_or_else(|e| panic!("compile: {e}\n{source}"));
}
fn run(source: &str) {
    let program = compile(source).unwrap_or_else(|e| panic!("compile: {e}\n{source}"));
    runtime::execute(&program).unwrap_or_else(|e| panic!("runtime: {e}\n{source}"));
}
fn reject(source: &str, needle: &str) {
    let error = compile(source).unwrap_err();
    assert!(
        error.message.contains(needle),
        "expected {needle}, got {error}\n{source}"
    );
}

#[test]
fn duplicate_generic_parameters_are_rejected_in_every_declaration() {
    for source in [
        "func f[T,T](x T) T{return x;}",
        "struct S[T,T]{value T;}",
        "enum E[T,T]{value(T);}",
        "interface I[T,T]{func value() T;}",
        "struct S[T]{value T;func get[T]() T{return this.value;}}",
        "struct S{func echo[T,T](x T) T{return x;}}",
        "interface I[T]{func echo[T](x T) T;}",
    ] {
        reject(source, "duplicate generic parameter");
    }
    run("func id[T](x T) T{return x;}func main(){assert_eq(id(7),7);}");
}

#[test]
fn bounds_must_name_known_fully_instantiated_interfaces() {
    for bound in [
        "Missing",
        "int",
        "List[int]",
        "S",
        "P?",
        "Tag",
        "Tag[int,string]",
        "Tag[_]",
    ] {
        let source = format!(
            "interface P{{}}interface Tag[T]{{}}struct S{{}}func consume[T {bound}](value T){{}}"
        );
        assert!(compile(&source).is_err(), "{source}");
    }
    for source in [
        "struct S[T Missing]{value T;}",
        "enum E[T int]{value(T);}",
        "interface I[T Missing]{}",
        "struct S{func consume[T int](x T){}}",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
    run(
        "interface P{func text() string;}struct S impl P{func text() string{return \"ok\";}}func consume[T P](x T) string{return x.text();}func main(){assert_eq(consume(S{}),\"ok\");}",
    );
}

#[test]
fn explicit_type_arguments_are_validated_and_must_be_complete() {
    let prefix = "struct Box[T]{value T;}interface Tag[T]{}func id[T](value T) T{return value;}";
    for ty in [
        "Missing",
        "Box",
        "Box[int,string]",
        "List",
        "Tag",
        "_",
        "List[_]",
    ] {
        let source = format!("{prefix}func main(){{id[{ty}](1);}}");
        assert!(compile(&source).is_err(), "{source}");
    }
    reject(
        "func id[T](x T) T{return x;}func main(){id[int,string](1);}",
        "number of generic arguments",
    );
    reject(
        "func f(x int){}func main(){f[int](1);}",
        "number of generic arguments",
    );
    run(
        "func id[T](x T) T{return x;}func main(){assert_eq(id[int](7),7);assert_eq(id[List[int]]([1])[0],1);}",
    );
}

#[test]
fn generic_function_inference_must_resolve_every_parameter() {
    for source in [
        "func missing[T](){}func main(){missing();}",
        "func extra[T,U](x T) T{return x;}func main(){extra(1);}",
        "func id[T](x T) T{return x;}func main(){id(null);}",
        "func id[T](x T) T{return x;}func main(){id(panic(\"stop\"));}",
    ] {
        reject(source, "cannot infer generic parameter");
    }
    run(
        "func missing[T](){}func pair[T,U](x T,y U) U{return y;}func main(){missing[int]();assert_eq(pair(1,\"ok\"),\"ok\");}",
    );
    reject(
        "func pair[T](x T,y T){}func main(){pair(1,\"bad\");}",
        "expected",
    );
}

#[test]
fn generic_structs_infer_fields_and_declared_context_and_methods() {
    run(r#"
        struct Box[T] {value T;func get() T {return this.value;}func set(value T){this.value=value;}}
        func main() {
            var b Box[int]=Box{value:1};var n int=b.get();assert_eq(n,1);
            b.set(7);assert_eq(b.get(),7);
            const inferred=Box{value:"ok"};assert_eq(inferred.get(),"ok");
            const nested=Box{value:Box{value:9}};assert_eq(nested.get().get(),9);
        }
    "#);
    reject(
        "struct Box[T]{value T;}func main(){var b Box[int]=Box{value:\"bad\"};}",
        "expected",
    );
    reject(
        "struct Box[T]{value T;func get() T{return this.value;}}func main(){const b=Box{value:1};var n string=b.get();}",
        "expected",
    );
}

#[test]
fn phantom_struct_parameters_require_context_or_other_field_evidence() {
    accept("struct Phantom[T]{}func main(){const p Phantom[int]=Phantom{};}");
    reject(
        "struct Phantom[T]{}func main(){const p=Phantom{};}",
        "cannot infer generic parameter",
    );
    reject(
        "struct Pair[T,U]{value T;}func main(){const p=Pair{value:1};}",
        "cannot infer generic parameter",
    );
    reject(
        "struct Pair[T]{first T;second T;}func main(){const p=Pair{first:1,second:\"bad\"};}",
        "expected",
    );
}

#[test]
fn struct_context_keeps_empty_list_element_types_known() {
    run(
        "struct Box[T]{value T;func get() T{return this.value;}}func main(){const b Box[List[int]]=Box{value:[]};assert_eq(b.get().len(),0);}",
    );
    reject(
        "struct Box[T]{value T;}func main(){const b=Box{value:[]};}",
        "empty collection literal",
    );
    accept("struct Box[T]{value T;}func main(){const b Box[int?]=Box{value:null};}");
}

#[test]
fn method_bodies_install_owner_and_method_generics_and_bounds() {
    run(r#"
        interface P {func text() string;}
        struct Item impl P {func text() string{return "item";}}
        struct Box[T P] {
            value T;
            func owner() string {return this.value.text();}
            func echo[U P](other U) U {const owned T=this.value;owned.text();other.text();return other;}
        }
        func main(){const b=Box{value:Item{}};assert_eq(b.owner(),"item");assert_eq(b.echo(Item{}).text(),"item");}
    "#);
    reject(
        "struct Box[T]{value T;func echo[U](other U) T{return other;}}",
        "expected",
    );
    reject(
        "struct Box[T]{value T;func set(value T){this.value=value;}}func main(){const b=Box{value:1};b.set(\"bad\");}",
        "expected",
    );
}

#[test]
fn explicit_method_arguments_are_checked_after_owner_specialization() {
    accept(
        "struct Box[T]{value T;func echo[U](other U) U{return other;}}func main(){const b=Box{value:1};const s string=b.echo[string](\"ok\");}",
    );
    reject(
        "struct Box[T]{value T;func echo[U](other U) U{return other;}}func main(){const b=Box{value:1};b.echo[string](1);}",
        "expected",
    );
    reject(
        "struct Box[T]{value T;func echo[U](other U) U{return other;}}func main(){const b=Box{value:1};b.echo[int,string](1);}",
        "number of generic arguments",
    );
    run("struct S{func echo[T](x T) T{return x;}}func main(){assert_eq(S{}.echo[int](7),7);}");
}

#[test]
fn instantiated_struct_bounds_are_enforced_in_annotations_and_constructors() {
    let prefix = "interface P{}struct Good impl P{}struct Bad{}struct Box[T P]{value T;func get() T{return this.value;} }";
    run(&format!(
        "{prefix}func main(){{const b=Box{{value:Good{{}}}};b.get();}}"
    ));
    reject(
        &format!("{prefix}func main(){{const b=Box{{value:Bad{{}}}};}}"),
        "does not implement",
    );
    reject(
        &format!("{prefix}func f(value Box[int]){{}}"),
        "does not implement",
    );
}

#[test]
fn generic_interface_instances_are_used_for_checking_and_dispatch() {
    run(r#"
        interface Tag[T] {func value() T;}
        struct Number impl Tag[int] {func value() int{return 7;}}
        func read(value Tag[int]) int{return value.value();}
        func relay(value Tag[int]) int{return read(value);}
        func main(){const value Tag[int]=Number{};assert_eq(relay(value),7);}
    "#);
    reject(
        "interface Tag[T]{func value() T;}struct Text impl Tag[string]{func value() string{return \"s\";}}func take(value Tag[int]){}func main(){take(Text{});}",
        "expected",
    );
    reject(
        "interface Tag[T]{}struct S impl Tag[int]{}func take(value Tag[int?]){}func main(){take(S{});}",
        "expected",
    );
}

#[test]
fn generic_struct_interface_templates_specialize_to_exact_instances() {
    run(
        "interface Tag[T]{func read() T;}struct Box[T] impl Tag[T]{value T;func read() T{return this.value;}}func consume(x Tag[int]) int{return x.read();}func main(){assert_eq(consume(Box{value:7}),7);}",
    );
    reject(
        "interface Tag[T]{func read() T;}struct Box[T] impl Tag[T]{value T;func read() T{return this.value;}}func consume(x Tag[string]){}func main(){consume(Box{value:7});}",
        "expected",
    );
}

#[test]
fn interface_returns_follow_the_required_nullable_direction() {
    run(
        "interface Tag[T]{func value() T;}struct S impl Tag[int?]{func value() int{return 7;}}func consume(x Tag[int?]) int?{return x.value();}func main(){assert_eq(consume(S{})??0,7);}",
    );
    reject(
        "interface Tag[T]{func value() T;}struct S impl Tag[int]{func value() int?{return null;}}",
        "signature mismatch",
    );
    reject(
        "interface I{func text() string;}struct S impl I{func text() string?{return null;}}",
        "signature mismatch",
    );
}

#[test]
fn interface_parameter_types_generic_instances_and_ref_modes_are_invariant() {
    for implementation in [
        "func set(value int?) int{return value??0;}",
        "func set(ref value int) int{return value;}",
        "func set(value int32) int{return int(value);}",
        "func set(value List[int]) int{return 0;}",
    ] {
        reject(
            &format!("interface I{{func set(value int) int;}}struct S impl I{{{implementation}}}"),
            "signature mismatch",
        );
    }
    reject(
        "interface I{func set(value List[int?]);}struct S impl I{func set(value List[int]){}}",
        "signature mismatch",
    );
    run(
        "interface I{func set(ref value int);}struct S impl I{func set(ref value int){value+=1;}}func consume(x I,ref value int){x.set(ref value);}func main(){var n=1;consume(S{},ref n);assert_eq(n,2);}",
    );
}

#[test]
fn interface_method_generic_signatures_are_alpha_equivalent_and_strict() {
    run(
        "interface P{}struct Good impl P{}interface Echo{func echo[T P](value T) T;}struct E impl Echo{func echo[U P](value U) U{return value;}}func consume(x Echo){x.echo[Good](Good{});}func main(){consume(E{});}",
    );
    reject(
        "interface I{func echo[T](x T) T;}struct S impl I{func echo(x int) int{return x;}}",
        "signature mismatch",
    );
    reject(
        "interface P{}interface I{func echo[T](x T) T;}struct S impl I{func echo[U P](x U) U{return x;}}",
        "signature mismatch",
    );
}

#[test]
fn generic_interface_call_inference_can_use_concrete_implementation_instances() {
    // The checker infers this instance; the runtime currently requires an explicit argument.
    accept(
        "interface Tag[T]{func value() T;}struct S impl Tag[int]{func value() int{return 7;}}func read[T](x Tag[T]) T{return x.value();}func main(){assert_eq(read(S{}),7);}",
    );
    run(
        "interface Tag[T]{func value() T;}struct S impl Tag[int]{func value() int{return 7;}}func read[T](x Tag[T]) T{return x.value();}func main(){assert_eq(read[int](S{}),7);} ",
    );
    reject(
        "interface Tag[T]{func value() T;}struct S impl Tag[int]{func value() int{return 7;}}func read[T](x Tag[T],other T) T{return other;}func main(){read(S{},\"bad\");}",
        "expected",
    );
}

#[test]
fn forwarded_constraints_use_the_callers_instantiated_bounds() {
    run(r#"
        interface Tag[T]{func value() T;}
        struct S impl Tag[int]{func value() int{return 7;}}
        func inner[T Tag[int]](value T) int{return value.value();}
        func outer[U Tag[int]](value U) int{return inner(value);}
        func explicit[U Tag[int]](value U) int{return inner[U](value);}
        func main(){assert_eq(outer(S{}),7);assert_eq(explicit(S{}),7);}
    "#);
    reject(
        "interface Tag[T]{}func inner[T Tag[int]](x T){}func outer[U Tag[string]](x U){inner(x);}",
        "does not implement",
    );
    reject(
        "interface P{}func inner[T P](x T){}func outer[U](x U){inner(x);}",
        "does not implement",
    );
}

#[test]
fn owner_constraints_are_forwarded_inside_generic_methods() {
    run(
        "interface P{func text() string;}struct S impl P{func text() string{return \"ok\";}}func read[T P](x T) string{return x.text();}struct Box[U P]{value U;func read() string{return read(this.value);}}func main(){assert_eq(Box{value:S{}}.read(),\"ok\");}",
    );
    reject(
        "interface P{}func require[T P](x T){}struct Box[U]{value U;func call(){require(this.value);}}",
        "does not implement",
    );
}

#[test]
fn ref_arguments_require_original_normalized_storage_types() {
    run("func inc(ref value int64){value+=1;}func main(){var n int=1;inc(ref n);assert_eq(n,2);}");
    for source in [
        "func take(ref x int?){}func main(){var n int=1;take(ref n);}",
        "func take(ref x int){}func main(){var n int?=1;if n!=null{take(ref n);}}",
        "func take(ref x View[int]){}func main(){var xs List[int]=[1];take(ref xs);}",
        "interface I{}struct S impl I{}func take(ref x I){}func main(){var value=S{};take(ref value);}",
        "interface Tag[T]{}struct S impl Tag[int]{}func take(ref x Tag[int?]){}func main(){var value Tag[int]=S{};take(ref value);}",
    ] {
        reject(source, "ref parameter storage type must match exactly");
    }
    reject(
        "func take(ref x int){}func main(){const n=1;take(ref n);}",
        "const",
    );
}

#[test]
fn generic_ref_arguments_do_not_introduce_storage_conversions() {
    accept(
        "struct S{value int;}func replace[T](ref x T,value T){x=value;}func main(){var s=S{value:1};replace(ref s,S{value:2});}",
    );
    reject(
        "func take[T](ref x T){}func main(){var n int=1;take[int?](ref n);}",
        "ref parameter storage type must match exactly",
    );
    reject(
        "func take[T](ref x T){}func main(){var xs List[int]=[1];take[View[int]](ref xs);}",
        "ref parameter storage type must match exactly",
    );
}

#[test]
fn ref_projections_are_checked_without_relaxing_root_const_rules() {
    accept(
        "struct S{value int;values List[int];}func inc(ref x int){x+=1;}func main(){const s=S{value:1,values:[2]};inc(ref s.value);inc(ref s.values[0]);}",
    );
    reject(
        "struct S{value int?;}func inc(ref x int){}func main(){const s=S{value:1};inc(ref s.value);}",
        "ref parameter storage type must match exactly",
    );
    reject(
        "func take(ref xs List[int]){}func main(){const xs=[1];take(ref xs);}",
        "const",
    );
}

#[test]
fn generic_changes_preserve_empty_list_and_closure_inference_rules() {
    run(
        "func id[T](x T) T{return x;}func take[T](xs List[T]){}func main(){const xs List[int]=[];xs.push(1);take[int]([]);assert_eq(id([1].map(x=>x+1))[0],2);}",
    );
    reject(
        "func take[T](xs List[T]){}func main(){take([]);}",
        "empty collection literal",
    );
    reject(
        "struct Box[T]{value List[T];}func main(){const b=Box{value:[]};}",
        "empty collection literal",
    );
}

#[test]
fn context_dependent_fields_and_arguments_use_other_type_evidence() {
    accept(
        "struct Bucket[T]{items List[T];seed T;}func main(){const b=Bucket{items:[],seed:1};b.items.push(2);}",
    );
    reject(
        "struct Bucket[T]{items List[T];seed T;}func main(){const b=Bucket{items:[],seed:1};b.items.push(\"bad\");}",
        "expected",
    );
    run(
        "struct Box[T]{value T;func get() T{return this.value;}}func read[T](x Box[T]) T{return x.get();}func main(){assert_eq(read(Box{value:7}),7);}",
    );
    accept("func pair[T](xs List[T],seed T){}func main(){pair([],1);}");
    reject(
        "func pair[T](xs List[T],seed T){}func main(){pair([],null);}",
        "empty collection literal",
    );
}

#[test]
fn builtin_collection_and_closure_calls_reject_spurious_type_arguments() {
    for source in [
        "func main(){assert[int](true);}",
        "func main(){std.io.println[int](1);}",
        "func main(){int32[int](1);}",
        "func main(){[1].len[int]();}",
        "func main(){const f=()=>1;f[int]();}",
        "func main(){(()=>1)[int]();}",
    ] {
        reject(source, "does not accept generic arguments");
    }
    reject("func main(){[1].len[Missing]();}", "unknown type");
    run("func main(){assert(true);assert_eq([1].len(),1);const f=()=>7;assert_eq(f(),7);}");
}

#[test]
fn enum_constructor_generic_arguments_are_checked_and_completed() {
    accept(
        "enum E[T]{some(T);none;}func main(){const x=E.some[int](1);const y=E.some(1);const z=E.none[int]();}",
    );
    reject(
        "enum E[T]{some(T);}func main(){E.some[Missing](1);}",
        "unknown type",
    );
    reject(
        "enum E[T,U]{some(T);}func main(){E.some(1);}",
        "cannot infer generic parameter",
    );
    reject(
        "enum E[T]{none;}func main(){E.none();}",
        "cannot infer generic parameter",
    );
}

#[test]
fn enum_constants_require_a_concrete_generic_context() {
    accept("enum E[T]{none;}func main(){const x E[int]=E.none;}");
    reject(
        "enum E[T]{none;}func main(){const x=E.none;}",
        "cannot infer generic parameter",
    );
    reject(
        "enum E[T]{none;}func main(){const x E[_]=E.none;}",
        "cannot infer generic parameter",
    );
}

#[test]
fn method_generic_inference_cannot_leave_an_unused_parameter() {
    accept(
        "struct Box[T]{value T;func check[U](){}}func main(){const b=Box{value:1};b.check[string]();}",
    );
    reject(
        "struct Box[T]{value T;func check[U](){}}func main(){const b=Box{value:1};b.check();}",
        "cannot infer generic parameter",
    );
}

#[test]
fn interface_declarations_and_implementations_validate_all_type_arguments() {
    for source in [
        "interface Tag[T]{}struct S impl Tag{}",
        "interface Tag[T]{}struct S impl Tag[Missing]{}",
        "interface Tag[T]{}struct S impl Tag[_]{}",
        "interface Tag[T]{}struct S impl Tag[int,int]{}",
        "struct Box[T]{}interface I{func get() Box;}",
        "interface I{func get() _;}",
        "interface I{func set(x _);}",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
    reject(
        "interface I{}struct S impl I,I{}",
        "duplicate interface implementation",
    );
    run(
        "interface Tag[T]{func value() T;}struct S impl Tag[int64]{func value() int{return 7;}}func read(x Tag[int]) int{return x.value();}func main(){assert_eq(read(S{}),7);}",
    );
}

#[test]
fn ref_storage_checks_cover_struct_list_array_roots_and_const_projections() {
    run(r#"
        struct S {value int;}
        func change(ref s S){s=S{value:9};}
        func change_list(ref xs List[int]){xs=[7];xs[0]+=1;}
        func change_array(ref xs Array[int,1]){xs=Array[int,1]([6]);}
        func inc(ref n int){n+=1;}
        func main(){
            var s=S{value:1};change(ref s);assert_eq(s.value,9);
            var xs=[1];change_list(ref xs);assert_eq(xs[0],8);
            var fixed=Array[int,1]([1]);change_array(ref fixed);assert_eq(fixed[0],6);
            const contents=S{value:1};inc(ref contents.value);assert_eq(contents.value,2);
            inc(ref xs[0]);assert_eq(xs[0],9);
        }
    "#);
    reject(
        "func change(ref xs Array[int,1]){}func main(){var xs=[1];change(ref xs);}",
        "ref parameter storage type must match exactly",
    );
    reject(
        "func change(ref xs Array[int,2]){}func main(){var xs=Array[int,1]([1]);change(ref xs);}",
        "ref parameter storage type must match exactly",
    );
}

#[test]
fn generic_owner_and_method_bounds_are_forwarded_without_erasure() {
    run(r#"
        interface P{func text() string;}
        struct S impl P{func text() string{return "s";}}
        struct Box[T P]{value T;func relay[U P](value U) string{return consume(value);}}
        func consume[V P](value V) string{return value.text();}
        func wrap[T P](value T) Box[T]{return Box{value:value};}
        func main(){const b=wrap(S{});assert_eq(b.relay(S{}),"s");}
    "#);
    reject(
        "interface P{}struct Box[T]{value T;func relay[U](value U){consume(value);}}func consume[V P](value V){}",
        "does not implement",
    );
}

#[test]
fn multiple_bounds_and_repeated_bounds_preserve_available_methods() {
    run(
        "interface A{func a() int;}interface B{func b() string;}struct S impl A,B{func a() int{return 1;}func b() string{return \"b\";}}func consume[T A+B](x T){assert_eq(x.a(),1);assert_eq(x.b(),\"b\");}func repeat[T A+A](x T) int{return x.a();}func main(){consume(S{});assert_eq(repeat(S{}),1);}",
    );
    reject(
        "interface A{}interface B{}func inner[T A+B](x T){}func outer[U A](x U){inner(x);}",
        "does not implement",
    );
}

#[test]
fn multiple_interface_instances_require_unambiguous_generic_inference() {
    let prefix = "interface Tag[T]{}struct S impl Tag[int],Tag[string]{}func marker[T](x Tag[T]) bool{return true;}";
    reject(
        &format!("{prefix}func main(){{marker(S{{}});}}"),
        "ambiguous generic interface inference",
    );
    run(&format!(
        "{prefix}func main(){{assert(marker[int](S{{}}));assert(marker[string](S{{}}));}}"
    ));
}
