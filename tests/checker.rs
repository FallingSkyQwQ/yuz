use yuz::compile;
fn reject(source: &str, needle: &str) {
    let e = compile(source).unwrap_err();
    assert!(
        e.message.contains(needle),
        "wanted {needle}, got {}",
        e.message
    );
}
#[test]
fn declarations_and_const_contents() {
    compile("func main(){const xs=[1];xs[0]=2;xs.push(3);}").unwrap();
    reject("func main(){const x=1;x=2;}", "const");
    reject("fn main(){}", "legacy");
}
#[test]
fn errors_are_checked() {
    reject(
        "func fail() throws{throw Error(\"bad\");}func main(){fail();}",
        "requires try",
    );
    reject(
        "func fail() throws{throw Error(\"bad\");}func main(){try fail();}",
        "requires throws",
    );
    compile("func fail() throws{throw Error(\"bad\");}func main(){try{fail();}catch e{std.io.println(e.message());}}").unwrap();
}
#[test]
fn nullable_values_require_stable_checks() {
    let prefix = "struct User{name string;}func find() User?{return null;}";
    reject(
        &format!("{prefix}func main(){{var u=find();std.io.println(u.name);}}"),
        "struct",
    );
    compile(&format!("{prefix}func main(){{var u=find();if u!=null{{std.io.println(u.name);}}std.io.println(u?.name??\"none\");}}")).unwrap();
}
#[test]
fn references_are_explicit() {
    compile("func inc(ref x int){x+=1;}func main(){var x=0;inc(ref x);}").unwrap();
    reject(
        "func inc(ref x int){}func main(){var x=0;inc(x);}",
        "requires",
    );
    reject(
        "func inc(ref x int){}func main(){const x=0;inc(ref x);}",
        "const",
    );
}
#[test]
fn closures_and_generics_infer_from_context() {
    compile("func identity[T](x T) T{return x;}func main(){const xs=[1,2];var ys=xs.map(x=>x*2);var zs=xs.filter(func(x){return x>0;});assert_eq(identity(ys[0]),2);}").unwrap();
}
#[test]
fn interface_methods_are_checked() {
    compile("interface Printable{func text() string;}struct Point impl Printable{x int;func text() string{return \"p\";}}func print[T Printable](x T){std.io.println(x.text());}func main(){print(Point{x:1});}").unwrap();
    reject(
        "interface P{func text() string;}struct X impl P{x int;}",
        "missing interface",
    );
}
#[test]
fn enum_switch_is_exhaustive() {
    compile("enum State{idle;running(int);}func main(){var s=State.running(1);switch s{case State.idle:case State.running(n):std.io.println(n);}}").unwrap();
    reject(
        "enum State{idle;running(int);}func main(){var s=State.idle;switch s{case State.idle:}}",
        "non-exhaustive",
    );
}
#[test]
fn primitive_types_and_returns() {
    reject("func main(){var n int8=128;}", "does not fit");
    compile("func main(){var n int8=-128;var x=int32(n);}").unwrap();
    reject("func f() int{var x=1;}", "return");
}
#[test]
fn no_untyped_null_or_implicit_throw() {
    reject("func main(){var x=null;}", "nullable type");
    reject("func main(){throw Error(\"x\");}", "requires throws");
    reject("func main(){var x=Some(1);}", "unknown function");
}
#[test]
fn task_effect_is_checked() {
    compile("func main(){var task=spawn{return 1;};var value=task.wait();}").unwrap();
    reject(
        "func fail() int throws{throw Error(\"x\");}func main(){var task=spawn{return try fail();};}",
        "requires throws",
    );
}
#[test]
fn weak_types_and_nullable_get_compile() {
    let p = yuz::compile(include_str!("../examples/weak.yuz")).unwrap();
    assert_eq!(yuz::runtime::execute(&p).unwrap().stdout, "3\ntrue\n");
    assert!(
        yuz::compile("func main(){const w=weak(1);}")
            .unwrap_err()
            .message
            .contains("weak requires")
    );
    let p=yuz::compile("func main(){const f=()=>7;const w=weak(f);var current=w.get();if current!=null{assert_eq(current(),7);}}").unwrap();
    yuz::runtime::execute(&p).unwrap();
    assert!(yuz::compile("func f(w Weak[int]){}").is_err());
}

#[test]
fn floating_literals_use_declared_width_in_all_value_contexts() {
    compile(
        r#"
        struct Numbers { narrow float32; wide float64; }
        func narrow(value float32) float32 { return -0.25 + value * 2.0; }
        func wide(value float64) float64 { return -(0.25 + value) / 2.0; }
        func main() {
            var a float32 = 1.25;
            var b float64 = -2.5;
            const alias float = 3.5;
            a = -0.5 + 1.5 * 2.0;
            b = (1.0 + 2.0) / -3.0;
            const values List[float32] = [1.0, -2.0, 3.0 + 4.0];
            const fields = Numbers { narrow: -1.0, wide: 2.0 + 3.0 };
            narrow(-1.0 + 2.0);
            wide(3.0);
        }
    "#,
    )
    .unwrap();
}

#[test]
fn nullable_numeric_literals_keep_concrete_arithmetic_operands() {
    compile(
        r#"
        struct Numbers { integer int8?; real float32?; }
        func small() int8? { return -128; }
        func real(value float64?) float64? { return -(0.5 + 1.0); }
        func main() {
            var a int8? = 127;
            var b float32? = -1.5;
            const c float64? = 2.5 + -1.0;
            a = -128;
            a = 1 + 2 * 3;
            b = -(0.25 + 0.5);
            real(-1.5);
            const fields = Numbers { integer: -128, real: -0.5 + 1.0 };
            const integers List[int8?] = [127, -128, 1 + 2, null];
            const floats List[float32?] = [0.5, -1.5, 1.0 + 2.0, null];
            if a != null { const sum int8 = a + 1; }
        }
    "#,
    )
    .unwrap();
    reject(
        "func main(){var a int8?=1;const b=a+1;}",
        "arithmetic requires numbers",
    );
    reject(
        "func main(){var a float32?=1.0;const b=-a;}",
        "negation requires a number",
    );
}

#[test]
fn literal_arithmetic_can_take_context_from_either_operand() {
    compile(
        r#"
        func main() {
            const n float32 = 1.0;
            const a float32 = n + (0.5 * 2.0);
            const b = (0.5 + 1.0) * n;
            const c = -0.5 + n * 2.0;
            const comparison bool = 0.5 < n && n >= 0.0;
            const small int8 = 127;
            const d = -128 + small;
            assert(127 == small);
            assert(small > -128);
        }
    "#,
    )
    .unwrap();
    reject(
        "func main(){const n int8=1;const result=128+n;}",
        "does not fit",
    );
    reject(
        "func main(){const n int8=1;assert(-129<n);}",
        "does not fit",
    );
}

#[test]
fn nullable_integer_context_preserves_every_width_check() {
    for (ty, min, max, overflow) in [
        ("int8", "-128", "127", "128"),
        ("int16", "-32768", "32767", "32768"),
        ("int32", "-2147483648", "2147483647", "2147483648"),
        ("uint8", "0", "255", "256"),
        ("uint16", "0", "65535", "65536"),
        ("uint32", "0", "4294967295", "4294967296"),
    ] {
        compile(&format!(
            "func main(){{var low {ty}?={min};var high {ty}?={max};}}"
        ))
        .unwrap();
        reject(
            &format!("func main(){{var value {ty}?={overflow};}}"),
            "does not fit",
        );
        reject(
            &format!("func main(){{var value {ty}?=1+{overflow};}}"),
            "does not fit",
        );
    }
    for ty in [
        "int8", "int16", "int32", "int64", "int", "uint8", "uint16", "uint32", "uint64",
    ] {
        compile(&format!("func main(){{var value {ty}?=1+2;}}")).unwrap();
    }
    for (ty, underflow) in [
        ("int8", "-129"),
        ("int16", "-32769"),
        ("int32", "-2147483649"),
    ] {
        reject(
            &format!("func main(){{var value {ty}?={underflow};}}"),
            "does not fit",
        );
    }
    for ty in ["uint8", "uint16", "uint32", "uint64"] {
        reject(
            &format!("func main(){{var value {ty}?=-1;}}"),
            "does not fit",
        );
    }
    compile("func main(){var min int64?=-9223372036854775808;var max int64?=9223372036854775807;var unsigned uint64?=9223372036854775807;}").unwrap();
}

#[test]
fn contextual_literals_do_not_enable_implicit_numeric_conversions() {
    for source in [
        "func main(){var value float32=1;}",
        "func main(){var value float64?=-1;}",
        "func main(){var value int8?=1.0;}",
        "func main(){const wide float64=1.0;var narrow float32=wide;}",
        "func main(){const small int8=1;var wide int16?=small;}",
        "func main(){const a float32=1.0;const b float64=2.0;const c=a+b;}",
        "func main(){const a float32=1.0;const c=1+a;}",
    ] {
        reject(source, "expected");
    }
    compile(
        r#"
        func main() {
            const a = int8(128);
            const b = uint8(-1);
            const c = int32(2147483648);
            const d = float32(1);
            const e = float64(d);
            const optional int8? = int8(-129);
            const floats List[float32] = [float32(1), float32(2.0)];
        }
    "#,
    )
    .unwrap();
}

#[test]
fn empty_lists_require_known_context_not_inference_holes() {
    for source in [
        "func main(){const xs=[];}",
        "func main(){var xs=[];xs.push(1);}",
        "func main(){const xs List[_]=[];}",
        "func main(){const xs List[List[_]]=[];}",
        "func main(){const xs List[List[_]]=[[]];}",
        "func main(){const xs=[[]];}",
        "func main(){const xs=[[],[]];}",
        "func main(){const xs=[[[]],[]];}",
        "func main(){const xs=[].map(x=>x);}",
        "func main(){const f=()=>[];}",
        "func main(){const xs=[1].map(x=>[]);}",
        "func main(){std.io.println([]);}",
        "func main(){const n int=[][0];}",
        "func main(){const n int=1+[][0];}",
        "func take[T](xs List[T]){}func main(){take([]);}",
        "func take[T](xs List[T]){}func outer[T](){take([]);}",
        "func id[T](x T) T{return x;}func main(){id([]);}",
        "func id[T](x T) T{return x;}func main(){id[List[_]]([]);}",
    ] {
        reject(source, "empty collection literal");
    }
}

#[test]
fn empty_lists_accept_explicit_nested_and_generic_contexts() {
    compile(
        r#"
        struct Holder { values List[int]; nested List[List[int]]; }
        func empty[T]() List[T] { return []; }
        func take[T](values List[T]) {}
        func pair[T](value T, values List[T]) {}
        func forward[T](values List[T]) { take[T]([]); }
        func id[T](value T) T { return value; }
        func main() {
            var values List[int] = [];
            values = [];
            values.push(1);
            const nested List[List[int]] = [[], [1], []];
            const inferred = [[], [1], []];
            inferred[0].push(2);
            const deeper = [[[]], [[1]]];
            deeper[0][0].push(2);
            const optional List[int]? = [];
            const nullable_elements List[int8?] = [];
            const view View[int] = [];
            const fixed = Array[int,0]([]);
            const holder = Holder { values: [], nested: [[]] };
            take[int]([]);
            pair(1, []);
            const copied = id[List[int]]([]);
            const generic = empty[int]();
            const mapped = [1].map(func(x) List[int] { return []; });
        }
    "#,
    )
    .unwrap();
    reject("func main(){var xs List[int]=[];xs.push(1.0);}", "expected");
    reject(
        r#"func main(){var xs List[int]=[];xs.push("bad");}"#,
        "expected",
    );
    reject(
        r#"func main(){var xs List[int]=[];xs[0]="bad";}"#,
        "expected",
    );
    reject(r#"func main(){const xs=[1,"bad"];}"#, "expected");
    reject(
        r#"func main(){const xs=[[],[1]];xs[0].push("bad");}"#,
        "expected",
    );
    reject(
        "func main(){const xs List[int]=[[]];}",
        "empty collection literal",
    );
}

#[test]
fn empty_list_rejection_does_not_break_closure_inference() {
    compile(
        r#"
        func id[T](x T) T { return x; }
        func main() {
            const xs = [1,2,3];
            const mapped = xs.map(x=>x*2).map(func(x){return x+1;});
            const filtered = mapped.filter(x=>x>2);
            assert_eq(id(filtered[0]),3);
            const narrow List[int8] = [1,2];
            const ys = narrow.map(x=>x+1).filter(x=>x>0);
            const inferred = id([1,2]);
        }
    "#,
    )
    .unwrap();
    reject("func main(){const xs=[1].filter(x=>1);}", "expected");
}

#[test]
fn colon_slice_bounds_and_ordinary_indices_are_type_checked() {
    compile("func main(){const xs=[1,2,3];const a=xs[0:2];const b=xs[:2];const c=xs[1:];const d=xs[:];const e=xs[0..2];const item int=xs[0];}").unwrap();
    for source in ["xs[1.0:2]", "xs[0:2.0]", r#"xs["bad":]"#, "xs[:true]"] {
        reject(
            &format!("func main(){{const xs=[1,2,3];const value={source};}}"),
            "range endpoints require integers",
        );
    }
    reject(
        "func main(){const xs=[1];const item=xs[1.0];}",
        "index requires an integer",
    );
    reject(
        "func main(){const n=1;const view=n[:];}",
        "indexing requires a collection",
    );
}
