use std::collections::BTreeMap;
use yuz::{
    ast::*,
    parser,
    runtime::{self, Execution, ExecutionOptions, Value},
};

fn program(source: &str) -> Program {
    parser::parse(source).unwrap_or_else(|e| panic!("parse: {e}\n{source}"))
}
fn run(source: &str) -> Execution {
    runtime::execute(&program(source)).unwrap_or_else(|e| panic!("runtime: {e}\n{source}"))
}
fn rejects(source: &str, text: &str) -> Diagnostic {
    let error = runtime::execute(&program(source)).unwrap_err();
    assert!(
        error.message.contains(text),
        "expected {text:?}, got {error}"
    );
    error
}

#[test]
fn public_entrypoints_and_new_function_ast() {
    let span = Span::new(7, 18);
    let p = Program {
        items: vec![Item::Function(Function {
            name: "answer".into(),
            public: false,
            generics: vec![],
            params: vec![],
            return_type: Type::named("int32"),
            throws: false,
            body: vec![Stmt {
                id: Default::default(),
                kind: StmtKind::Return(Some(Expr {
                    id: Default::default(),
                    kind: ExprKind::Int(42),
                    span,
                })),
                span,
            }],
            span,
        })],
    };
    let e = runtime::execute_function(&p, "answer").unwrap();
    assert_eq!(e.value.as_int(), Some(42));
    assert!(matches!(
        e.value,
        Value::Integer {
            bits: 32,
            unsigned: false,
            ..
        }
    ));
    assert!(e.steps > 0);
    assert!(runtime::execute(&p).unwrap_err().message.contains("main"));
    let e = run(
        "use std.io; func sum(n int) int {var s=0;for i in 0..=n {s+=i;}return s;}func main() int {io.println(sum(10));return sum(4);}",
    );
    assert_eq!(e.stdout, "55\n");
    assert_eq!(e.value, Value::Int(10));
}

#[test]
fn numeric_widths_and_actual_float32_operations() {
    run(r#"
        func next(ref n int8) {n+=1;}
        func main() {
            var n int8=127;next(ref n);assert_eq(n,-128);const y=n-1;assert_eq(y,127);
            assert_eq(int16(32768),-32768);assert_eq(int32(2147483648),-2147483648);
            assert_eq(9223372036854775807+1,-9223372036854775808);
            assert_eq((-9223372036854775808)/(-1),-9223372036854775808);
            assert_eq(uint8(257),1);assert_eq(uint16(65537),1);assert_eq(uint32(4294967297),1);
            assert((uint64(-1))>(uint64(1)));assert_eq((uint64(-1))/(uint64(2)),9223372036854775807);
            assert_eq((uint8(-1))>>1,127);assert_eq((int8(1))<<8,1);
            const x float32=16777216.0;const delta=(x+1.0)-x;assert_eq(delta,0.0);
            assert_eq((float32(3.5))*2.0,7.0);assert_eq((float32(3.5))/2.0,1.75);
            assert_eq(char(65),'A');assert_eq(int('猫'),29483);
        }
    "#);
    let value = run("func main() float32 {return float32(uint64(4611686293305294849));}").value;
    assert!(matches!(value, Value::Float32(v) if v == 4611686293305294849u64 as f32));
    rejects("func main(){const x i32=1;}", "unknown runtime type");
    rejects("func main(){const x=1/0;}", "division by zero");
}

#[test]
fn business_throws_are_bare_values_and_never_catch_panics() {
    let e = run(r#"
        use std.io;
        func good() int throws {return 7;}
        func bad() int throws {defer {io.print("d");}throw Error("business");}
        func relay() int throws {return try bad();}
        func main() int {
            assert_eq(try good(),7);
            try {const n=try relay();panic("unreachable");}catch e {assert_eq(e.message,"business");assert_eq(e.message(),"business");io.print("c");}
            try {try {throw Error("inner");}catch e {throw Error(e.message+" outer");}}catch e {assert_eq(e.message,"inner outer");}
            return 9;
        }
    "#);
    assert_eq!(e.value, Value::Int(9));
    assert_eq!(e.stdout, "dc");
    rejects(
        "func main() throws {throw Error(\"escaped\");}",
        "uncaught Error: escaped",
    );
    rejects(
        "func main(){try {panic(\"defect\");}catch e {assert(false);}}",
        "panic: defect",
    );
    rejects(
        "func main(){try {assert(false);}catch e {}}",
        "assertion failed",
    );
    rejects("func main(){throw 1;}", "requires an Error");
    rejects("func main(){const x=Ok(1);}", "unknown name");
    rejects("func main(){const x=None;}", "unknown name");
}

#[test]
fn resources_and_files_return_string_or_throw_error() {
    let resources = BTreeMap::from([
        ("hello".into(), "猫".as_bytes().to_vec()),
        ("bad".into(), vec![255]),
    ]);
    let p = program(
        r#"
        use std.resource as res;use std.fs;
        func main() string {
            assert_eq(try res.readText("hello"),"猫");
            assert((try fs.readText("Cargo.toml"))!="");
            try {const x=try res.readText("missing");panic("unreachable");}catch e {assert_eq(e.message,"resource `missing` not found");}
            try {const x=try res.readText("bad");panic("unreachable");}catch e {assert(e.message!="");}
            try {const x=try fs.readText("__yuz_runtime_missing_file__");panic("unreachable");}catch e {assert(e.message!="");}
            return try res.readText("hello");
        }
    "#,
    );
    assert_eq!(
        runtime::execute_with_resources(&p, &resources)
            .unwrap()
            .value
            .as_str(),
        Some("猫")
    );
    rejects(
        "func main() throws {const x=try resource.readText(\"missing\");}",
        "uncaught Error",
    );
    rejects(
        "func main(){const x=resource.read_text(\"x\");}",
        "unknown name",
    );
}

#[test]
fn nullable_safe_fields_and_lazy_coalesce() {
    run(r#"
        struct P {x int8; child P?;func bump(){this.x+=1;}}
        func mark(ref n int) int {n+=1;return n;}
        func main() {
            var n=0;const empty P?=null;
            assert(empty==null);assert_eq(empty?.x??17,17);assert_eq(empty?.child?.x??23,23);
            const p P?=P {x:127,child:null};assert(p!=null);assert_eq(p?.x??mark(ref n),127);assert_eq(n,0);
            assert_eq(null??mark(ref n),1);assert_eq(n,1);
            if p!=null {p.bump();assert_eq(p.x,-128);}
            var x int8?=null;x=127;assert_eq(x+1,-128);x=null;assert(x==null);
            const values List[int8?]=[1,null];assert(values[1]==null);
        }
    "#);
    rejects(
        "struct P{x int;}func main(){const p P?=null;const x=p.x;}",
        "field access",
    );
    rejects("func main(){const n int=null;}", "expected int");
}

#[test]
fn list_aliases_array_copies_views_and_nullable_collection_results() {
    run(r#"
        func observe(xs View[int8]) {xs[1]=7;}
        func main() {
            const xs List[int8]=[127,2];const alias=xs;const old=xs[..];alias.push(3);
            xs[0]=4;assert_eq(alias[0],4);assert_eq(old[0],127);
            const a Array[int8,3]=Array[int8,3](xs);const b=a;b[0]=9;assert_eq(a[0],4);
            const view View[int8]=a;view[1]=8;assert_eq(a[1],8);observe(a);assert_eq(a[1],7);var second View[int8]=xs;second=a;second[1]=6;assert_eq(a[1],6);
            const listView View[int8]=xs;listView[0]=6;assert_eq(xs[0],6);
            xs.push(255);assert_eq(xs[3],-1);assert_eq(xs.pop(),-1);assert(xs.get(99)==null);
            const deep=xs.clone();deep[0]=10;assert_eq(xs[0],6);
            const empty List[int]=[];assert(empty.isEmpty());assert(empty.pop()==null);
        }
    "#);
    rejects(
        "func main(){const a=Array[int,2]([1]);}",
        "array length mismatch",
    );
    rejects("func main(){const xs=[1];xs[2]=3;}", "out of bounds");
}

#[test]
fn const_contents_ordinary_parameter_local_rebinding_and_this() {
    run(r#"
        struct P {x int8;items List[int];func bump(){this.x+=1;this.items.push(4);}func read() int8 {return this.x;}}
        func edit(p P,xs List[int],n int) {p.x=9;p.items.push(7);p=P{x:3,items:[]};xs[0]=8;xs=[0];n=99;}
        func main() {
            const p=P{x:127,items:[1]};const xs=[1];var n=5;edit(p,xs,n);
            assert_eq(p.x,127);assert_eq(p.items,[1,7]);assert_eq(xs,[8]);assert_eq(n,5);
            p.x=126;p.bump();assert_eq(p.read(),127);assert_eq(p.items,[1,7,4]);
            const ps=[p];ps[0].bump();assert_eq(ps[0].x,-128);assert_eq(p.x,127);
        }
    "#);
    rejects("func main(){const n=1;n=2;}", "cannot reassign const");
    rejects(
        "struct P{x int;func reset(){this=P{x:0};}}func main(){const p=P{x:1};p.reset();}",
        "cannot reassign const",
    );
    rejects(
        "struct P{x int;func reset(){this=P{x:0};}}func main(){const ps=[P{x:1}];ps[0].reset();}",
        "cannot reassign const",
    );
}

#[test]
fn ref_is_explicit_and_requires_invariant_writable_storage() {
    run(
        "func inc(ref x int8){x+=1;}func both(ref a int,ref b int){a+=1;b+=a;}func main(){var x int8=127;inc(ref x);assert_eq(x,-128);var n=1;both(ref n,ref n);assert_eq(n,4);}",
    );
    rejects(
        "func inc(ref x int){x+=1;}func main(){var x=1;inc(x);}",
        "explicit ref",
    );
    rejects(
        "func inc(ref x int){x+=1;}func main(){const x=1;inc(ref x);}",
        "cannot reassign const",
    );
    run("func inc(ref x int){x+=1;}func main(){const xs=[1];inc(ref xs[0]);assert_eq(xs[0],2);}");
    run(
        "struct P{x int;}func inc(ref x int){x+=1;}func main(){var p=P{x:1};inc(ref p.x);assert_eq(p.x,2);}",
    );
    run("func f(ref xs List[int]){xs=[2];}func main(){var xs=[1];f(ref xs);assert_eq(xs[0],2);}");
    rejects(
        "func f(ref x int16){}func main(){var x int8=1;f(ref x);}",
        "type must match",
    );
    rejects(
        "func f(ref x int16?){}func main(){var x int8?=null;f(ref x);}",
        "type must match",
    );
}

#[test]
fn generic_identity_struct_fields_and_contextual_map_filter() {
    run(r#"
        struct Box[T] {value T;func get() T {return this.value;}func set(value T){this.value=value;}}
        func id[T](x T) T {return x;}
        func wrap[T](x T) Box[T] {return Box{value:x};}
        func main() {
            const n int8=id[int8](255);assert_eq(n,-1);assert_eq(id(n)+1,0);
            const box Box[int8]=wrap(n);assert_eq(box.get(),-1);box.value=127;assert_eq(box.get()+1,-128);box.set(255);assert_eq(box.get(),-1);const optional Box[int8?]=Box{value:null};optional.set(255);assert_eq(optional.get(),-1);
            const nested List[List[int8]]=id([[127]]);nested[0][0]=255;assert_eq(nested[0][0],-1);
            const xs List[int8]=[127,1,2];const ys=xs.map(x=>x+1);assert_eq(ys,[-128,2,3]);
            const zs=ys.filter(x=>x>0).map(func(x){return x*2;});assert_eq(zs,[4,6]);
            assert_eq(xs.map(id),xs);assert_eq([].map(x=>x).len(),0);const narrow=[int8(127)];narrow.push(255);assert_eq(narrow[1],-1);
        }
    "#);
    rejects(
        "func main(){const xs=[1].filter(x=>1);}",
        // The callable context now validates its declared bool return before
        // the collection receives a callback result.
        "expected bool",
    );
}

#[test]
fn closure_captures_and_higher_order_throw_propagation() {
    run(r#"
        struct P {x int;}
        func make[T](x T) _ {return func() T {return x;};}
        func main() {
            const p=P{x:1};const snapshot=()=>p.x;p.x=9;assert_eq(snapshot(),1);
            var n=1;const shared=func(){n+=1;return n;};n=4;assert_eq(shared(),5);
            const escaped=make[int8](127);assert_eq(escaped()+1,-128);
            var calls=0;const xs=[1,2,3];const ys=xs.map(func(x){calls+=1;return x+calls;});assert_eq(ys,[2,4,6]);assert_eq(calls,3);
            try {const zs=xs.map(func(x){if x==2 {throw Error("callback");}return x;});panic("unreachable");}catch e {assert_eq(e.message,"callback");}
        }
    "#);
    rejects(
        "func f(ref x int){const c=()=>x;}func main(){var x=1;f(ref x);}",
        "views are not implemented",
    );
}

#[test]
fn custom_error_implementation_and_explicit_reference_limits() {
    run(r#"
        struct Failure impl Error {reason string;func message() string {return this.reason;}}
        func fail() int throws {throw Failure{reason:"custom"};}
        func main(){try {const x=try fail();panic("unreachable");}catch e {assert_eq(e.message(),"custom");}}
    "#);
    rejects(
        "struct Failure impl Error {reason string;func message() string {return this.reason;}}func main() throws {throw Failure{reason:\"escaped custom\"};}",
        "uncaught Error: escaped custom",
    );
    rejects(
        "struct Failure impl Error {func message() string {panic(\"message defect\");return \"\";}}func main() throws {throw Failure{};}",
        "panic: message defect",
    );
    assert_eq!(
        run("func main(){parallel {const task=spawn {return 3;};assert_eq(task.wait(),3);}}").value,
        Value::Unit
    );
    assert_eq!(
        run("func main(){const task=spawn {return 4;};assert_eq(task.wait(),4);}").value,
        Value::Unit
    );
    let p = program("func main(){loop {}} ");
    let options = ExecutionOptions {
        instruction_limit: 50,
        call_depth_limit: 16,
    };
    assert!(
        runtime::execute_with_options(&p, &options)
            .unwrap_err()
            .message
            .contains("instruction limit")
    );
    let p = program("func recurse(){recurse();}func main(){recurse();}");
    assert!(runtime::execute(&p).unwrap_err().message.contains("limit"));
}
