use yuz::{
    parser,
    runtime::{self, Execution, Value},
};

fn run(source: &str) -> Execution {
    let program = parser::parse(source).unwrap_or_else(|e| panic!("parse: {e}\n{source}"));
    runtime::execute(&program).unwrap_or_else(|e| panic!("runtime: {e}\n{source}"))
}
fn rejects(source: &str, expected: &str) {
    let program = parser::parse(source).unwrap_or_else(|e| panic!("parse: {e}\n{source}"));
    let error = runtime::execute(&program).unwrap_err();
    assert!(
        error.message.contains(expected),
        "expected {expected:?}, got {error}"
    );
}

#[test]
fn weak_list_aliases_expiry_and_typed_metadata() {
    let execution = run(r#"
        func expired() Weak[List[int]] {const value=[1];return weak(value);}
        func main() Weak[List[int]] {
            const dead=expired();assert(dead.get()==null);
            assert(weak([1]).get()==null);
            var value List[int]=[3];
            const alias=value;
            const w Weak[List[int]]=weak(value);
            assert_eq(w,weak(alias));assert_eq(w.clone(),w);assert_eq(clone(w),w);
            value=[9];assert_eq(w.get(),[3]);
            alias.push(4);assert_eq(w.get(),[3,4]);
            const upgrade=w.get();assert_eq(upgrade,[3,4]);
            const cloned=[w].clone();assert_eq(cloned[0],w);
            return w;
        }
    "#);
    let Value::Weak(weak) = execution.value.clone() else {
        panic!("expected Weak")
    };
    assert_eq!(weak.get(), Value::Null);
    assert_eq!(execution.value, execution.value.clone());
    assert_eq!(execution.value.to_string(), "<weak>");
    // Runtime-direct tests intentionally bypass pending checker integration.
    for source in [
        "func main(){const w=weak(1);}",
        "func main(){const w=weak(\"text\");}",
        "func main(){const w=weak(Array[int,1]([1]));}",
        "struct P {x int;}func main(){const w=weak(P{x:1});}",
        "func f(){}func main(){const w=weak(f);}",
        "func main(){const w=weak(weak([1]));}",
    ] {
        rejects(source, "weak requires a managed List, View, or Closure");
    }
    rejects(
        "func main(){const w Weak[List[string]]=weak([1]);}",
        "Weak target type mismatch",
    );
    rejects(
        "func main(){const w Weak[int]=weak([1]);}",
        "Weak target type mismatch",
    );
    rejects(
        "func main(){const w Weak[List[int],int]=weak([1]);}",
        "exactly one type argument",
    );
    rejects("func main(){const w=weak();}", "expected 1 arguments");
    rejects(
        "func main(){const w=weak([1]);w.get(0);}",
        "expected 0 arguments",
    );
}

#[test]
fn weak_view_tracks_backing_and_exact_range_not_list_header() {
    run(r#"
        func main() {
            var keeper View[int]=[0];
            var viewWeak=weak(keeper);
            var listWeak=weak([0]);
            {
                const xs=[1,2,3];
                listWeak=weak(xs);
                keeper=xs[1..3];
                viewWeak=weak(keeper);
                assert_eq(viewWeak,weak(xs[1..3]));
                assert(viewWeak!=weak(xs[0..2]));
                assert_eq(viewWeak.get(),[2,3][..]);
                xs.push(4);
                xs[1]=8;
                assert_eq(viewWeak.get(),[2,3][..]);
                assert_eq(listWeak.get(),[1,8,3,4]);
            }
            assert(listWeak.get()==null);
            assert_eq(viewWeak.get(),[2,3][..]);
            keeper[0]=5;assert_eq(viewWeak.get(),[5,3][..]);
            keeper=[0];assert(viewWeak.get()==null);
            var empty View[int]=[];const ew=weak(empty);
            assert_eq(ew.get(),[][..]);empty=[1];assert(ew.get()==null);
            const array=Array[int,3]([4,5,6]);
            const av=weak(array[1..3]);assert_eq(av.get(),[5,6][..]);
        }
    "#);
}

#[test]
fn closures_capture_only_lexically_free_bindings_and_actual_ref_views() {
    run(r#"
        struct Pair {probe Weak[List[int]];callback _;}
        struct P {x int;}
        func make() Pair {
            var unrelated=[1];
            const probe=weak(unrelated);
            const callback=()=>7;
            return Pair{probe:probe,callback:callback};
        }
        func formerAccidentalCycle() _ {
            var callback=()=>0;callback=()=>7;return weak(callback);
        }
        func unrelatedRef(ref x int) _ {
            const f=func(x){const y=x+1;return ()=>y;};
            const local=func(){const x=9;return ()=>x;};
            assert_eq(local()(),9);
            const arm=func(){switch 9 {case x:return ()=>x;}};
            assert_eq(arm()(),9);
            const deferred=func(){const x=9;defer {assert_eq(x,9);}};
            deferred();
            return f;
        }
        func main() {
            const pair=make();assert(pair.probe.get()==null);assert_eq(pair.callback(),7);
            assert(formerAccidentalCycle().get()==null);
            var x=1;const f=unrelatedRef(ref x);assert_eq(f(8)(),9);
            const p=P{x:1};const snapshot=()=>p.x;p.x=9;assert_eq(snapshot(),1);
            var n=1;const shared=()=>()=>n;n=4;assert_eq(shared()(),4);
            const shadowed=func(n){return ()=>n;};assert_eq(shadowed(8)(),8);
            const localShadow=func(){const n=10;return ()=>n;};assert_eq(localShadow()(),10);
            const initializer=func(){const n=n+1;return n;};assert_eq(initializer(),5);
            const blockShadow=func(){{const n=20;assert_eq(n,20);}return n;};assert_eq(blockShadow(),4);
            const iter=func(){var result=0;for n in [2,3] {result+=(()=>n)();}return result;};assert_eq(iter(),5);
            const caught=func(){try {throw Error("caught");}catch n {return (()=>n.message)();}};assert_eq(caught(),"caught");
            const callback=()=>7;const w=weak(callback);assert_eq(w.get()(),7);
            assert_eq(w,weak(callback));assert(weak(()=>7).get()==null);
        }
    "#);
    rejects(
        "func f(ref x int){const c=func(){defer{assert_eq(x,9);}const x=9;};c();}func main(){var x=1;f(ref x);}",
        "views must not escape",
    );
    rejects(
        "func f(ref x int){const c=()=>x;}func main(){var x=1;f(ref x);}",
        "views must not escape",
    );
    rejects(
        "func f(ref x int){const c=()=>()=>x;}func main(){var x=1;f(ref x);}",
        "views must not escape",
    );
    rejects(
        "func f(ref x int){const c=func(){const x=x+1;return x;};}func main(){var x=1;f(ref x);}",
        "views must not escape",
    );
}

#[test]
fn weak_backlinks_do_not_retain_and_explicit_strong_cycles_are_not_collected() {
    run(r#"
        func weakBacklink() _ {
            const xs=[];const w=weak(xs);xs.push(w);
            assert_eq(xs[0],w);assert_eq(w.get()[0],w);
            const copy=xs.clone();assert_eq(copy[0],w);
            return w;
        }
        func strongCycle() _ {const xs=[];xs.push(xs);return weak(xs);}
        func main() {
            const expired=weakBacklink();assert(expired.get()==null);
            const retained=strongCycle();assert(retained.get()!=null);
            // Explicitly break the cycle so this test does not itself leak.
            {const owner=retained.get();owner[0]=[];}
            assert(retained.get()==null);
        }
    "#);
}
