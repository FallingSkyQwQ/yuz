//! Differential bytecode tests for verified `Weak[List[T]]` and
//! `Weak[View[T]]` handles.
//!
//! Every fixture stays small and compares verified VM execution against the
//! reference runtime. Memory receipts are checked on representative cases.

use yuz::vm::{
    self,
    execute::{self, MemoryStats, Options},
    ir::Module,
};

fn parity(source: &str) -> Module {
    let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let module =
        vm::lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    vm::verify::verify(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let actual = execute::execute(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference =
        yuz::runtime::execute(checked.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
    assert_eq!(actual.stdout, reference.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    module
}

fn parity_with_memory(source: &str) -> Module {
    let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let module =
        vm::lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    vm::verify::verify(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats)
        .unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference =
        yuz::runtime::execute(checked.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
    assert_eq!(actual.stdout, reference.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    drop(actual);
    drop(reference);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "{source}"
    );
    module
}

#[test]
fn weak_list_upgrades_aliases_clones_and_expires() {
    parity_with_memory(
        r#"
        func expired() Weak[List[int]] {
            const value=[1];
            return weak(value);
        }
        func main() {
            const dead=expired();
            assert(dead.get()==null);
            assert(weak([1]).get()==null);
            var value List[int]=[3];
            const alias=value;
            const w Weak[List[int]]=weak(value);
            assert_eq(w,weak(alias));
            assert_eq(w.clone(),w);
            value=[9];
            assert_eq(w.get(),[3]);
            alias.push(4);
            assert_eq(w.get(),[3,4]);
            const upgrade=w.get()??[];
            assert_eq(upgrade,[3,4]);
            upgrade.push(5);
            assert_eq(alias,[3,4,5]);
            assert_eq(w.get(),[3,4,5]);
            const cloned=[w].clone();
            assert_eq(cloned[0],w);
            std.io.println(w.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_list_follows_shared_header_and_rebind_does_not_retarget() {
    parity(
        r#"
        func main() {
            var value List[int]=[3];
            const alias=value;
            const w=weak(value);
            assert_eq(w,weak(alias));
            value.push(4);
            assert_eq(w.get(),[3,4]);
            assert_eq(alias,[3,4]);
            alias[0]=5;
            assert_eq(w.get(),[5,4]);
            const upgraded=w.get()??[];
            assert_eq(upgraded,[5,4]);
            upgraded.push(6);
            assert_eq(value,[5,4,6]);
            assert_eq(alias,[5,4,6]);
            assert_eq(w.get(),[5,4,6]);
            value=[9];
            assert_eq(w.get(),[5,4,6]);
            assert_eq(alias,[5,4,6]);
            alias.push(7);
            assert_eq(w.get(),[5,4,6,7]);
            assert_eq(w,weak(alias));
            std.io.println(w.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_view_tracks_exact_backing_and_range() {
    parity(
        r#"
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
            keeper[0]=5;
            assert_eq(viewWeak.get(),[5,3][..]);
            keeper=[0];
            assert(viewWeak.get()==null);
            std.io.println(keeper);
        }
        "#,
    );
}

#[test]
fn weak_array_view_and_empty_view_expiry() {
    parity(
        r#"
        func main() {
            var array=Array[int,3]([4,5,6]);
            const av=weak(array[1..3]);
            assert_eq(av.get(),[5,6][..]);
            assert_eq(av,weak(array[1..3]));
            assert(av!=weak(array[0..2]));
            array[1]=8;
            assert_eq(av.get(),[8,6][..]);
            var empty View[int]=[];
            const ew=weak(empty);
            assert(ew.get()!=null);
            assert_eq(ew.get(),empty[:]);
            empty=[1];
            assert(ew.get()==null);
            assert(ew!=weak(empty));
            std.io.println(array);
        }
        "#,
    );
}

#[test]
fn weak_in_struct_fields_lists_arrays_and_nullables() {
    parity(
        r#"
        struct Holder {
            probe Weak[List[int]];
        }
        struct ViewHolder {
            probe Weak[View[int]];
        }
        func make() Holder {
            const local=[7];
            return Holder{probe:weak(local)};
        }
        func main() {
            const gone=make();
            assert(gone.probe.get()==null);
            var values=[1,2,3];
            const h=Holder{probe:weak(values)};
            const copy=h;
            assert_eq(copy.probe,h.probe);
            assert_eq(h.probe.get(),[1,2,3]);
            const probes List[Weak[List[int]]]=[weak(values),weak([9])];
            assert_eq(probes[0].get(),[1,2,3]);
            assert(probes[1].get()==null);
            const cloned=probes.clone();
            assert_eq(cloned[0],probes[0]);
            const arrayProbes=Array[Weak[List[int]],2]([weak(values),weak([8])]);
            assert_eq(arrayProbes[0].get(),[1,2,3]);
            assert(arrayProbes[1].get()==null);
            const maybe Weak[List[int]]?=h.probe;
            const current=maybe??weak([0]);
            assert_eq(current,h.probe);
            assert_eq(current.get(),[1,2,3]);
            values.push(4);
            assert_eq(copy.probe.get(),[1,2,3,4]);
            const vh=ViewHolder{probe:weak(values[1..3])};
            assert_eq(vh.probe.get(),[2,3][..]);
            std.io.println(copy.probe.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_equality_distinguishes_ranges_and_target_headers() {
    parity(
        r#"
        func expiredPair() List[Weak[List[int]]] {
            const local=[1];
            const w=weak(local);
            return [w,w.clone()];
        }
        func main() {
            const a=[1,2,3];
            const b=[1,2,3];
            const wa=weak(a);
            const wb=weak(b);
            const alias=a;
            assert_eq(wa,weak(a));
            assert_eq(wa,weak(alias));
            assert(wa!=wb);
            assert(wa!=weak([1,2,3]));
            assert_eq(weak(a[0..2]),weak(a[0..2]));
            assert(weak(a[0..2])!=weak(a[1..3]));
            assert(weak(a[0..2])!=weak(a[0..1]));
            assert(weak(a[..])!=weak(a[1..3]));
            const dead=expiredPair();
            assert(dead[0].get()==null);
            assert(dead[1].get()==null);
            assert_eq(dead[0],dead[1]);
            std.io.println(wa.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_get_and_nullable_coalescing() {
    parity(
        r#"
        func main() {
            var values=[1,2];
            const w=weak(values);
            const current=w.get()??[];
            assert_eq(current,[1,2]);
            current.push(3);
            assert_eq(values,[1,2,3]);
            assert(w.get()!=null);
            if w.get()!=null {
                const up=w.get();
                assert_eq(up??[],[1,2,3]);
            }
            const missing=weak([5]);
            const fallback=missing.get()??[9];
            assert_eq(fallback,[9]);
            const absent Weak[List[int]]?=null;
            const chosen=absent??w;
            assert_eq(chosen,w);
            const fromAbsent=chosen.get()??[];
            assert_eq(fromAbsent,[1,2,3]);
            values.push(4);
            assert_eq(w.get()??[],[1,2,3,4]);
            std.io.println(w.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_list_and_view_in_generic_helpers() {
    parity(
        r#"
        func link[T](value List[T]) Weak[List[T]] {
            return weak(value);
        }
        func viewLink[T](value View[T]) Weak[View[T]] {
            return weak(value);
        }
        func main() {
            const values=[1,2,3];
            const w=link(values);
            assert_eq(w,weak(values));
            assert_eq(w.get(),[1,2,3]);
            const v=viewLink(values[1..3]);
            assert_eq(v,weak(values[1..3]));
            assert_eq(v.get(),[2,3][..]);
            const s=link[int](values);
            assert_eq(s,w);
            const ints=[4,5];
            const typed Weak[List[int]]=link(ints);
            assert_eq(typed.get(),[4,5]);
            std.io.println(typed.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_receipts_release_even_with_live_weak_handle() {
    parity_with_memory(
        r#"
        func expired() Weak[List[int]] {
            const value=[1];
            return weak(value);
        }
        func expiredView() Weak[View[int]] {
            const value=[1,2];
            return weak(value[0..2]);
        }
        func main() {
            const dead=expired();
            assert(dead.get()==null);
            const deadView=expiredView();
            assert(deadView.get()==null);
            const temporary=weak([1,2]);
            assert(temporary.get()==null);
            const xs=[3,4];
            const live=weak(xs);
            assert_eq(live.get(),[3,4]);
            assert_eq(live,weak(xs));
            std.io.println(live.get()??[]);
        }
        "#,
    );
}

#[test]
fn weak_anonymous_closure_uses_callable_weak_vm_abi() {
    let source = "func main(){const f=()=>7;const w=weak(f);var current=w.get();if current!=null{assert_eq(current(),7);std.io.println(current());}}";
    let module = parity(source);
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(result.stdout, "7\n");
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
