//! Synchronous reference callbacks and immutable input snapshots only.
fn run(source: &str) {
    let program = yuz::parser::parse(source).unwrap();
    yuz::runtime::execute(&program).unwrap();
}
#[test]
fn predicates_short_circuit_find_is_nullable_and_fold_has_a_typed_seed() {
    run(r#"
        use std.collection as c;
        func main(){
            const values=[1,2,3];var calls=0;
            const predicate=func(x int)bool{calls+=1;return x==2;};
            assert(c.any(values,predicate));assert_eq(calls,2);
            assert(c.all(values,func(x int)bool{return x>0;}));
            assert_eq(c.find(values,predicate),2);assert_eq(c.find(values,func(x int)bool{return x<0;}),null);
            const joined=c.fold(values,"",func(acc string,x int)string{return acc+std.num.format(x);});assert_eq(joined,"123");
            const empty List[int]=[];assert(!c.any(empty,predicate));assert(c.all(empty,predicate));
            assert_eq(c.find(empty,predicate),null);assert_eq(c.fold(empty,7,func(acc int,x int)int{return acc+x;}),7);
        }
    "#);
}
#[test]
fn sorting_is_stable_and_never_mutates_original_aggregate_values() {
    run(r#"
        use std.collection.sorted as sorted;
        struct Item{key int;id int;}
        func main(){
            const values=[Item{key:2,id:0},Item{key:1,id:1},Item{key:2,id:2},Item{key:1,id:3}];
            const result=sorted(values,func(a Item,b Item)bool{return a.key<b.key;});
            assert_eq(result[0].id,1);assert_eq(result[1].id,3);assert_eq(result[2].id,0);assert_eq(result[3].id,2);
            result[0].key=99;assert_eq(values[1].key,1);
            var growing=[3,1,2];
            const snapshot=sorted(growing,func(a int,b int)bool{growing[0]=99;growing.push(7);return a<b;});
            assert_eq(snapshot,[1,2,3]);assert(growing.len()>3);assert_eq(growing[0],99);
        }
    "#);
}
#[test]
fn callback_errors_propagate_once_and_are_not_replayed() {
    run(r#"
        use std.collection as c;
        func main(){
            var calls=0;
            const fail=func(x int)bool throws{calls+=1;throw Error("predicate");};
            try{c.any([1],fail);panic("unreachable");}catch e{assert_eq(e.message(),"predicate");}
            assert_eq(calls,1);
            const less=func(a int,b int)bool throws{calls+=1;throw Error("compare");};
            try{c.sorted([2,1],less);panic("unreachable");}catch e{assert_eq(e.message(),"compare");}
            assert_eq(calls,2);
        }
    "#);
}
#[test]
fn callback_ref_mode_and_wrong_results_are_rejected_even_for_empty_inputs() {
    for expression in [
        "std.collection.any([],17)",
        "std.collection.sorted([],func(ref a int,b int)bool{return false;})",
        "std.collection.all([],func(x int)int{return 1;})",
    ] {
        let program = yuz::parser::parse(&format!("func main(){{{expression};}}")).unwrap();
        assert!(
            yuz::runtime::execute(&program).is_err(),
            "accepted {expression}"
        );
    }
}

#[test]
fn nullable_and_empty_view_callbacks_do_not_reinfer_type_from_first_value() {
    run(r#"
        use std.collection as c;
        func isNull(x int?)bool{return x==null;}
        func main(){
            const values List[int?]=[null,2,1];
            assert(c.any(values,isNull));assert(c.any(values[:],isNull));
            assert(!c.all(values[1:],isNull));
            const empty View[int?]=values[0:0];assert(!c.any(empty,isNull));
            const sorted=c.sorted(values,func(a int?,b int?)bool{if a==null{return b!=null;}if b==null{return false;}return a<b;});
            assert_eq(sorted[0],null);assert_eq(sorted[1],1);assert_eq(sorted[2],2);
        }
    "#);
}

#[test]
fn sort_permutation_cycles_and_string_snapshot_ownership_are_independent() {
    run(r#"use std.collection as c;func main(){
        const original=["b","c","a","d"];
        const sorted=c.sorted(original,func(a string,b string)bool{return a<b;});
        assert_eq(sorted,["a","b","c","d"]);assert_eq(original,["b","c","a","d"]);
        const reversed=c.sorted([4,3,2,1],func(a int,b int)bool{return a<b;});assert_eq(reversed,[1,2,3,4]);
        const found=c.find(original,func(value string)bool{return value=="a";});assert_eq(found,"a");
    }"#);
}
