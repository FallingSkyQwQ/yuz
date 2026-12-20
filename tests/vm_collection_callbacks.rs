//! Differential bytecode tests for verified standard collection callbacks and
//! `List.map`/`List.filter`.
//!
//! Fixtures stay small and compare checked lowering plus verified VM execution
//! against the reference evaluator. Representative fixtures assert zero live
//! memory receipts after results and aliases drop, including error paths.

use yuz::{
    ast::Diagnostic,
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::{FunctionId, Module},
    },
};

fn compiled(source: &str) -> (yuz::hir::CheckedProgram, Module) {
    let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let module =
        vm::lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    vm::verify::verify(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
    (checked, module)
}

fn parity(source: &str) -> Module {
    let (checked, module) = compiled(source);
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
    let (checked, module) = compiled(source);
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
fn any_all_find_fold_with_named_closures_and_bound_methods() {
    parity(
        r#"
        use std.collection as c;
        struct Threshold {
            limit int;
            calls int;
            func above(value int) bool {
                this.calls += 1;
                return value > this.limit;
            }
            func accumulate(acc int, value int) int {
                this.calls += 1;
                return acc + value;
            }
        }
        func isEven(x int) bool { return x % 2 == 0; }
        func lessInt(a int, b int) bool { return a < b; }
        func identity[T](x T) T { var copy T = x; return copy; }
        func main() int {
            const values = [1, 2, 3, 4];
            var calls = 0;
            const positive = func(x int) bool { calls += 1; return x > 0; };
            assert(c.any(values, positive));
            assert_eq(calls, 1);
            assert(c.all(values, positive));
            assert_eq(calls, 5);
            assert_eq(c.find(values, isEven), 2);
            assert_eq(c.find([1, 3], isEven), null);
            assert_eq(c.find(values, isEven) ?? 0, 2);
            const empty List[int] = [];
            assert(!c.any(empty, positive));
            assert(c.all(empty, positive));
            assert_eq(calls, 5);
            assert_eq(c.find(empty, positive), null);
            assert_eq(c.fold(empty, 7, func(seed int, x int) int { return seed + x; }), 7);
            assert_eq(c.fold(values, 0, func(seed int, x int) int { return seed + x; }), 10);
            assert_eq(
                c.fold(values, "", func(seed string, x int) string {
                    return seed + std.num.format(x);
                }),
                "1234"
            );
            assert_eq(c.sorted([3, 1, 2], lessInt), [1, 2, 3]);
            var threshold = Threshold{limit: 2, calls: 0};
            const above = threshold.above;
            assert(c.any(values, above));
            assert_eq(threshold.calls, 3);
            const accumulate = threshold.accumulate;
            assert_eq(c.fold(values, 0, accumulate), 10);
            assert_eq(threshold.calls, 7);
            const typedIdentity func(int) int = identity;
            assert_eq(
                c.fold([1, 2], 0, func(seed int, x int) int {
                    return seed + typedIdentity(x);
                }),
                3
            );
            std.io.println(threshold.calls);
            return threshold.calls;
        }
        "#,
    );
}

#[test]
fn callbacks_observe_snapshots_and_short_circuit() {
    parity(
        r#"
        use std.collection as c;
        func main() int {
            var xs = [1, 2, 3, 4];
            const view = xs[1..3];
            var seen = 0;
            var calls = 0;
            const predicate = func(x int) bool {
                calls += 1;
                seen = seen * 10 + x;
                xs.push(9);
                xs[0] = 77;
                return x == 3;
            };
            assert(c.any(view, predicate));
            assert_eq(seen, 23);
            assert_eq(calls, 2);
            assert_eq(xs.get(0) ?? -1, 77);
            assert_eq(xs[0], 77);
            assert(xs.len() > 4);

            const found = c.find([10, 20, 30], func(x int) bool {
                xs.push(x);
                return x == 20;
            });
            assert_eq(found, 20);

            var allCalls = 0;
            const allPred = func(x int) bool { allCalls += 1; return x < 3; };
            assert(!c.all(view, allPred));
            assert_eq(allCalls, 2);

            var list = [1, 2, 3];
            var listSeen = 0;
            const grow = func(x int) bool {
                listSeen = listSeen * 10 + x;
                list[0] = 50;
                list.push(9);
                return false;
            };
            assert(!c.any(list, grow));
            assert_eq(listSeen, 123);
            assert_eq(list.get(0) ?? -1, 50);
            assert(list.len() > 3);

            var growing = [3, 1, 2];
            var comparisons = 0;
            const snapshot = c.sorted(growing, func(a int, b int) bool {
                comparisons += 1;
                growing[0] = 99;
                growing.push(7);
                return a < b;
            });
            assert_eq(snapshot, [1, 2, 3]);
            assert_eq(growing.get(0) ?? -1, 99);
            assert(growing.len() > 3);
            assert(comparisons > 0);

            const descending = c.sorted(view, func(a int, b int) bool { return a > b; });
            assert_eq(descending, [3, 2]);
            assert_eq(xs[1], 2);
            std.io.println(listSeen);
            return seen + calls + allCalls;
        }
        "#,
    );
}

#[test]
fn sorted_stability_original_aggregates_and_independent_results() {
    parity_with_memory(
        r#"
        use std.collection.sorted as sorted;
        struct Item { key int; id int; }
        func main() int {
            const values = [
                Item{key:2,id:0},
                Item{key:1,id:1},
                Item{key:2,id:2},
                Item{key:1,id:3}
            ];
            var comparisons = 0;
            const result = sorted(values, func(a Item, b Item) bool {
                comparisons += 1;
                return a.key < b.key;
            });
            assert(comparisons > 0);
            assert_eq(result[0].id, 1);
            assert_eq(result[1].id, 3);
            assert_eq(result[2].id, 0);
            assert_eq(result[3].id, 2);
            result[0].key = 99;
            assert_eq(result[0].key, 99);
            assert_eq(values[1].key, 1);

            const empty List[int] = [];
            var emptyCalls = 0;
            const emptySorted = sorted(empty, func(a int, b int) bool {
                emptyCalls += 1;
                return a < b;
            });
            assert_eq(emptySorted, []);
            assert_eq(emptyCalls, 0);
            const single = sorted([7], func(a int, b int) bool {
                emptyCalls += 1;
                return a < b;
            });
            assert_eq(single, [7]);
            assert_eq(emptyCalls, 0);

            var growing = [3, 1, 2];
            const snapshot = sorted(growing, func(a int, b int) bool {
                growing[0] = 99;
                growing.push(7);
                return a < b;
            });
            assert_eq(snapshot, [1, 2, 3]);
            assert_eq(growing[0], 99);
            assert(growing.len() > 3);

            const ordered = [4, 1, 3, 2];
            const view = ordered[1..4];
            const viewSorted = sorted(view, func(a int, b int) bool { return a < b; });
            assert_eq(viewSorted, [1, 2, 3]);
            assert_eq(ordered, [4, 1, 3, 2]);
            std.io.println(result[0].id + snapshot[1]);
            return result[0].id;
        }
        "#,
    );
}

#[test]
fn callback_errors_propagate_once_without_replay() {
    parity_with_memory(
        r#"
        use std.collection as c;
        func main() int {
            var calls = 0;
            var after = 0;
            const failPred = func(x int) bool throws {
                calls += 1;
                throw Error("predicate");
            };
            try {
                c.any([1, 2, 3], failPred);
                after = 100;
            } catch e {
                assert_eq(e.message(), "predicate");
                after += 1;
            }
            assert_eq(calls, 1);
            try {
                c.all([1], failPred);
                after = 200;
            } catch e {
                assert_eq(e.message(), "predicate");
                after += 1;
            }
            assert_eq(calls, 2);
            try {
                c.find([1], failPred);
                after = 300;
            } catch e {
                assert_eq(e.message(), "predicate");
                after += 1;
            }
            assert_eq(calls, 3);

            var foldCalls = 0;
            const step = func(acc int, x int) int throws {
                foldCalls += 1;
                if x == 2 { throw Error("step"); }
                return acc + x;
            };
            try {
                c.fold([1, 2, 3], 0, step);
                after = 400;
            } catch e {
                assert_eq(e.message(), "step");
                after += 1;
            }
            assert_eq(foldCalls, 2);

            var compares = 0;
            const failLess = func(a int, b int) bool throws {
                compares += 1;
                throw Error("compare");
            };
            try {
                c.sorted([3, 1, 2], failLess);
                after = 500;
            } catch e {
                assert_eq(e.message(), "compare");
                after += 1;
            }
            assert_eq(compares, 1);

            var partial = 0;
            const failAt2 = func(x int) bool throws {
                partial += 1;
                if x == 2 { throw Error("second"); }
                return false;
            };
            try {
                c.any([1, 2, 3], failAt2);
                after = 600;
            } catch e {
                assert_eq(e.message(), "second");
                after += 1;
            }
            assert_eq(partial, 2);
            assert_eq(after, 6);
            std.io.println(after);
            return after;
        }
        "#,
    );
}

#[test]
fn callback_errors_and_defers_cleanup_capture_states() {
    parity_with_memory(
        r#"
        use std.collection as c;
        func main() int {
            var calls = 0;
            var cleaned = 0;
            const guarded = func(x int) bool throws {
                calls += 1;
                defer { cleaned += 1; }
                if x == 2 { throw Error("stop"); }
                return false;
            };
            try {
                c.any([1, 2, 3], guarded);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "stop");
            }
            assert_eq(calls, 2);
            assert_eq(cleaned, 2);

            var normal = 0;
            const step = func(acc int, x int) int {
                defer { normal += 1; }
                return acc + x;
            };
            assert_eq(c.fold([1, 2, 3], 0, step), 6);
            assert_eq(normal, 3);

            var compares = 0;
            var sortedCleaned = 0;
            const less = func(a int, b int) bool throws {
                compares += 1;
                defer { sortedCleaned += 1; }
                throw Error("compare");
            };
            try {
                c.sorted([3, 1, 2], less);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "compare");
            }
            assert_eq(compares, 1);
            assert_eq(sortedCleaned, 1);
            const total = calls + cleaned + normal + sortedCleaned;
            std.io.println(total);
            return total;
        }
        "#,
    );
}

#[test]
fn closure_shared_state_and_nested_calls_from_callbacks() {
    parity(
        r#"
        use std.collection as c;
        func bump(x int) int { return x + 1; }
        func makeAdder(base int) func(int) int {
            return func(x int) int { return base + x; };
        }
        func identity[T](x T) T { var copy T = x; return copy; }
        struct Meter {
            total int;
            func add(value int) int { this.total += value; return value * 2; }
        }
        func main() int {
            var total = 0;
            var order = "";
            const addOne = makeAdder(1);
            const nested = func(x int) int {
                total += x;
                order = order + std.num.format(x);
                return addOne(bump(x));
            };
            assert_eq([1, 2, 3].map(nested), [3, 4, 5]);
            assert_eq(total, 6);
            assert_eq(order, "123");

            const combine = func(seed int, x int) int {
                total += x;
                return seed + addOne(x);
            };
            assert_eq(c.fold([4, 5], 0, combine), 11);
            assert_eq(total, 15);

            assert_eq([7, 8].map(identity), [7, 8]);

            var meter = Meter{total: 0};
            const track = meter.add;
            const kept = [1, 2, 3].filter(func(x int) bool {
                const doubled = track(x);
                return doubled != 4;
            });
            assert_eq(kept, [1, 3]);
            assert_eq(meter.total, 6);

            const log = func(x int) int { std.io.print(x); return x * 10; };
            assert_eq([1, 2].map(log), [10, 20]);
            std.io.println("");
            return total + meter.total;
        }
        "#,
    );
}

#[test]
fn list_map_and_filter_callbacks_and_errors() {
    parity_with_memory(
        r#"
        func twice(x int) int { return x * 2; }
        func positive(x int) bool { return x > 0; }
        func main() int {
            const xs = [-1, 2, 3];
            assert_eq(xs.map(twice), [-2, 4, 6]);
            assert_eq(xs.filter(positive), [2, 3]);
            const empty List[int] = [];
            assert_eq(empty.map(twice), []);
            assert_eq(empty.filter(positive), []);

            var calls = 0;
            const mapped = xs.map(func(x int) int { calls += 1; return x + 10; });
            assert_eq(mapped, [9, 12, 13]);
            assert_eq(calls, 3);
            const filtered = xs.filter(func(x int) bool {
                calls += 1;
                return x != 2;
            });
            assert_eq(filtered, [-1, 3]);
            assert_eq(calls, 6);
            filtered.push(99);
            assert_eq(xs, [-1, 2, 3]);

            var failCalls = 0;
            const failMap = func(x int) int throws {
                failCalls += 1;
                throw Error("map error");
            };
            try {
                xs.map(failMap);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "map error");
            }
            assert_eq(failCalls, 1);

            var failFilterCalls = 0;
            const failFilter = func(x int) bool throws {
                failFilterCalls += 1;
                if x == 2 { throw Error("filter error"); }
                return x > 0;
            };
            try {
                xs.filter(failFilter);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "filter error");
            }
            assert_eq(failFilterCalls, 2);
            std.io.println(calls + failCalls + failFilterCalls);
            return filtered.len();
        }
        "#,
    );
}

#[test]
fn malformed_collection_callback_calls_rejected_before_execution() {
    for expression in [
        "std.collection.any([1], 17)",
        "std.collection.any([1], func(x string) bool { return true; })",
        "std.collection.any([1], func(ref x int) bool { return true; })",
        "std.collection.any([1], func(x int) int { return 1; })",
        "std.collection.all([1], func(x int) string { return \"x\"; })",
        "std.collection.find([1], func(x int) int { return x; })",
        "std.collection.fold([1], \"\", func(acc int, x int) int { return x; })",
        "std.collection.fold([1], 0, func(acc int, x string) int { return acc; })",
        "std.collection.fold([1], 0, func(acc int, x int) bool { return true; })",
        "std.collection.sorted([1], func(a int, b int) int { return a; })",
        "std.collection.sorted([1], func(ref a int, b int) bool { return false; })",
        "std.collection.sorted([\"a\", \"b\"], func(a int, b int) bool { return a < b; })",
        "std.collection.any(1, func(x int) bool { return true; })",
        "std.collection.any([1])",
        "std.collection.any([1], func(x int) bool { return true; }, 2)",
        "std.collection.any[int]([1], func(x int) bool { return true; })",
        "[1].map(17)",
        "[1].map(func(x string) int { return 0; })",
        "[1].map(func(ref x int) int { return x; })",
        "[1].map()",
        "[1].map(func(x int) int { return x; }, 2)",
        "[1].map[int](func(x int) int { return x; })",
        "[1].filter(func(x int) int { return x; })",
        "[1].filter(func(x string) bool { return true; })",
    ] {
        let source = format!("func main(){{try{{{expression};}}catch e{{}}}}");
        assert!(
            yuz::compile_checked(&source).is_err(),
            "accepted {expression}"
        );
    }
    for source in [
        "func main(){const xs=[1];const view=xs[:];std.collection.any(view,func(x string)bool{return true;});}",
        "func main(){const xs=[1];const view=xs[:];std.collection.sorted(view,func(a string,b string)bool{return a<b;});}",
        "func main(){std.collection.any([1],func(x int)bool throws{return true;});}",
        "func main(){[1].map(func(x int)int throws{return x;});}",
        "func main(){[1].filter(func(x int)bool throws{return true;});}",
        "func inc(ref x int) int{return x;}func main(){[1].map(inc);}",
        "func inc(ref x int) bool{return true;}func main(){std.collection.any([1],inc);}",
    ] {
        assert!(yuz::compile_checked(source).is_err(), "accepted {source}");
    }
    let side_effects = "func mark() int { std.io.println(\"must not run\"); return 1; } func main() { const value = mark(); std.collection.any([1], 17); }";
    assert!(yuz::compile_checked(side_effects).is_err());
}

#[test]
fn collection_callback_memory_receipts_release_and_keep_results() {
    for source in [
        r#"use std.collection as c;func main() List[string]{const xs=["b","a"];return c.sorted(xs,func(a string,b string)bool{return a<b;});}"#,
        r#"use std.collection as c;func main() string{const xs=["kept","tail"];return c.find(xs,func(v string)bool{return v=="kept";})??"missing";}"#,
        r#"func main() List[string]{return ["a","b"].map(func(x string)string{return x+"!";});}"#,
        r#"func main() List[string]{return ["a","bb","c"].filter(func(x string)bool{return x!="a";});}"#,
    ] {
        let (checked, module) = compiled(source);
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
        assert!(
            stats.live_allocations() > 0 && stats.live_bytes() > 0,
            "{source}: returned aggregate result must retain receipts"
        );
        let alias = actual.value.clone();
        drop(actual);
        assert!(
            stats.live_allocations() > 0,
            "{source}: alias must still own the returned result"
        );
        drop(alias);
        drop(reference);
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "{source}"
        );
    }
    for source in [
        r#"use std.collection as c;func main() throws{try c.sorted(["b","a"],func(a string,b string)bool throws{throw Error("sort failed");});}"#,
        r#"func main() throws{try [1,2].map(func(x int)int throws{throw Error("map failed");});}"#,
        r#"func main() throws{try [1,2].filter(func(x int)bool throws{throw Error("filter failed");});}"#,
    ] {
        let (checked, module) = compiled(source);
        let stats = MemoryStats::default();
        let vm_error =
            execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap_err();
        let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
        assert_eq!(vm_error.message, reference_error.message, "{source}");
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "{source}"
        );
    }
}

#[test]
fn callback_recursion_and_call_depth_limits() {
    let module = parity(
        r#"
        use std.collection as c;
        func sumDown(n int) int {
            if n <= 0 { return 0; }
            return n + sumDown(n - 1);
        }
        func main() int {
            assert(c.any([1], func(x int) bool { return sumDown(5) == 15; }));
            const total = c.fold([1, 2], 0, func(acc int, x int) int {
                return acc + sumDown(x);
            });
            assert_eq(total, 4);
            assert_eq(c.sorted([3, 1, 2], func(a int, b int) bool { return a < b; }), [1, 2, 3]);
            return total;
        }
        "#,
    );
    let result = execute::execute(&module).unwrap();
    assert!(result.steps > 0);
    assert_eq!(result.value.as_int(), Some(4));

    let source = r#"
        use std.collection as c;
        func down(n int) int {
            if n <= 0 { return 0; }
            return down(n - 1);
        }
        func main() {
            c.any([1], func(x int) bool { return down(x + 100) == 0; });
        }
    "#;
    let (_, module) = compiled(source);
    let stats = MemoryStats::default();
    let options = Options {
        call_depth_limit: Some(8),
        ..Default::default()
    };
    let error = execute::execute_with_memory_stats(&module, &options, &stats).unwrap_err();
    assert!(error.message.contains("call depth"), "{error}");
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn callback_panic_diagnostic_aborts_without_replay_or_catch() {
    struct CleanupWitness(Vec<i64>);
    impl NativeDispatcher for CleanupWitness {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            if module.functions[function as usize].name == "mark" {
                self.0.push(args[0].as_int().unwrap());
                Ok(Some(Value::Unit))
            } else {
                Ok(None)
            }
        }
    }
    let source = r#"
        func mark(n int) {}
        func main() {
            defer { mark(3); }
            try {
                defer { mark(4); }
                std.collection.any([1, 2, 3], func(x int) bool {
                    mark(x);
                    defer { mark(10 + x); }
                    if x == 2 { panic("boom"); }
                    return false;
                });
            } catch e {
                mark(99);
            }
        }
    "#;
    let (checked, module) = compiled(source);
    let stats = MemoryStats::default();
    let mut witness = CleanupWitness(vec![]);
    let error = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    assert!(error.message.contains("boom"), "{error}");
    assert_eq!(witness.0, vec![1, 11, 2, 12, 4, 3]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert!(
        reference_error.message.contains("boom"),
        "{reference_error}"
    );
}

#[test]
fn map_filter_and_collection_callbacks_do_not_enter_native_dispatcher() {
    struct NoNative;
    impl NativeDispatcher for NoNative {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            panic!(
                "managed collection callback entered scalar dispatcher: {}",
                module.functions[function as usize].name
            )
        }
    }
    let source = r#"
        use std.collection as c;
        struct Box {
            base int;
            func off(x int) int { return this.base + x; }
        }
        func positive(x int) bool { return x > 0; }
        func main() {
            const xs = [1, 2, 3];
            assert(c.any(xs, positive));
            assert(c.all(xs, func(x int) bool { return x > 0; }));
            assert_eq(c.find(xs, func(x int) bool { return x == 2; }), 2);
            assert_eq(c.fold(xs, 0, func(acc int, x int) int { return acc + x; }), 6);
            assert_eq(c.sorted([3, 1, 2], func(a int, b int) bool { return a < b; }), [1, 2, 3]);
            assert_eq(xs.map(func(x int) int { return x * 2; }), [2, 4, 6]);
            assert_eq(xs.filter(func(x int) bool { return x != 2; }), [1, 3]);
            var box = Box{base: 10};
            assert_eq(xs.map(box.off), [11, 12, 13]);
            assert_eq(box.base, 10);
            const closure = func(x int) int { return x + 1; };
            assert_eq(xs.map(closure), [2, 3, 4]);
        }
    "#;
    let (_, module) = compiled(source);
    let stats = MemoryStats::default();
    let mut native = NoNative;
    let result = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut native,
        &stats,
    )
    .unwrap();
    assert!(result.stdout.is_empty());
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn find_returns_independent_value_owner() {
    parity_with_memory(
        r#"
        use std.collection as c;
        struct Item { key int; id int; }
        func main() int {
            const values = [Item{key:2,id:0}, Item{key:1,id:1}, Item{key:2,id:2}];
            const found = c.find(values, func(v Item) bool { return v.id == 1; }) ?? Item{key:0,id:0};
            found.key = 99;
            assert_eq(found.key, 99);
            assert_eq(values[1].key, 1);
            assert_eq(values[1].id, 1);

            const arrays = [Array[int,2]([1,2]), Array[int,2]([3,4])];
            const picked = c.find(arrays, func(v Array[int,2]) bool { return v[0] == 3; }) ?? Array[int,2]([0,0]);
            picked[0] = 8;
            assert_eq(arrays[1][0], 3);
            assert_eq(picked[0], 8);

            var rows List[List[int]] = [[1,2],[3,4]];
            const row = c.find(rows, func(v List[int]) bool { return v[0] == 1; }) ?? [];
            rows[0] = [9,9];
            assert_eq(row, [1,2]);
            assert_eq(rows[0], [9,9]);

            const total = found.key + picked[0] + row[0];
            std.io.println(total);
            return total;
        }
        "#,
    );
}
