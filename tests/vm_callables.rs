//! Differential bytecode tests for callable values: named functions, generic
//! specializations, anonymous closures, bound methods, indirect calls, and
//! callable storage.
//!
//! Fixtures stay small and compare verified VM execution against the reference
//! evaluator. Representative programs also assert zero live memory receipts
//! after their results are dropped.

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
fn named_function_values_and_equality() {
    let module = parity(
        r#"
        func add(x int) int { return x + 1; }
        func twice(x int) int { return x * 2; }
        func apply(f func(int) int, x int) int { return f(x); }
        func forward(f func(int) int) func(int) int { return f; }
        func choose() func(int) int { return add; }
        func main() func(int) int {
            const f func(int) int = add;
            assert_eq(f(2), 3);
            assert_eq(f, add);
            assert(f != twice);
            const inferred = add;
            assert_eq(inferred(8), 9);
            const g = forward(f);
            assert_eq(g(4), 5);
            assert_eq(apply(add, 3), 4);
            var missing (func(int) int)? = null;
            assert(missing == null);
            const fallback = missing ?? twice;
            assert_eq(fallback(5), 10);
            var present (func(int) int)? = null;
            present = f;
            if present != null {
                assert_eq(present(5), 6);
            }
            std.io.println(f);
            std.io.println(twice);
            std.io.println(missing);
            return choose();
        }
        "#,
    );
    assert!(module.functions.iter().any(|f| f.name == "main"));
}

#[test]
fn generic_named_function_values_specialize_statically() {
    parity(
        r#"
        func identity[T](x T) T {
            var copy T = x;
            return copy;
        }
        func apply[T](f func(T) T, x T) T { return f(x); }
        func factory[T](x T) func(T) T { return identity; }
        func relay[T](f func(T) T) func(T) T { return f; }
        func chosen() func(int8) int8 { return identity; }
        func main() int8 {
            const narrow func(int8) int8 = identity;
            assert(narrow == identity);
            assert_eq(narrow(7), int8(7));
            assert_eq(identity[int8](8), int8(8));
            assert_eq(apply(identity, 9), 9);
            const callbacks List[func(int8) int8] = [identity];
            assert_eq(callbacks[0](6), int8(6));
            assert_eq(chosen()(8), int8(8));
            assert_eq(factory(int8(3))(4), int8(4));
            const relayed = relay[int8](identity);
            assert_eq(relayed(5), int8(5));
            var nullable (func(int) int)? = null;
            nullable = identity;
            if nullable != null {
                assert_eq(nullable(3), 3);
            }
            std.io.println(narrow);
            return narrow(127);
        }
        "#,
    );
}

#[test]
fn closures_capture_copy_values_snapshots() {
    let module = parity(
        r#"
        struct P { x int; }
        func makeAdder(base int) func(int) int {
            return func(x int) int { return base + x; };
        }
        func makeReader(label string) func() string {
            return func() string { return label; };
        }
        func main() int {
            const seed = 5;
            const text = "hello";
            const p = P{x: 1};
            const fixed = Array[int, 2]([1, 2]);
            const items = [1, 2];
            const readSeed = () => seed;
            const readText = () => text;
            const readP = () => p.x;
            const readFixed = () => fixed[0];
            const readLen = () => items.len();
            const immediate = (() => 7)();
            p.x = 9;
            fixed[0] = 9;
            items.push(3);
            assert_eq(readSeed(), 5);
            assert_eq(readText(), "hello");
            assert_eq(readP(), 1);
            assert_eq(readFixed(), 1);
            assert_eq(readLen(), 3);
            assert_eq(immediate, 7);
            const add5 = makeAdder(5);
            assert_eq(add5(3), 8);
            assert_eq(add5(-2), 3);
            const reader = makeReader("kept");
            assert_eq(reader(), "kept");
            std.io.println(p);
            std.io.println(fixed);
            std.io.println(items);
            return add5(10);
        }
        "#,
    );
    assert!(module.functions.iter().any(|f| f.name == "main"));
}

#[test]
fn closures_share_mutable_cells_across_caller_and_callee() {
    parity(
        r#"
        struct CounterPair {
            bump func() int;
            read func() int;
        }
        func makeCounter() func() int {
            var n = 0;
            return func() int {
                n += 1;
                return n;
            };
        }
        func makePair(start int) CounterPair {
            var n = start;
            return CounterPair{
                bump: func() int { n += 1; return n; },
                read: func() int { return n; },
            };
        }
        func main() {
            var x = 1;
            const bump = func() int { x += 2; return x; };
            const read = () => x;
            assert_eq(read(), 1);
            assert_eq(bump(), 3);
            assert_eq(x, 3);
            x = 10;
            assert_eq(read(), 10);
            assert_eq(bump(), 12);
            assert_eq(x, 12);

            const counter = makeCounter();
            const alias = counter;
            assert(counter == alias);
            assert_eq(counter(), 1);
            assert_eq(alias(), 2);
            assert_eq(counter(), 3);
            std.io.println(counter);

            const pair = makePair(10);
            assert_eq(pair.read(), 10);
            assert_eq(pair.bump(), 11);
            assert_eq(pair.read(), 11);
            assert_eq(pair.bump(), 12);
            assert_eq(pair.read(), 12);
            std.io.println(x + pair.read());
        }
        "#,
    );
}

#[test]
fn closures_nested_shadowing_and_higher_order_returns() {
    parity(
        r#"
        func apply(f func(int) int, x int) int { return f(x); }
        func twice(f func(int) int) func(int) int {
            return func(x int) int { return f(f(x)); };
        }
        func relay[T](f func(T) T) func(T) T { return f; }
        func makeChain(base int) func(int) func(int) int {
            const offset = base + 10;
            return func(x int) func(int) int {
                const local = offset + x;
                return func(y int) int { return local + y; };
            };
        }
        func main() {
            const chain = makeChain(1);
            const step = chain(2);
            assert_eq(step(3), 16);
            assert_eq(step(4), 17);

            const addOne = func(x int) int { return x + 1; };
            assert_eq(apply(addOne, 4), 5);
            const composed = twice(addOne);
            assert_eq(composed(2), 4);
            assert_eq(twice(addOne)(5), 7);
            const relayed = relay[int](addOne);
            assert_eq(relayed(9), 10);

            const shadowed = func(n int) func() int {
                return func() int { return n; };
            };
            assert_eq(shadowed(8)(), 8);
            const localShadow = func() func() int {
                const n = 10;
                return func() int { return n; };
            };
            assert_eq(localShadow()(), 10);
            const blockShadow = func() int {
                const n = 20;
                {
                    const n = 30;
                    assert_eq(n, 30);
                }
                return n;
            };
            assert_eq(blockShadow(), 20);

            const localStep = func(x int) int { return x + 1; };
            {
                const localStep = func(x int) int { return x * 2; };
                assert_eq(localStep(3), 6);
            }
            assert_eq(localStep(3), 4);
        }
        "#,
    );
}

#[test]
fn closures_errors_defer_and_cleanup() {
    let module = parity_with_memory(
        r#"
        func relay(f func(int) int throws, x int) int throws {
            return try f(x);
        }
        func main() {
            var runs = 0;
            const f func(int) int throws = func(x int) int throws {
                defer { runs += 1; }
                if x < 0 { throw Error("negative"); }
                return x * 2;
            };
            try { assert_eq(f(3), 6); } catch e { panic("unexpected"); }
            assert_eq(runs, 1);
            try {
                f(-1);
            } catch e {
                assert_eq(e.message(), "negative");
            }
            assert_eq(runs, 2);
            try {
                relay(f, -2);
            } catch e {
                assert_eq(e.message(), "negative");
            }
            assert_eq(runs, 3);

            var local = 1;
            const snapshot = func() int {
                defer { local += 10; }
                return local;
            };
            assert_eq(snapshot(), 1);
            assert_eq(local, 11);

            var calls = 0;
            const bomb func(int) int throws = func(x int) int throws {
                calls += 1;
                defer { calls += 100; }
                throw Error("stop");
            };
            try {
                relay(bomb, 1);
            } catch e {
                assert_eq(e.message(), "stop");
            }
            assert_eq(calls, 101);
            std.io.println(runs + local + calls);
        }
        "#,
    );
    assert!(module.functions.iter().any(|f| f.name == "main"));
}

#[test]
fn bound_method_values_mutate_receiver_and_keep_generic_identity() {
    parity(
        r#"
        struct Counter {
            value int;
            func get() int { return this.value; }
            func add(x int) int { this.value += x; return this.value; }
            func id[T](x T) T { return x; }
        }
        struct Outer { box Counter; }
        func apply(f func(int) int, x int) int { return f(x); }
        func relay(f func(int) int) func(int) int { return f; }
        func relayGet(f func() int) func() int { return f; }
        func applyGeneric[T](f func(T) T, x T) T { return f(x); }
        func main() int {
            var box = Counter{value: 1};
            const get = box.get;
            const add = box.add;
            const alias = add;
            assert_eq(get(), 1);
            assert_eq(add(4), 5);
            assert_eq(box.value, 5);
            assert_eq(alias(2), 7);
            assert_eq(box.value, 7);
            const bound func(int) int = box.add;
            assert_eq(apply(bound, 3), 10);
            assert_eq(box.value, 10);
            const relayed = relayGet(get);
            assert_eq(relayed(), 10);

            const generic func(int8) int8 = box.id;
            assert_eq(generic(9), int8(9));
            assert_eq(applyGeneric(box.id, int8(2)), int8(2));

            var outer = Outer{box: Counter{value: 20}};
            const outerAdd = outer.box.add;
            assert_eq(outerAdd(5), 25);
            assert_eq(outer.box.value, 25);
            assert_eq(outer.box.get(), 25);

            var list = [Counter{value: 1}, Counter{value: 2}];
            const secondAdd = list[1].add;
            assert_eq(secondAdd(5), 7);
            assert_eq(list[1].value, 7);
            assert_eq(list[0].value, 1);

            const tempAdd = Counter{value: 100}.add;
            assert_eq(tempAdd(1), 101);
            assert_eq(tempAdd(2), 102);

            std.io.println(get);
            std.io.println(box);
            std.io.println(outer);
            std.io.println(list);
            return get();
        }
        "#,
    );
}

#[test]
fn callable_values_stored_in_lists_arrays_structs_and_nullables() {
    parity_with_memory(
        r#"
        struct Handlers {
            first func(int) int;
            second func(int) int;
        }
        struct Box {
            value int;
            func add(n int) int { this.value += n; return this.value; }
        }
        func plusOne(x int) int { return x + 1; }
        func main() {
            const add = func(x int) int { return x + 3; };
            var box = Box{value: 5};
            const list List[func(int) int] = [plusOne, add, box.add];
            assert_eq(list[0](1), 2);
            assert_eq(list[1](1), 4);
            assert_eq(list[2](1), 6);
            assert_eq(box.value, 6);

            const fixed = Array[func(int) int, 2]([plusOne, add]);
            assert_eq(fixed[0](4), 5);
            assert_eq(fixed[1](4), 7);

            const handlers = Handlers{first: plusOne, second: add};
            assert_eq(handlers.first(5), 6);
            assert_eq(handlers.second(5), 8);

            var maybe (func(int) int)? = null;
            assert(maybe == null);
            maybe = handlers.second;
            if maybe != null {
                assert_eq(maybe(6), 9);
            }
            maybe = null;
            const fallback = maybe ?? plusOne;
            assert_eq(fallback(9), 10);
            std.io.println(list[1](2));
            std.io.println(box);
        }
        "#,
    );
}

#[test]
fn callable_indirect_recursion_and_higher_order_behavior() {
    parity(
        r#"
        func fact(n int) int {
            if n <= 1 { return 1; }
            return n * fact(n - 1);
        }
        func applyTwice(f func(int) int, x int) int { return f(f(x)); }
        func repeat(f func(int) int, n int, x int) int {
            var result = x;
            var i = 0;
            while i < n {
                result = f(result);
                i += 1;
            }
            return result;
        }
        func sumWith(n int, f func(int) int) int {
            if n == 0 { return f(0); }
            return f(n) + sumWith(n - 1, f);
        }
        func main() int {
            const f func(int) int = fact;
            assert_eq(f(5), 120);
            assert_eq(fact(4), 24);
            const inc = func(x int) int { return x + 1; };
            assert_eq(applyTwice(inc, 1), 3);
            assert_eq(applyTwice(f, 3), 720);
            assert_eq(repeat(inc, 3, 0), 3);
            const twice = func(x int) int { return x * 2; };
            assert_eq(sumWith(3, twice), 12);
            const ops List[func(int) int] = [inc, twice];
            var value = 4;
            for op in ops {
                value = op(value);
            }
            assert_eq(value, 10);
            std.io.println(value);
            return applyTwice(f, 2);
        }
        "#,
    );
}

#[test]
fn callable_memory_receipts_release_after_last_owner() {
    parity_with_memory(
        r#"
        struct Tagged { label string; }
        struct Box {
            name string;
            value int;
            func add(n int) int { this.value += n; return this.value; }
            func label() string { return this.name; }
        }
        func makeReader() func() string {
            const tag = Tagged{label: "captured"};
            const fixed = Array[string, 2](["a", "b"]);
            const list = ["x", "y"];
            return func() string { return tag.label + fixed[1] + list[0]; };
        }
        func main() {
            var box = Box{name: "box", value: 1};
            const add = box.add;
            const labelFn = box.label;
            const reader = makeReader();
            assert_eq(add(2), 3);
            assert_eq(labelFn(), "box");
            assert_eq(reader(), "capturedbx");
            const callbacks List[func() string] = [labelFn, reader];
            assert_eq(callbacks[0](), "box");
            assert_eq(callbacks[1](), "capturedbx");
            std.io.println(box);
        }
        "#,
    );
}

#[test]
fn returned_closure_keeps_captures_until_result_drop() {
    let source = r#"
        struct Tagged { label string; }
        func main() func() string {
            const values = ["kept", "tail"];
            const tag = Tagged{label: "tagged"};
            const fixed = Array[string, 2](["a", "b"]);
            return func() string { return tag.label + fixed[0] + values[0]; };
        }
    "#;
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
    assert!(
        stats.live_allocations() > 0 && stats.live_bytes() > 0,
        "returned closure must retain its captured allocations"
    );
    drop(actual);
    drop(reference);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "{source}"
    );
}

#[test]
fn closure_and_bound_method_ref_parameters_if_admitted() {
    parity(
        r#"
        struct Box {
            x int;
            func copyFrom(ref other Box) { this.x = other.x; }
            func addFrom(ref target int, n int) int {
                target += this.x + n;
                return target;
            }
        }
        func inc(ref x int) { x += 1; }
        func apply(f func(ref int), ref x int) { f(ref x); }
        func makeRef() func(ref int) { return inc; }
        func main() {
            var n = 1;
            const f func(ref int) = inc;
            f(ref n);
            const anon func(ref int) = func(ref v int) { v += 1; };
            anon(ref n);
            apply(f, ref n);
            makeRef()(ref n);
            assert_eq(n, 5);

            var box = Box{x: 4};
            const addFrom = box.addFrom;
            var target = 2;
            assert_eq(addFrom(ref target, 3), 9);
            assert_eq(target, 9);
            assert_eq(box.x, 4);

            const copyFrom = box.copyFrom;
            var other = Box{x: 7};
            copyFrom(ref other);
            assert_eq(box.x, 7);
            assert_eq(other.x, 7);

            var list = [1, 2];
            assert_eq(addFrom(ref list[1], 0), 9);
            assert_eq(list[1], 9);
            assert_eq(list[0], 1);

            var holder = Box{x: 3};
            copyFrom(ref holder);
            assert_eq(box.x, 3);
            std.io.println(n);
            std.io.println(target);
            std.io.println(box);
            std.io.println(other);
            std.io.println(list);
        }
        "#,
    );
}
