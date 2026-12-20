//! Differential bytecode tests for verified interface dynamic dispatch.
//!
//! Fixtures stay small and compare checked lowering plus verified VM execution
//! against the reference evaluator. Representative programs assert zero live
//! memory receipts after their results are dropped, including error paths.

use yuz::{
    ast::{Diagnostic, Span},
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::{FORMAT_VERSION, FunctionId, Module, Op},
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
fn interface_dispatch_across_multiple_implementors_and_interfaces() {
    parity(
        r#"
        interface Named {
            func name() string;
            func weight(base int) int;
        }
        interface Scored {
            func weight(base int) int;
            func label() string;
        }
        struct Alpha impl Named {
            value int;
            func name() string { return "alpha"; }
            func weight(base int) int { return base + this.value; }
        }
        struct Beta impl Named, Scored {
            value int;
            func name() string { return "beta"; }
            func weight(base int) int { return base * this.value; }
            func label() string { return this.name() + "!"; }
        }
        func read(value Named) string {
            return value.name() + ":" + std.num.format(value.weight(3));
        }
        func score(value Scored) string {
            return value.label() + ":" + std.num.format(value.weight(2));
        }
        func main() {
            const alpha Named = Alpha{value: 4};
            const beta Scored = Beta{value: 5};
            assert_eq(read(alpha), "alpha:7");
            assert_eq(score(beta), "beta!:10");
            assert_eq(alpha.weight(10), 14);
            assert_eq(beta.weight(4), 20);
            const relayed Named = Beta{value: 2};
            assert_eq(read(relayed), "beta:6");
            std.io.println(read(alpha));
            std.io.println(score(beta));
        }
        "#,
    );
}

#[test]
fn interface_values_in_fields_lists_arrays_and_nullables() {
    parity_with_memory(
        r#"
        interface Item {
            func value() int;
            func bump(n int) int;
        }
        struct A impl Item {
            x int;
            func value() int { return this.x; }
            func bump(n int) int {
                this.x += n;
                return this.x;
            }
        }
        struct B impl Item {
            x int;
            data List[int];
            func value() int { return this.x + this.data[0]; }
            func bump(n int) int {
                this.x += n;
                this.data[0] += 1;
                return this.value();
            }
        }
        struct Holder {
            item Item;
            items List[Item];
            fixed Array[Item,2];
        }
        func firstValue(items List[Item]) int {
            return items[0].value();
        }
        func main() {
            var holder = Holder{
                item: A{x: 1},
                items: [A{x: 2}, B{x: 3, data: [4]}],
                fixed: Array[Item,2]([A{x: 4}, B{x: 5, data: [6]}]),
            };
            assert_eq(holder.item.value(), 1);
            assert_eq(holder.item.bump(2), 3);
            assert_eq(holder.items[1].value(), 7);
            assert_eq(holder.fixed[0].value(), 4);

            const snapshot = holder;
            assert_eq(holder.item.bump(1), 4);
            assert_eq(snapshot.item.value(), 3);
            assert_eq(holder.items[0].bump(5), 7);
            assert_eq(snapshot.items[0].value(), 7);
            assert_eq(holder.fixed[0].bump(3), 7);
            assert_eq(snapshot.fixed[0].value(), 4);
            assert_eq(holder.fixed[1].bump(1), 13);
            assert_eq(snapshot.fixed[1].value(), 12);
            assert_eq(holder.fixed[1].value(), 13);
            assert_eq(firstValue(holder.items), 7);

            var maybe Item? = null;
            assert(maybe == null);
            maybe = B{x: 2, data: [3]};
            if maybe != null {
                assert_eq(maybe.value(), 5);
                assert_eq(maybe.bump(1), 7);
            }
            const fallback = maybe ?? A{x: 9};
            assert_eq(fallback.value(), 7);
            maybe = null;
            const chosen = maybe ?? A{x: 9};
            assert_eq(chosen.value(), 9);
            std.io.println(holder);
            std.io.println(snapshot);
            std.io.println(fallback);
        }
        "#,
    );
}

#[test]
fn interface_methods_mutate_receiver_with_value_and_shared_semantics() {
    parity(
        r#"
        interface Counter {
            func bump(n int) int;
            func read() int;
            func addTo(ref target int, n int) int;
            func twice(n int) int;
        }
        struct Pair {
            x int;
        }
        struct Cell impl Counter {
            count int;
            pair Pair;
            arr Array[int,2];
            list List[int];
            func bump(n int) int {
                this.count += n;
                this.pair.x += n;
                this.arr[0] += n;
                this.list[0] += n;
                return this.count;
            }
            func read() int {
                return this.count + this.pair.x + this.arr[0] + this.list[0];
            }
            func addTo(ref target int, n int) int {
                this.bump(n);
                target += this.count;
                return target;
            }
            func twice(n int) int {
                this.bump(n);
                this.bump(n);
                return this.count;
            }
        }
        func bumpParam(value Counter) int {
            return value.bump(5);
        }
        func relay(value Counter, ref target int) int {
            return value.addTo(ref target, 2);
        }
        func main() {
            var value Counter = Cell{
                count: 1,
                pair: Pair{x: 2},
                arr: Array[int,2]([3, 4]),
                list: [5, 6],
            };
            assert_eq(value.read(), 11);
            var copy = value;
            assert_eq(value.bump(2), 3);
            assert_eq(value.read(), 19);
            assert_eq(copy.read(), 13);
            assert_eq(copy.bump(1), 2);
            assert_eq(copy.read(), 17);
            assert_eq(value.read(), 20);

            var total = 10;
            assert_eq(value.addTo(ref total, 1), 14);
            assert_eq(total, 14);
            assert_eq(value.twice(2), 8);
            assert_eq(value.read(), 40);
            assert_eq(copy.read(), 22);

            var routed = 5;
            assert_eq(relay(value, ref routed), 15);
            assert_eq(routed, 15);

            var local = Cell{
                count: 1,
                pair: Pair{x: 2},
                arr: Array[int,2]([3, 4]),
                list: [5],
            };
            assert_eq(bumpParam(local), 6);
            assert_eq(local.count, 1);
            assert_eq(local.pair.x, 2);
            assert_eq(local.arr[0], 3);
            assert_eq(local.list[0], 10);
            std.io.println(value);
            std.io.println(copy);
            std.io.println(local);
        }
        "#,
    );
}

#[test]
fn throws_interface_methods_try_catch_defer_cleanup() {
    parity_with_memory(
        r#"
        interface Worker {
            func run(n int) int throws;
            func safe(n int) int;
            func total() int;
        }
        struct Failing impl Worker {
            count int;
            func run(n int) int throws {
                defer { this.count += 1; }
                if n < 0 {
                    defer { this.count += 10; }
                    throw Error("negative");
                }
                return n * 2;
            }
            func safe(n int) int {
                this.count += n;
                return this.count;
            }
            func total() int { return this.count; }
        }
        struct Steady impl Worker {
            count int;
            func run(n int) int throws {
                this.count += n;
                return n + this.count;
            }
            func safe(n int) int {
                this.count += 1;
                return this.count;
            }
            func total() int { return this.count; }
        }
        func launch(worker Worker, n int) int throws {
            defer { std.io.print("L"); }
            return try worker.run(n);
        }
        func main() {
            var failing Worker = Failing{count: 0};
            try {
                assert_eq(failing.run(3), 6);
            } catch e {
                panic("unexpected");
            }
            assert_eq(failing.total(), 1);
            try {
                failing.run(-1);
                assert(false);
            } catch e {
                assert_eq(e.message(), "negative");
            }
            assert_eq(failing.total(), 12);
            assert_eq(failing.safe(2), 14);

            var steady Worker = Steady{count: 0};
            try {
                assert_eq(steady.run(4), 8);
            } catch e {
                panic("unexpected");
            }
            assert_eq(steady.total(), 4);
            try {
                assert_eq(launch(steady, 3), 10);
                launch(failing, -2);
                assert(false);
            } catch e {
                assert_eq(e.message(), "negative");
            }
            assert_eq(failing.total(), 14);
            assert_eq(steady.total(), 4);
            std.io.print("D");
            std.io.println(failing.total() + steady.total());
        }
        "#,
    );
}

#[test]
fn generic_interface_constraints_and_helpers() {
    parity(
        r#"
        interface Label {
            func text() string;
        }
        interface Tag[T] {
            func value() T;
        }
        struct A impl Label {
            name string;
            func text() string { return "A:" + this.name; }
        }
        struct B impl Label {
            name string;
            func text() string { return "B:" + this.name; }
        }
        struct Number impl Tag[int] {
            item int;
            func value() int { return this.item; }
        }
        struct Text impl Tag[string] {
            item string;
            func value() string { return this.item; }
        }
        struct BoxedLabel[T Label] {
            item T;
            func render() string { return this.item.text(); }
        }
        func describe[T Label](value T) string { return value.text(); }
        func prefix[T Label](value T, pre string) string {
            return pre + describe(value);
        }
        func passLabel[T Label](value T) Label { return value; }
        func passAny[T](value T) T { return value; }
        func readTag[T](value Tag[T]) T { return value.value(); }
        func choose(flag bool) Label {
            if flag { return A{name: "yes"}; }
            return B{name: "no"};
        }
        func main() {
            assert_eq(describe(A{name: "a"}), "A:a");
            assert_eq(prefix(B{name: "b"}, ">"), ">B:b");
            const label Label = passLabel(B{name: "c"});
            assert_eq(label.text(), "B:c");
            assert_eq(passAny(label).text(), "B:c");
            assert_eq(passAny[Label](label).text(), "B:c");
            assert_eq(readTag(Number{item: 7}), 7);
            assert_eq(readTag[string](Text{item: "ok"}), "ok");
            const boxed = BoxedLabel{item: A{name: "box"}};
            assert_eq(boxed.render(), "A:box");
            assert_eq(choose(true).text(), "A:yes");
            assert_eq(choose(false).text(), "B:no");
            std.io.println(describe(choose(true)));
            std.io.println(readTag[string](Text{item: "printed"}));
        }
        "#,
    );
}

#[test]
fn interface_values_from_bound_methods_and_collection_callbacks() {
    parity(
        r#"
        interface Transform {
            func apply(n int) int;
            func count() int;
        }
        struct Adder impl Transform {
            delta int;
            calls int;
            func apply(n int) int {
                this.calls += 1;
                return n + this.delta;
            }
            func count() int { return this.calls; }
        }
        struct Holder {
            worker Transform;
        }
        func call(f func(int) int, x int) int { return f(x); }
        func main() {
            var adder Transform = Adder{delta: 3, calls: 0};
            const bound = adder.apply;
            assert_eq(bound(4), 7);
            assert_eq(bound(5), 8);
            assert_eq(adder.count(), 2);
            const mapped = [1, 2, 3].map(bound);
            assert_eq(mapped, [4, 5, 6]);
            assert_eq(adder.count(), 5);
            assert_eq(call(bound, 10), 13);
            assert_eq(adder.count(), 6);
            const viaCallback = [1, 2, 3].map(func(x int) int {
                return adder.apply(x);
            });
            assert_eq(viaCallback, [4, 5, 6]);
            assert_eq(adder.count(), 9);

            var holder = Holder{worker: Adder{delta: 2, calls: 0}};
            const held = holder.worker.apply;
            assert_eq(held(5), 7);
            assert_eq(holder.worker.count(), 1);
            std.io.println(adder.count());
            std.io.println(mapped);
        }
        "#,
    );
}

#[test]
fn interface_equality_formatting_and_printing() {
    parity(
        r#"
        interface Shape {
            func tag() string;
            func area() int;
        }
        struct Rect impl Shape {
            w int;
            h int;
            func tag() string { return "rect"; }
            func area() int { return this.w * this.h; }
        }
        struct Square impl Shape {
            side int;
            func tag() string { return "square"; }
            func area() int { return this.side * this.side; }
        }
        struct Pairing {
            first Shape;
            second Shape;
            labels List[Shape];
        }
        func main() {
            const r1 Shape = Rect{w: 2, h: 3};
            const r2 Shape = Rect{w: 2, h: 3};
            const r3 Shape = Rect{w: 2, h: 4};
            const sq Shape = Square{side: 3};
            assert_eq(r1, r2);
            assert_eq(r1, Rect{w: 2, h: 3});
            assert(r1 != r3);
            assert(r1 != sq);
            assert_eq(r1.area(), 6);
            assert_eq(sq.area(), 9);

            const l1 List[Shape] = [r1, sq];
            const l2 List[Shape] = [r2, Square{side: 3}];
            const l3 List[Shape] = [r1, Rect{w: 2, h: 3}];
            assert_eq(l1, l2);
            assert(l1 != l3);

            const p1 = Pairing{first: r1, second: sq, labels: [r2]};
            const p2 = Pairing{first: Rect{w: 2, h: 3}, second: sq, labels: [r1]};
            assert_eq(p1, p2);
            assert(p1 != Pairing{first: r1, second: Rect{w: 2, h: 3}, labels: [r1]});

            var missing Shape? = null;
            assert(missing == null);
            std.io.println(missing);
            missing = sq;
            assert(missing != null);
            if missing != null {
                assert_eq(missing, sq);
            }
            std.io.println(r1);
            std.io.println(sq);
            std.io.println(missing);
            std.io.println(l1);
            std.io.println(p1);
        }
        "#,
    );
}

#[test]
fn interface_recursive_dispatch_and_higher_order() {
    parity(
        r#"
        interface Node {
            func evaluate(n int, peer Node) int;
            func pipeline(n int, f func(int) int) int;
        }
        struct Odd impl Node {
            func evaluate(n int, peer Node) int {
                if n <= 0 { return 0; }
                return 10 + peer.evaluate(n - 1, this);
            }
            func pipeline(n int, f func(int) int) int {
                if n <= 0 { return f(n); }
                return f(n) + this.pipeline(n - 1, f);
            }
        }
        struct Even impl Node {
            func evaluate(n int, peer Node) int {
                if n <= 0 { return 1; }
                return 100 + peer.evaluate(n - 1, this);
            }
            func pipeline(n int, f func(int) int) int {
                return f(n * 2);
            }
        }
        func inc(x int) int { return x + 1; }
        func runPeer(node Node, n int) int {
            return node.evaluate(n, node);
        }
        func runMixed(node Node, peer Node, n int) int {
            return node.evaluate(n, peer);
        }
        func main() {
            const odd Node = Odd{};
            const even Node = Even{};
            assert_eq(runMixed(odd, even, 3), 121);
            assert_eq(runMixed(even, odd, 2), 111);
            assert_eq(runPeer(odd, 0), 0);
            assert_eq(runPeer(even, 0), 1);
            assert_eq(runPeer(even, 2), 201);
            assert_eq(odd.pipeline(3, inc), 10);
            assert_eq(even.pipeline(3, inc), 7);
            std.io.println(runMixed(odd, even, 3));
        }
        "#,
    );
}

#[test]
fn interface_storage_clone_and_memory_receipts() {
    parity_with_memory(
        r#"
        interface Stored {
            func label() string;
            func increment() int;
        }
        struct Counter impl Stored {
            name string;
            values List[int];
            func label() string { return this.name; }
            func increment() int {
                this.values[0] += 1;
                return this.values[0];
            }
        }
        func main() {
            const original List[Stored] = [
                Counter{name: "a", values: [1]},
                Counter{name: "b", values: [10]},
            ];
            const cloned = original.clone();
            assert_eq(cloned[0].label(), "a");
            assert_eq(original[0].increment(), 2);
            assert_eq(cloned[0].increment(), 2);
            assert_eq(original[0].increment(), 3);
            assert_eq(cloned[0].increment(), 3);
            const alias = original;
            assert_eq(alias[0].increment(), 4);
            assert_eq(original[0].increment(), 5);
            const copied = original[0];
            assert_eq(copied.label(), "a");
            std.io.println(cloned);
            std.io.println(original);
        }
        "#,
    );

    let (checked, module) = compiled(
        r#"
        interface Carrier {
            func text() string;
        }
        struct Payload impl Carrier {
            label string;
            data List[string];
            func text() string { return this.label + this.data[0]; }
        }
        func main() Carrier {
            return Payload{label: "kept", data: ["tail", "extra"]};
        }
        "#,
    );
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    assert!(
        stats.live_allocations() > 0 && stats.live_bytes() > 0,
        "returned interface value must retain its concrete allocations"
    );
    drop(actual);
    drop(reference);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));

    let (checked, module) = compiled(
        r#"
        interface Op {
            func run() int throws;
        }
        struct Fail impl Op {
            tag string;
            func run() int throws {
                const held = ["kept", "tail"];
                defer { std.io.print(this.tag + held[0]); }
                throw Error("boom:" + held[1]);
            }
        }
        func main() throws {
            const op Op = Fail{tag: "clean"};
            try op.run();
        }
        "#,
    );
    let stats = MemoryStats::default();
    let vm_error =
        execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap_err();
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert!(vm_error.message.contains("boom"), "{vm_error}");
    assert!(
        reference_error.message.contains("boom"),
        "{reference_error}"
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn interface_method_ref_and_place_parameters() {
    parity(
        r#"
        interface Counter {
            func get() int;
            func set(value int) int;
            func addTo(ref target int, n int) int;
            func adopt(ref other Counter) int;
        }
        struct Cell impl Counter {
            x int;
            func get() int { return this.x; }
            func set(value int) int {
                this.x = value;
                return this.x;
            }
            func addTo(ref target int, n int) int {
                target += this.x + n;
                return target;
            }
            func adopt(ref other Counter) int {
                this.x = other.get();
                return this.x;
            }
        }
        struct Scale impl Counter {
            factor int;
            func get() int { return this.factor; }
            func set(value int) int {
                this.factor = value;
                return this.factor;
            }
            func addTo(ref target int, n int) int {
                target += this.factor * n;
                return target;
            }
            func adopt(ref other Counter) int {
                this.factor = other.get();
                return this.factor;
            }
        }
        struct Holder {
            slot Counter;
        }
        func swap(ref a Counter, ref b Counter) {
            const tmp = a.get();
            a.set(b.get());
            b.set(tmp);
        }
        func replaceWith(ref value Counter, replacement Counter) {
            value = replacement;
        }
        func main() {
            var cell Counter = Cell{x: 3};
            var total = 1;
            assert_eq(cell.addTo(ref total, 2), 6);
            assert_eq(total, 6);
            assert_eq(cell.get(), 3);
            var numbers = [1, 2];
            assert_eq(cell.addTo(ref numbers[1], 0), 5);
            assert_eq(numbers[1], 5);
            var other Counter = Cell{x: 8};
            assert_eq(cell.adopt(ref other), 8);
            assert_eq(cell.get(), 8);

            var a Counter = Cell{x: 1};
            var b Counter = Scale{factor: 2};
            swap(ref a, ref b);
            assert_eq(a.get(), 2);
            assert_eq(b.get(), 1);
            var sum = 0;
            assert_eq(a.addTo(ref sum, 3), 5);
            assert_eq(b.addTo(ref sum, 4), 9);

            var target Counter = Cell{x: 1};
            replaceWith(ref target, Scale{factor: 9});
            assert_eq(target.get(), 9);
            assert_eq(target.set(4), 4);
            assert_eq(target.get(), 4);

            var holder = Holder{slot: Cell{x: 4}};
            replaceWith(ref holder.slot, Cell{x: 7});
            assert_eq(holder.slot.get(), 7);
            replaceWith(ref holder.slot, Scale{factor: 6});
            assert_eq(holder.slot.get(), 6);

            var slots List[Counter] = [Cell{x: 1}, Scale{factor: 2}];
            replaceWith(ref slots[0], Scale{factor: 5});
            assert_eq(slots[0].get(), 5);
            assert_eq(slots[1].get(), 2);
            assert_eq(slots[0].set(8), 8);
            assert_eq(slots[0].get(), 8);
            std.io.println(a.get());
            std.io.println(b.get());
            std.io.println(holder.slot.get());
        }
        "#,
    );
}

#[test]
fn malformed_interface_bytecode_and_shape_checks() {
    for (source, needle) in [
        (
            "interface I{func f() int;}struct S impl I{}",
            "missing interface method",
        ),
        (
            "interface I{func f(x int) int;}struct S impl I{func f(x string) int{return 0;}}",
            "signature mismatch",
        ),
        (
            "interface I{func f(x int) int;}struct S impl I{func f(x int) string{return \"\";}}",
            "signature mismatch",
        ),
        (
            "interface I{func f(x int) int;}struct S impl I{func f(x int) int throws{return x;}}",
            "signature mismatch",
        ),
        (
            "interface I{func f(ref x int);}struct S impl I{func f(x int){}}",
            "signature mismatch",
        ),
        (
            "interface I{}struct S impl I,I{}",
            "duplicate interface implementation",
        ),
    ] {
        let error = yuz::compile_checked(source).unwrap_err();
        assert!(
            error.message.contains(needle),
            "wanted {needle}, got {error}\n{source}"
        );
    }
    for source in [
        "interface I{func f() int;}struct S impl I{func f() int{return 1;}}func main(){const s I=S{};s.f(1);}",
        "interface I{func f(x int) int;}struct S impl I{func f(x int) int{return x;}}func main(){const s I=S{};s.f(\"bad\");}",
        "interface I{}struct S{}func take(x I){}func main(){take(S{});}",
    ] {
        assert!(yuz::compile_checked(source).is_err(), "{source}");
    }

    let source = r#"
        interface Named {
            func text() string;
        }
        struct A impl Named {
            value string;
            func text() string { return this.value; }
        }
        struct B impl Named {
            value string;
            func text() string { return "B:" + this.value; }
        }
        func main() string {
            const a Named = A{value: "x"};
            const b Named = B{value: "y"};
            assert_eq(a.text(), "x");
            assert_eq(b.text(), "B:y");
            return a.text() + b.text();
        }
    "#;
    let (checked, module) = compiled(source);
    let decoded: Module = serde_json::from_slice(&serde_json::to_vec(&module).unwrap()).unwrap();
    assert_eq!(decoded.version, FORMAT_VERSION);
    vm::verify::verify(&decoded).unwrap();
    let actual = execute::execute(&decoded).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
}

#[test]
fn zero_implementor_interface_call_and_bind_lower_and_verify() {
    let call_source = "interface Missing{func value() int;}func main(){var x Missing?=null;if x!=null{std.io.println(x.value());}std.io.println(7);}";
    let (checked, module) = compiled(call_source);
    let mut calls = 0;
    for function in &module.functions {
        for instruction in &function.code {
            if let Op::InterfaceCall { candidates, .. } = &instruction.op {
                calls += 1;
                assert!(candidates.is_empty());
            }
        }
    }
    assert!(calls > 0, "expected an interface call instruction");
    let actual = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, "7\n");
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());

    let bind_source = "interface Missing{func value() int;}func main(){var x Missing?=null;if x!=null{const f=x.value;std.io.println(f());}std.io.println(7);}";
    let (checked, module) = compiled(bind_source);
    let mut binds = 0;
    for function in &module.functions {
        for instruction in &function.code {
            if let Op::BindInterfaceMethod { candidates, .. } = &instruction.op {
                binds += 1;
                assert!(candidates.is_empty());
            }
        }
    }
    assert!(binds > 0, "expected a bound interface method instruction");
    let actual = execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, "7\n");
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
}

#[test]
fn empty_interface_candidates_fail_cleanly_at_runtime() {
    let call_source = "interface I{func value() int;}struct S impl I{func value() int{return 7;}}func main(){const s I=S{};std.io.println(s.value());}";
    let (_, module) = compiled(call_source);
    assert_eq!(execute::execute(&module).unwrap().stdout, "7\n");
    let bind_source = "interface I{func value() int;}struct S impl I{func value() int{return 7;}}func main(){const s I=S{};const f=s.value;std.io.println(f());}";
    for source in [call_source, bind_source] {
        let (_, mut module) = compiled(source);
        let mut cleared = 0;
        for function in &mut module.functions {
            for instruction in &mut function.code {
                match &mut instruction.op {
                    Op::InterfaceCall { candidates, .. }
                    | Op::BindInterfaceMethod { candidates, .. } => {
                        candidates.clear();
                        cleared += 1;
                    }
                    _ => {}
                }
            }
        }
        assert!(cleared > 0, "expected interface dispatch in {source}");
        vm::verify::verify(&module).unwrap();
        let error = execute::execute(&module).unwrap_err();
        assert!(
            error
                .message
                .contains("interface dispatch has no matching concrete implementation"),
            "{source}: {error}"
        );
    }
}

#[test]
fn interface_native_dispatcher_excluded() {
    struct Witness(Vec<String>);
    impl NativeDispatcher for Witness {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0
                .push(module.functions[function as usize].name.clone());
            Err(Diagnostic::new(
                "must not dispatch managed interface ABI",
                Span::default(),
            ))
        }
    }
    let (checked, module) = compiled(
        r#"
        interface Counter {
            func add(n int) int;
        }
        struct Box impl Counter {
            value int;
            func add(n int) int {
                this.value += n;
                return this.value;
            }
        }
        struct Twice impl Counter {
            value int;
            func add(n int) int {
                this.value += n * 2;
                return this.value;
            }
        }
        func apply(value Counter, n int) int { return value.add(n); }
        func main() int {
            var a Counter = Box{value: 1};
            var b Counter = Twice{value: 1};
            assert_eq(apply(a, 2), 3);
            assert_eq(apply(b, 2), 5);
            std.io.println(apply(a, 1));
            return apply(b, 1);
        }
        "#,
    );
    let mut witness = Witness(vec![]);
    let actual = execute::execute_with_native(&module, &Options::default(), &mut witness).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    assert_eq!(actual.value.as_int(), Some(3));
    assert_eq!(actual.stdout, "2\n");
    assert!(witness.0.is_empty(), "{:?}", witness.0);

    let (_, zero) = compiled(
        "interface Missing{func value() int;}func helper(){var x Missing?=null;if x!=null{std.io.println(x.value());}}func main(){helper();std.io.println(7);}",
    );
    let mut zero_witness = Witness(vec![]);
    let actual =
        execute::execute_with_native(&zero, &Options::default(), &mut zero_witness).unwrap();
    assert_eq!(actual.stdout, "7\n");
    assert!(zero_witness.0.is_empty(), "{:?}", zero_witness.0);
}

#[test]
fn custom_errors_and_recursive_interface_layouts_use_vm() {
    let source = "struct Failure impl Error {reason string;func message() string{return this.reason;}}func main() throws{throw Failure{reason:\"custom\"};}";
    let checked = yuz::compile_checked(source).unwrap();
    let module = vm::lower::lower_checked(&checked, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    assert_eq!(
        vm::execute::execute(&module).unwrap_err().message,
        "uncaught Error: custom"
    );
    let source = "interface NodeView {func count() int;}struct Node impl NodeView {children List[Node];func count() int{return this.children.len();}}func main(){const node=Node{children:[]};assert_eq(node.count(),0);}";
    parity(source);
}
