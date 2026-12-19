//! Differential bytecode tests for the general place/reference VM ABI.
//!
//! Fixtures stay small and fast. They cover projected method receivers, nested
//! `this` writes, user `ref` parameters, evaluation order, diagnostics, and
//! memory receipts without large allocations or resource stress.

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

#[test]
fn projected_field_receivers_read_write_and_preserve_copy_values() {
    parity(
        r#"
        struct Box {
            x int;
            func get() int { return this.x; }
            func add(n int) int { this.x += n; return this.x; }
        }
        struct Outer {
            box Box;
        }
        func main() {
            var outer = Outer{box: Box{x: 1}};
            assert_eq(outer.box.get(), 1);
            assert_eq(outer.box.add(4), 5);
            assert_eq(outer.box.x, 5);
            assert_eq(outer.box.get(), 5);
            const copy = outer;
            assert_eq(outer.box.add(2), 7);
            assert_eq(outer.box.x, 7);
            assert_eq(copy.box.x, 5);
            outer.box = Box{x: 10};
            assert_eq(outer.box.get(), 10);
            assert_eq(copy.box.x, 5);
            std.io.println(outer);
            std.io.println(copy);
        }
        "#,
    );
}

#[test]
fn list_and_array_indexed_receivers_mutate_only_selected_elements() {
    parity(
        r#"
        struct Box {
            x int;
            func add(n int) int { this.x += n; return this.x; }
            func get() int { return this.x; }
        }
        func main() {
            var list = [Box{x: 1}, Box{x: 2}];
            assert_eq(list[1].add(5), 7);
            assert_eq(list[1].get(), 7);
            assert_eq(list[1].x, 7);
            assert_eq(list[0].x, 1);
            const snapshot = list[1];
            snapshot.x = 9;
            assert_eq(snapshot.x, 9);
            assert_eq(list[1].x, 7);

            var fixed = Array[Box,2]([Box{x: 3}, Box{x: 4}]);
            assert_eq(fixed[0].add(2), 5);
            assert_eq(fixed[0].x, 5);
            assert_eq(fixed[1].x, 4);
            const copied = fixed;
            assert_eq(fixed[1].add(1), 5);
            assert_eq(fixed[1].x, 5);
            assert_eq(copied[1].x, 4);
            std.io.println(list);
            std.io.println(fixed);
        }
        "#,
    );
}

#[test]
fn chained_and_temporary_receivers_preserve_argument_order() {
    let module = parity(
        r#"
        struct Core {
            x int;
            func get() int { return this.x; }
            func add(n int) int { this.x += n; return this.x; }
        }
        struct Middle {
            core Core;
        }
        struct Outer {
            middle Middle;
        }
        func makeCore() Core {
            std.io.print("c");
            return Core{x: 2};
        }
        func makeOuter() Outer {
            std.io.print("o");
            return Outer{middle: Middle{core: Core{x: 3}}};
        }
        func mark(n int) int {
            std.io.print(n);
            return n;
        }
        func main() {
            var outer = Outer{middle: Middle{core: Core{x: 1}}};
            assert_eq(outer.middle.core.get(), 1);
            assert_eq(outer.middle.core.add(mark(2)), 3);
            assert_eq(outer.middle.core.x, 3);
            assert_eq(makeCore().add(5), 7);
            assert_eq(makeOuter().middle.core.add(4), 7);
            std.io.println(outer.middle.core.x);
        }
        "#,
    );
    assert_eq!(execute::execute(&module).unwrap().stdout, "2co3\n");
}

#[test]
fn receiver_place_resolves_dynamically_after_argument_rebinding() {
    parity(
        r#"
        struct Box {
            x int;
            func add(n int) int { this.x += n; return this.x; }
            func get() int { return this.x; }
        }
        struct Outer {
            box Box;
            func rebind() int {
                this.box = Box{x: 10};
                return 5;
            }
        }
        func main() {
            var outer = Outer{box: Box{x: 1}};
            assert_eq(outer.box.add(outer.rebind()), 15);
            assert_eq(outer.box.x, 15);
            assert_eq(outer.box.get(), 15);
            std.io.println(outer);
        }
        "#,
    );
}

#[test]
fn receiver_and_assignment_place_indices_evaluate_once_in_order() {
    let module = parity(
        r#"
        struct Box {
            x int;
            func add(n int) int { this.x += n; return this.x; }
        }
        func idx() int {
            std.io.print("i");
            return 1;
        }
        func val() int {
            std.io.print("v");
            return 4;
        }
        func main() {
            var list = [Box{x: 1}, Box{x: 2}];
            assert_eq(list[idx()].add(val()), 6);
            assert_eq(list[1].x, 6);
            assert_eq(list[0].x, 1);
            list[idx()].x += val();
            assert_eq(list[1].x, 10);
            assert_eq(list[0].x, 1);
            assert_eq(list[idx()].x, 10);
            std.io.println(list[1].x);
        }
        "#,
    );
    assert_eq!(execute::execute(&module).unwrap().stdout, "ivivi10\n");
}

#[test]
fn nested_this_writes_and_inner_method_receivers_mutate_the_owner() {
    parity(
        r#"
        struct Inner {
            x int;
            func bump() int { this.x += 2; return this.x; }
        }
        struct Box {
            inner Inner;
            func set() {
                this.inner.x = 2;
                this.inner.x += 3;
            }
            func invoke() int { return this.inner.bump(); }
        }
        func main() {
            var b = Box{inner: Inner{x: 0}};
            b.set();
            assert_eq(b.inner.x, 5);
            assert_eq(b.invoke(), 7);
            assert_eq(b.inner.x, 7);
            std.io.println(b);
        }
        "#,
    );
}

#[test]
fn method_snapshots_defers_and_throwing_cleanup_survive_place_receivers() {
    parity(
        r#"
        struct Box {
            x int;
            func snapshot() Box {
                defer { this.x += 10; }
                return this;
            }
            func fail() int throws {
                defer { this.x += 1; }
                throw Error("boom");
            }
        }
        func main() {
            var value = Box{x: 1};
            const snapshot = value.snapshot();
            assert_eq(snapshot.x, 1);
            assert_eq(value.x, 11);
            try {
                value.fail();
            } catch e {
                assert_eq(e.message, "boom");
            }
            assert_eq(value.x, 12);
            std.io.println(snapshot);
            std.io.println(value);
        }
        "#,
    );
}

#[test]
fn ref_parameters_support_basic_writes_swaps_and_same_location_aliasing() {
    parity(
        r#"
        func set(ref x int) { x = 2; }
        func swap(ref a int, ref b int) {
            const tmp = a;
            a = b;
            b = tmp;
        }
        func step(ref a int, ref b int) {
            a += 1;
            b += 10;
        }
        func main() {
            var x = 1;
            set(ref x);
            assert_eq(x, 2);
            var y = 3;
            swap(ref x, ref y);
            assert_eq(x, 3);
            assert_eq(y, 2);
            step(ref y, ref y);
            assert_eq(y, 13);
            x = 1;
            y = 2;
            step(ref x, ref y);
            assert_eq(x, 2);
            assert_eq(y, 12);
            std.io.println(x + y);
        }
        "#,
    );
}

#[test]
fn ref_projections_reach_nested_struct_fields_arrays_and_list_elements() {
    parity(
        r#"
        struct Inner {
            x int;
        }
        struct Holder {
            inner Inner;
            items Array[int,1];
        }
        func set(ref value int) { value = 9; }
        func main() {
            var holder = Holder{inner: Inner{x: 1}, items: Array[int,1]([2])};
            set(ref holder.inner.x);
            assert_eq(holder.inner.x, 9);
            set(ref holder.items[0]);
            assert_eq(holder.items[0], 9);

            var list = [1, 2, 3];
            set(ref list[1]);
            assert_eq(list[0], 1);
            assert_eq(list[1], 9);
            assert_eq(list[2], 3);

            var fixed = Array[int,2]([4, 5]);
            set(ref fixed[0]);
            assert_eq(fixed[0], 9);
            assert_eq(fixed[1], 5);

            var grid = Array[Array[int,2],2]([Array[int,2]([1, 2]), Array[int,2]([3, 4])]);
            set(ref grid[0][1]);
            assert_eq(grid[0][1], 9);
            assert_eq(grid[0][0], 1);
            assert_eq(grid[1][0], 3);

            var boxes = [Inner{x: 1}, Inner{x: 2}];
            set(ref boxes[1].x);
            assert_eq(boxes[1].x, 9);
            assert_eq(boxes[0].x, 1);

            const fixedHolder = Holder{inner: Inner{x: 3}, items: Array[int,1]([4])};
            set(ref fixedHolder.inner.x);
            set(ref fixedHolder.items[0]);
            assert_eq(fixedHolder.inner.x, 9);
            assert_eq(fixedHolder.items[0], 9);

            std.io.println(holder);
            std.io.println(list);
            std.io.println(fixed);
            std.io.println(grid);
            std.io.println(boxes);
            std.io.println(fixedHolder);
        }
        "#,
    );
}

#[test]
fn ref_forwarding_and_method_ref_parameters_mutate_the_caller_storage() {
    parity(
        r#"
        struct Box {
            x int;
            func copyFrom(ref other Box) { this.x = other.x; }
            func addFrom(ref target int) { target += this.x; }
            func relay(ref target int) { this.addFrom(ref target); }
            func doubleSelf() { this.addFrom(ref this.x); }
        }
        func inner(ref x int) { x = 7; }
        func outer(ref y int) {
            inner(ref y);
            y += 1;
        }
        func main() {
            var n = 1;
            outer(ref n);
            assert_eq(n, 8);

            var boxA = Box{x: 4};
            var boxB = Box{x: 5};
            boxA.copyFrom(ref boxB);
            assert_eq(boxA.x, 5);
            assert_eq(boxB.x, 5);
            boxB.x = 6;
            boxA.copyFrom(ref boxB);
            assert_eq(boxA.x, 6);
            assert_eq(boxB.x, 6);

            boxA.addFrom(ref boxB.x);
            assert_eq(boxA.x, 6);
            assert_eq(boxB.x, 12);

            boxA.x = 3;
            boxA.doubleSelf();
            assert_eq(boxA.x, 6);

            var holder = Box{x: 1};
            boxA.relay(ref holder.x);
            assert_eq(holder.x, 7);
            assert_eq(boxA.x, 6);

            var target = 2;
            boxA.addFrom(ref target);
            assert_eq(target, 8);
            std.io.println(boxA.x);
            std.io.println(boxB.x);
            std.io.println(holder.x);
            std.io.println(target);
        }
        "#,
    );
}

#[test]
fn ref_argument_place_indices_evaluate_once_before_later_arguments() {
    let module = parity(
        r#"
        struct Box {
            x int;
        }
        func idx() int {
            std.io.print("i");
            return 1;
        }
        func rhs() int {
            std.io.print("r");
            return 5;
        }
        func set(ref x int) { x = 9; }
        func add(ref x int, delta int) { x += delta; }
        func main() {
            var list = [Box{x: 1}, Box{x: 2}];
            add(ref list[idx()].x, rhs());
            assert_eq(list[1].x, 7);
            assert_eq(list[0].x, 1);
            set(ref list[idx()].x);
            assert_eq(list[1].x, 9);
            std.io.println(list[1].x);
        }
        "#,
    );
    assert_eq!(execute::execute(&module).unwrap().stdout, "iri9\n");
}

#[test]
fn ref_place_bounds_and_negative_index_report_diagnostics() {
    for source in [
        r#"
        func set(ref x int) { x = 9; }
        func main() {
            var values = [1];
            try {
                set(ref values[1]);
            } catch e {
                assert(false);
            }
        }
        "#,
        r#"
        func set(ref x int) { x = 9; }
        func main() {
            var values = [1];
            set(ref values[-1]);
        }
        "#,
    ] {
        let checked = yuz::compile_checked(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
        let module =
            vm::lower::lower_checked(&checked, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
        vm::verify::verify(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
        let vm_error = execute::execute(&module).unwrap_err();
        let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
        assert!(vm_error.message.contains("index"), "{source}\n{vm_error}");
        assert!(
            reference_error.message.contains("index"),
            "{source}\n{reference_error}"
        );
    }
}

#[test]
fn projected_receiver_and_ref_places_release_memory_receipts() {
    let module = parity(
        r#"
        struct Box {
            label string;
            x int;
            func get() int { return this.x; }
            func addTo(ref target int, n int) int {
                target += this.x + n;
                return target;
            }
        }
        struct Outer {
            box Box;
        }
        func main() {
            var outer = Outer{box: Box{label: "owned", x: 4}};
            var list = [1, 2];
            assert_eq(outer.box.addTo(ref list[0], 3), 8);
            assert_eq(list[0], 8);
            assert_eq(list[1], 2);
            assert_eq(outer.box.get(), 4);
            var n = 1;
            assert_eq(outer.box.addTo(ref n, 1), 6);
            assert_eq(n, 6);
            const snapshot = outer.box;
            assert_eq(snapshot.get(), 4);
            std.io.println(snapshot);
        }
        "#,
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn ref_places_resolve_current_field_after_rebinding_through_another_ref() {
    parity(
        r#"
        struct Box {
            x int;
        }
        struct Outer {
            box Box;
        }
        func rebind(ref target int, ref owner Outer) {
            owner.box = Box{x: 10};
            target += 3;
        }
        func main() {
            var outer = Outer{box: Box{x: 1}};
            rebind(ref outer.box.x, ref outer);
            assert_eq(outer.box.x, 13);
            std.io.println(outer);
        }
        "#,
    );
}
