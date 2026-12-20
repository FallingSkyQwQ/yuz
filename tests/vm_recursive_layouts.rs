//! Differential bytecode tests for verified recursive aggregate layouts.
//!
//! Fixtures stay small and compare checked lowering plus verified VM execution
//! against the reference evaluator. Representative programs also assert zero
//! live memory receipts after their results and aliases drop, including error
//! paths.

use yuz::{
    ast::{Diagnostic, Span},
    hir::CheckedProgram,
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::{FORMAT_VERSION, FunctionId, Module, Op},
    },
};

fn compiled(source: &str) -> (CheckedProgram, Module) {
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

fn parity_expected(source: &str, expected_stdout: &str) -> Module {
    let (checked, module) = compiled(source);
    let actual = execute::execute(&module).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference =
        yuz::runtime::execute(checked.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
    assert_eq!(actual.stdout, expected_stdout, "{source}");
    assert_eq!(reference.stdout, expected_stdout, "{source}");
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
fn recursive_struct_list_children_construct_read_print_copy() {
    parity_with_memory(
        r#"
        struct Node {
            value int;
            children List[Node];
        }
        func main() Node {
            const tree = Node{
                value: 1,
                children: [
                    Node{value: 2, children: []},
                    Node{value: 3, children: []},
                ],
            };
            assert_eq(tree.value, 1);
            assert_eq(tree.children.len(), 2);
            assert_eq(tree.children[0].value, 2);
            assert_eq(tree.children[1].value, 3);

            const empty = Node{value: 0, children: []};
            assert_eq(empty.children.len(), 0);
            const same = Node{
                value: 1,
                children: [
                    Node{value: 2, children: []},
                    Node{value: 3, children: []},
                ],
            };
            assert(tree == same);
            assert_eq(tree, same);
            assert(tree != Node{value: 1, children: [Node{value: 2, children: []}]});

            var copy = tree;
            assert_eq(copy, tree);
            copy.value = 9;
            assert_eq(copy.value, 9);
            assert_eq(tree.value, 1);
            copy.children.push(Node{value: 4, children: []});
            assert_eq(copy.children.len(), 3);
            assert_eq(tree.children.len(), 3);

            std.io.println(tree);
            return tree;
        }
        "#,
    );
}

#[test]
fn recursive_struct_mutate_fields_and_children_methods() {
    parity_with_memory(
        r#"
        struct Node {
            value int;
            children List[Node];
            func add(value int) {
                this.children.push(Node{value: value, children: []});
            }
            func sum() int {
                var total = this.value;
                for child in this.children {
                    total += child.sum();
                }
                return total;
            }
        }
        struct Holder {
            root Node;
        }
        func bump(ref node Node, delta int) {
            node.value += delta;
            node.children.push(Node{value: delta, children: []});
        }
        func main() int {
            var tree = Node{value: 1, children: []};
            tree.add(2);
            tree.add(3);
            tree.children[0].add(4);

            var holder = Holder{root: tree};
            holder.root.add(5);
            assert_eq(tree.children.len(), 3);
            assert_eq(holder.root.children.len(), 3);

            bump(ref tree, 10);
            assert_eq(tree.value, 11);
            assert_eq(holder.root.value, 1);
            assert_eq(tree.children.len(), 4);
            assert_eq(holder.root.children.len(), 4);

            tree.children[1].value = 7;
            assert_eq(tree.children[1].value, 7);
            assert_eq(tree.sum(), 39);
            assert_eq(holder.root.sum(), 29);
            std.io.println(tree);
            return tree.sum();
        }
        "#,
    );
}

#[test]
fn recursive_enum_tree_payloads_and_patterns() {
    parity_with_memory(
        r#"
        enum Tree {
            leaf(int);
            branch(List[Tree]);
        }
        func total(tree Tree) int {
            switch tree {
                case Tree.leaf(value):
                    return value;
                case Tree.branch(children):
                    var sum = 0;
                    for child in children {
                        switch child {
                            case Tree.leaf(n):
                                sum += n;
                            case Tree.branch(nested):
                                sum += total(child);
                        }
                    }
                    return sum;
            }
        }
        func firstBranchStartsWithTwo(tree Tree) bool {
            switch tree {
                case Tree.leaf(n):
                    return n == 2;
                case Tree.branch(children):
                    assert(children.len() > 0);
                    switch children[0] {
                        case Tree.leaf(2):
                            return true;
                        case Tree.leaf(n):
                            return false;
                        case Tree.branch(nested):
                            return nested.len() == 0;
                    }
            }
        }
        func main() int {
            const tree = Tree.branch([
                Tree.leaf(1),
                Tree.branch([Tree.leaf(2), Tree.leaf(3)]),
            ]);
            assert_eq(total(tree), 6);
            const starts = Tree.branch([Tree.leaf(2), Tree.leaf(3)]);
            assert(firstBranchStartsWithTwo(starts));
            assert(!firstBranchStartsWithTwo(tree));
            assert_eq(total(Tree.leaf(7)), 7);

            const same = Tree.branch([
                Tree.leaf(1),
                Tree.branch([Tree.leaf(2), Tree.leaf(3)]),
            ]);
            assert_eq(tree, same);
            assert(tree != Tree.branch([Tree.leaf(1)]));

            const copy = tree;
            switch copy {
                case Tree.branch(children):
                    children.push(Tree.leaf(4));
                case Tree.leaf(n):
                    panic("wrong variant");
            }
            assert_eq(total(tree), 10);
            assert_eq(total(same), 6);
            std.io.println(tree);
            return total(tree);
        }
        "#,
    );
}

#[test]
fn mutual_struct_enum_recursion() {
    parity_with_memory(
        r#"
        struct Forest {
            tree Tree?;
            func total() int {
                const current = this.tree ?? Tree.leaf(0);
                return totalTree(current);
            }
        }
        enum Tree {
            leaf(int);
            branch(List[Forest]);
        }
        func totalTree(tree Tree) int {
            switch tree {
                case Tree.leaf(value):
                    return value;
                case Tree.branch(forests):
                    var total = 0;
                    for forest in forests {
                        total += forest.total();
                    }
                    return total;
            }
        }
        func main() int {
            const tree = Tree.branch([
                Forest{tree: Tree.leaf(2)},
                Forest{tree: Tree.branch([Forest{tree: Tree.leaf(3)}])},
            ]);
            assert_eq(totalTree(tree), 5);
            const empty = Forest{tree: null};
            assert_eq(empty.total(), 0);
            assert_eq(empty.tree ?? Tree.leaf(7), Tree.leaf(7));
            const leafForest = Forest{tree: Tree.leaf(4)};
            assert_eq(leafForest.total(), 4);
            const copy = leafForest;
            assert_eq(copy.total(), 4);
            std.io.println(tree);
            return totalTree(tree);
        }
        "#,
    );
}

#[test]
fn recursive_generic_node_type_instances() {
    parity_with_memory(
        r#"
        interface Counted {
            func size() int;
            func tag() string;
        }
        struct Node[T] impl Counted {
            value T;
            children List[Node[T]];
            func get() T {
                return this.value;
            }
            func size() int {
                var total = 1;
                for child in this.children {
                    total += child.size();
                }
                return total;
            }
            func tag() string {
                return "node";
            }
            func add(item T) {
                const node Node[T] = Node{value: item, children: []};
                this.children.push(node);
            }
        }
        func accept(value Counted) int {
            assert_eq(value.tag(), "node");
            return value.size();
        }
        func main() int {
            var narrow Node[int8] = Node{
                value: int8(1),
                children: [Node{value: int8(2), children: []}],
            };
            assert_eq(narrow.get(), int8(1));
            narrow.add(int8(3));
            assert_eq(narrow.size(), 3);
            const narrowCopy Node[int8] = narrow;
            assert_eq(narrowCopy.get(), int8(1));
            assert_eq(narrowCopy.size(), 3);

            const wide Node[int] = Node{
                value: 7,
                children: [Node{value: 8, children: []}],
            };
            const same Node[int] = Node{value: 7, children: [Node{value: 8, children: []}]};
            assert_eq(wide.get(), 7);
            assert_eq(wide.size(), 2);
            assert_eq(wide, same);

            const counted Counted = wide;
            assert_eq(accept(counted), 2);
            assert_eq(accept(wide), 2);
            std.io.println(narrow);
            return accept(counted) + accept(wide);
        }
        "#,
    );
}

#[test]
fn recursive_aggregate_clone_copy_and_view_shared_backing() {
    parity_with_memory(
        r#"
        struct Node {
            value int;
            children List[Node];
        }
        func main() int {
            var list = [
                Node{value: 1, children: [Node{value: 2, children: []}]},
                Node{value: 3, children: []},
            ];
            const deep = list.clone();
            deep[0].value = 10;
            deep[0].children[0].value = 20;
            deep[0].children.push(Node{value: 30, children: []});
            assert_eq(list[0].value, 1);
            assert_eq(list[0].children[0].value, 2);
            assert_eq(list[0].children.len(), 1);
            assert_eq(deep[0].children.len(), 2);
            assert_eq(deep[0].children[1].value, 30);

            var got = list.get(0) ?? Node{value: 0, children: []};
            got.value = 99;
            assert_eq(list[0].value, 1);
            got.children.push(Node{value: 4, children: []});
            assert_eq(list[0].children.len(), 2);
            assert_eq(got.children.len(), 2);

            const popped = list.pop() ?? Node{value: 0, children: []};
            assert_eq(popped.value, 3);
            assert_eq(list.len(), 1);

            const view = list[:];
            list[0].value = 5;
            assert_eq(view[0].value, 5);
            list[0].children.push(Node{value: 6, children: []});
            assert_eq(view[0].children.len(), 3);
            const alias = list;
            alias[0].value = 7;
            assert_eq(list[0].value, 7);
            assert_eq(view[0].value, 7);

            var fixed = Array[Node,2]([
                Node{value: 1, children: []},
                Node{value: 2, children: []},
            ]);
            var fixedCopy = fixed;
            fixed[0].value = 8;
            assert_eq(fixedCopy[0].value, 1);
            fixed[0].children.push(Node{value: 9, children: []});
            assert_eq(fixedCopy[0].children.len(), 1);
            fixedCopy[1].value = 20;
            assert_eq(fixed[1].value, 2);

            std.io.println(list);
            return view[0].children.len();
        }
        "#,
    );
}

#[test]
fn recursive_aggregate_errors_interfaces_and_callbacks() {
    parity_with_memory(
        r#"
        use std.collection as c;
        interface Walker {
            func sum() int;
            func fail() int throws;
        }
        struct Failure impl Error {
            reason string;
            func message() string {
                return this.reason;
            }
        }
        struct Node impl Walker {
            value int;
            children List[Node];
            func sum() int {
                var total = this.value;
                for child in this.children {
                    total += child.sum();
                }
                return total;
            }
            func fail() int throws {
                defer { this.value += 100; }
                throw Failure{reason: "bad:" + std.num.format(this.value)};
            }
        }
        func accept(value Walker) int {
            return value.sum();
        }
        func main() int {
            var node = Node{value: 1, children: [Node{value: 2, children: []}]};
            const asWalker Walker = node;
            assert_eq(asWalker.sum(), 3);
            assert_eq(accept(node), 3);

            const mapped = node.children.map(func(child Node) Node {
                return Node{value: child.value + 10, children: []};
            });
            assert_eq(mapped.len(), 1);
            assert_eq(mapped[0].value, 12);
            assert_eq(mapped[0].sum(), 12);
            assert_eq(node.children[0].value, 2);

            const found = c.find(node.children, func(child Node) bool {
                return child.value == 2;
            }) ?? Node{value: 0, children: []};
            assert_eq(found.value, 2);

            try {
                node.fail();
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "bad:1");
                assert_eq(e.message, "bad:1");
            }
            assert_eq(node.value, 101);
            std.io.println(node);
            return node.value + found.value;
        }
        "#,
    );
}

#[test]
fn recursive_aggregate_equality_formatting_and_refs() {
    parity_expected(
        r#"
        struct Node {
            value int;
            children List[Node];
            func label() string {
                return "n" + std.num.format(this.value);
            }
            func attach(child Node) {
                this.children.push(child);
            }
        }
        struct Holder {
            root Node;
        }
        func replace(ref target Node, value Node) {
            target = value;
        }
        func main() int {
            const left = Node{value: 1, children: [Node{value: 2, children: []}]};
            const right = Node{value: 1, children: [Node{value: 2, children: []}]};
            const other = Node{value: 1, children: [Node{value: 3, children: []}]};
            assert(left == right);
            assert_eq(left, right);
            assert(left != other);
            assert_eq(left.label(), "n1");

            var holder = Holder{root: Node{value: 5, children: []}};
            holder.root.attach(Node{value: 6, children: []});
            assert_eq(holder.root.children.len(), 1);
            assert_eq(holder.root.children[0].value, 6);
            assert_eq(holder.root.label(), "n5");

            var list = [Node{value: 8, children: []}];
            list[0].attach(Node{value: 9, children: []});
            assert_eq(list[0].children[0].value, 9);

            var root = Node{value: 1, children: []};
            replace(ref root, other);
            assert_eq(root, other);
            replace(ref holder.root, right);
            assert_eq(holder.root, right);

            std.io.println(left);
            std.io.println(holder.root);
            return left.children.len() + holder.root.children.len();
        }
        "#,
        concat!(
            "Node { children: [Node { children: [], value: 2 }], value: 1 }\n",
            "Node { children: [Node { children: [], value: 2 }], value: 1 }\n",
        ),
    );
}

#[test]
fn recursive_aggregate_memory_receipts_keep_last_owner_and_release_errors() {
    let (checked, module) = compiled(
        r#"
        struct Node {
            value int;
            children List[Node];
        }
        func main() Node {
            return Node{
                value: 1,
                children: [Node{value: 2, children: []}],
            };
        }
        "#,
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(result.value.to_string(), reference.value.to_string());
    assert!(stats.live_allocations() > 0 && stats.live_bytes() > 0);
    let alias = result.value.clone();
    drop(result);
    drop(reference);
    assert!(stats.live_allocations() > 0 && stats.live_bytes() > 0);
    drop(alias);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));

    let (_, module) = compiled(
        r#"
        struct Node {
            value int;
            children List[Node];
        }
        func fail() int throws {
            const held = Node{value: 1, children: [Node{value: 2, children: []}]};
            defer { std.io.print(held.value); }
            throw Error("boom");
        }
        func main() {
            const local = Node{value: 3, children: [Node{value: 4, children: []}]};
            try {
                fail();
            } catch e {
                assert_eq(e.message(), "boom");
            }
            assert_eq(local.children[0].value, 4);
            std.io.println(local);
        }
        "#,
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(
        result.stdout,
        "1Node { children: [Node { children: [], value: 4 }], value: 3 }\n"
    );
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));

    let (checked, module) = compiled(
        r#"
        struct Node {
            value int;
            children List[Node];
        }
        func main() throws {
            const held = Node{value: 9, children: [Node{value: 10, children: []}]};
            defer { std.io.print(held.value); }
            throw Error("escaped");
        }
        "#,
    );
    let stats = MemoryStats::default();
    let vm_error =
        execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap_err();
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert!(vm_error.message.contains("escaped"), "{vm_error}");
    assert!(
        reference_error.message.contains("escaped"),
        "{reference_error}"
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn recursive_layout_cycle_serialization_and_malformed_rejection() {
    let source = r#"
        enum Tree {
            leaf(int);
            branch(List[Tree]);
        }
        struct Node {
            value int;
            children List[Node];
        }
        func total(tree Tree) int {
            switch tree {
                case Tree.leaf(value):
                    return value;
                case Tree.branch(children):
                    var sum = 0;
                    for child in children {
                        sum += total(child);
                    }
                    return sum;
            }
        }
        func main() Tree {
            const tree = Tree.branch([
                Tree.leaf(1),
                Tree.branch([Tree.leaf(2), Tree.leaf(3)]),
            ]);
            const node = Node{value: 4, children: [Node{value: 5, children: []}]};
            assert_eq(node.children[0].value, 5);
            assert_eq(total(tree) + node.value, 10);
            std.io.println(node);
            return tree;
        }
    "#;
    let (checked, module) = compiled(source);
    let encoded = serde_json::to_vec(&module).unwrap();
    let decoded: Module = serde_json::from_slice(&encoded).unwrap();
    assert_eq!(decoded.version, FORMAT_VERSION);
    vm::verify::verify(&decoded).unwrap();
    let actual = execute::execute(&decoded).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());

    let mut old = decoded.clone();
    old.version = 0;
    assert!(
        vm::verify::verify(&old)
            .unwrap_err()
            .message
            .contains("version")
    );

    let mut broken = decoded.clone();
    let mut corrupted = false;
    'functions: for function in &mut broken.functions {
        for instruction in &mut function.code {
            match &mut instruction.op {
                Op::Field { field, .. }
                | Op::ProjectField { field, .. }
                | Op::StoreField { field, .. }
                | Op::PlaceField { field, .. } => {
                    *field = u32::MAX;
                    corrupted = true;
                    break 'functions;
                }
                _ => {}
            }
        }
    }
    assert!(
        corrupted,
        "roundtripped recursive module should contain a field opcode"
    );
    assert!(vm::verify::verify(&broken).is_err());

    for invalid in [
        "struct Node{node Node;}func main(){std.io.println(\"must not run\");}",
        "struct A{b B;}struct B{a A;}func main(){std.io.println(\"must not run\");}",
    ] {
        assert!(yuz::compile_checked(invalid).is_err(), "{invalid}");
    }
}

#[test]
fn recursive_interface_implementor_stays_managed_and_native_excluded() {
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
                "must not dispatch managed recursive interface ABI",
                Span::default(),
            ))
        }
    }
    let source = r#"
        interface Sized {
            func size() int;
            func add(n int) int;
        }
        struct Node impl Sized {
            value int;
            children List[Node];
            func size() int {
                var total = 1;
                for child in this.children {
                    total += child.size();
                }
                return total;
            }
            func add(n int) int {
                this.value += n;
                return this.value;
            }
        }
        func measure(value Sized) int {
            return value.size() * 10 + value.add(1);
        }
        func main() int {
            var asSized Sized = Node{value: 1, children: [Node{value: 2, children: []}]};
            const root = Node{value: 1, children: [Node{value: 2, children: []}]};
            assert_eq(asSized.size(), 2);
            assert_eq(asSized.add(4), 5);
            assert_eq(asSized.size(), 2);
            assert_eq(root.value, 1);
            assert_eq(measure(root), 22);
            assert_eq(measure(asSized), 26);
            assert_eq(asSized.add(0), 5);
            std.io.println(measure(asSized));
            return measure(asSized);
        }
    "#;
    let (checked, module) = compiled(source);
    let mut witness = Witness(vec![]);
    let actual = execute::execute_with_native(&module, &Options::default(), &mut witness).unwrap();
    let reference = yuz::runtime::execute(checked.program()).unwrap();
    assert_eq!(actual.stdout, "26\n");
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    assert_eq!(actual.value.as_int(), Some(26));
    assert!(witness.0.is_empty(), "{:?}", witness.0);
}

#[test]
fn previous_unsupported_recursive_fixtures_now_match_reference() {
    for source in [
        "struct Node{children List[Node];}func main(){const node=Node{children:[]};}",
        "enum Node{children(List[Node]);empty;}func main(){const node=Node.empty;}",
        "enum Node{child(Box);empty;}struct Box{node Node;}func main(){const node=Node.empty;}",
        "interface NodeView {func count() int;}struct Node impl NodeView {children List[Node];func count() int{return this.children.len();}}func main(){const node=Node{children:[]};assert_eq(node.count(),0);}",
    ] {
        parity(source);
    }
}
