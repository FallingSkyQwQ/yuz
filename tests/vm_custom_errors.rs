//! Differential bytecode tests for custom `Error` aggregate types.
//!
//! Fixtures stay small and compare checked lowering plus verified VM execution
//! against the reference evaluator. Representative programs also assert zero
//! live memory receipts after their results and externals are dropped.

use yuz::{
    ast::Diagnostic,
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::{FORMAT_VERSION, FunctionId, Module},
    },
};

struct MarkWitness(Vec<i64>);

impl NativeDispatcher for MarkWitness {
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

fn parity_expected_with_memory(source: &str, expected_stdout: &str) -> Module {
    let (checked, module) = compiled(source);
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats)
        .unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference =
        yuz::runtime::execute(checked.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
    assert_eq!(actual.stdout, expected_stdout, "{source}");
    assert_eq!(reference.stdout, expected_stdout, "{source}");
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
fn custom_error_throw_catch_message_and_fields() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            func message() string { return this.reason; }
        }
        func main() {
            const failure = Failure{reason:"custom"};
            assert_eq(failure.reason, "custom");
            assert_eq(failure.message(), "custom");
            const error Error = failure;
            assert_eq(error.message, "custom");
            assert_eq(error.message(), "custom");
            try {
                throw failure;
            } catch e {
                assert_eq(e.message(), "custom");
                assert_eq(e.message, "custom");
                assert_eq(e.message, failure.reason);
            }
            const optional Error? = failure;
            assert_eq(optional?.message ?? "missing", "custom");
            if optional != null {
                assert_eq(optional.message(), "custom");
                assert_eq(optional.message, "custom");
            }
            std.io.println(failure.message());
            std.io.println(error.message);
            std.io.println(error.message());
        }
    "#;
    parity_expected(source, "custom\ncustom\ncustom\n");
}

#[test]
fn standard_and_custom_errors_coexist_in_try_catch() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            detail string;
            func message() string { return this.reason + "(" + this.detail + ")"; }
        }
        struct Other impl Error {
            code int;
            text string;
            func message() string { return this.text; }
        }
        func main() {
            try {
                throw Error("standard");
            } catch e {
                assert_eq(e.message, "standard");
                assert_eq(e.message(), "standard");
            }
            try {
                throw Failure{reason:"first", detail:"a"};
            } catch e {
                assert_eq(e.message, "first(a)");
                assert_eq(e.message(), "first(a)");
                try {
                    throw Other{code:7, text:"second"};
                } catch inner {
                    assert_eq(inner.message, "second");
                    assert_eq(inner.message(), "second");
                }
                assert_eq(e.message(), "first(a)");
            }
            try {
                try {
                    throw Failure{reason:"inner", detail:"b"};
                } catch e {
                    throw e;
                }
            } catch outer {
                assert_eq(outer.message(), "inner(b)");
                assert_eq(outer.message, "inner(b)");
            }
            try {
                try {
                    throw Error("original");
                } catch e {
                    throw Other{code:9, text:"replacement"};
                }
            } catch e {
                assert_eq(e.message(), "replacement");
            }
            const standard = Error("kept");
            standard.message = "changed";
            assert_eq(standard.message, "changed");
            assert_eq(standard.message(), "changed");
            std.io.println(standard.message);
        }
    "#;
    parity_expected(source, "changed\n");
}

#[test]
fn custom_error_propagates_across_functions_methods_and_interfaces() {
    let source = r#"
        interface Worker {
            func run(n int, reason string) int throws;
            func total() int;
        }
        struct Failure impl Error {
            reason string;
            func message() string { return this.reason; }
        }
        struct Failing impl Worker {
            count int;
            func run(n int, reason string) int throws {
                defer { this.count += 1; std.io.print("w1"); }
                if n < 0 {
                    defer { this.count += 10; std.io.print("w2"); }
                    throw Failure{reason:"bad:" + reason};
                }
                return n * 2;
            }
            func total() int { return this.count; }
        }
        func helper(reason string) int throws {
            defer { std.io.print("h"); }
            throw Failure{reason:"fn:" + reason};
        }
        func relay(reason string) int throws {
            defer { std.io.print("r"); }
            return try helper(reason);
        }
        func main() {
            std.io.print("m");
            var worker Worker = Failing{count:0};
            try {
                worker.run(-1, "x");
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "bad:x");
                assert_eq(e.message, "bad:x");
                std.io.print("c1");
            }
            assert_eq(worker.total(), 11);
            try {
                worker.run(3, "ok");
            } catch e {
                panic("unexpected");
            }
            assert_eq(worker.total(), 12);
            try {
                relay("y");
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "fn:y");
                std.io.print("c2");
            }
            std.io.println("done");
        }
    "#;
    parity_expected_with_memory(source, "mw2w1c1w1hrc2done\n");
}

#[test]
fn custom_error_through_callables_closures_and_collection_callbacks() {
    let source = r#"
        use std.collection as c;
        struct Failure impl Error {
            tag string;
            detail string;
            func message() string { return this.tag + "/" + this.detail; }
        }
        struct Bound {
            calls int;
            func fail(x int) bool throws {
                this.calls += 1;
                if x == 2 {
                    throw Failure{tag:"bound", detail:"filter"};
                }
                return true;
            }
        }
        func failAt2(x int) int throws {
            std.io.print("n");
            if x == 2 {
                throw Failure{tag:"named", detail:"map"};
            }
            return x + 10;
        }
        func main() {
            var box = Bound{calls:0};
            const bound = box.fail;
            try {
                [5, 2, 7].filter(bound);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "bound/filter");
                assert_eq(e.message, "bound/filter");
            }
            assert_eq(box.calls, 2);

            try {
                [1, 2, 3].map(failAt2);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "named/map");
                assert_eq(e.message, "named/map");
            }

            var anyCalls = 0;
            const anyFail = func(x int) bool throws {
                anyCalls += 1;
                throw Failure{tag:"closure", detail:"any"};
            };
            try {
                c.any([1, 2, 3], anyFail);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "closure/any");
            }
            assert_eq(anyCalls, 1);

            var foldCalls = 0;
            const foldFail = func(acc int, x int) int throws {
                foldCalls += 1;
                if x == 2 {
                    throw Failure{tag:"closure", detail:"fold"};
                }
                return acc + x;
            };
            try {
                c.fold([1, 2, 3], 0, foldFail);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "closure/fold");
            }
            assert_eq(foldCalls, 2);

            var compareCalls = 0;
            const compareFail = func(a int, b int) bool throws {
                compareCalls += 1;
                throw Failure{tag:"closure", detail:"sorted"};
            };
            try {
                c.sorted([3, 1, 2], compareFail);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "closure/sorted");
            }
            assert_eq(compareCalls, 1);

            var mapCalls = 0;
            const mapFail = func(x int) int throws {
                mapCalls += 1;
                if x == 2 {
                    throw Failure{tag:"closure", detail:"map"};
                }
                return x;
            };
            try {
                [1, 2, 3].map(mapFail);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "closure/map");
            }
            assert_eq(mapCalls, 2);

            std.io.println(box.calls + anyCalls + foldCalls + compareCalls + mapCalls);
        }
    "#;
    parity_expected_with_memory(source, "nn8\n");
}

#[test]
fn custom_error_storage_fields_lists_arrays_enums_nullable() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            code int;
            func message() string { return this.reason; }
        }
        struct Holder {
            failure Error;
            concrete Failure;
            maybe Error?;
            errors List[Error];
            fixed Array[Error,2];
            concreteList List[Failure];
        }
        enum Outcome {
            failed(Error);
            concrete(Failure);
            ok(int);
        }
        func main() {
            const a = Failure{reason:"a", code:1};
            const b = Failure{reason:"a", code:1};
            const c = Failure{reason:"different", code:2};
            assert_eq(a, b);
            assert(a != c);
            const errorList List[Error] = [a, Error("std")];
            const failureList List[Failure] = [a, c];
            const errorArray = Array[Error,2]([c, Error("arr")]);
            var holder = Holder{
                failure: a,
                concrete: b,
                maybe: null,
                errors: errorList,
                fixed: errorArray,
                concreteList: failureList,
            };
            assert_eq(holder.failure.message(), "a");
            assert_eq(holder.failure.message, "a");
            assert_eq(holder.concrete.reason, "a");
            assert_eq(holder.concrete.code, 1);
            assert_eq(holder.errors[0].message(), "a");
            assert_eq(holder.errors[1].message, "std");
            assert_eq(holder.fixed[0].message(), "different");
            assert_eq(holder.fixed[1].message, "arr");
            assert_eq(holder.concreteList[1].message(), "different");

            const copy = holder;
            holder.concrete.reason = "changed";
            holder.fixed[0] = Failure{reason:"new", code:9};
            holder.failure = c;
            assert_eq(holder.concrete.message(), "changed");
            assert_eq(copy.concrete.message(), "a");
            assert_eq(holder.fixed[0].message(), "new");
            assert_eq(copy.fixed[0].message(), "different");
            assert_eq(holder.failure.message(), "different");
            assert_eq(copy.failure.message(), "a");
            holder.errors[0] = Failure{reason:"list-error", code:3};
            assert_eq(errorList[0].message(), "list-error");
            assert_eq(copy.errors[0].message(), "list-error");

            var maybe Error? = null;
            assert_eq(maybe?.message ?? "missing", "missing");
            maybe = c;
            if maybe != null {
                assert_eq(maybe.message(), "different");
                assert_eq(maybe.message, "different");
            }
            assert_eq(maybe?.message ?? "missing", "different");
            var maybeConcrete Failure? = null;
            assert_eq(maybeConcrete?.reason ?? "missing", "missing");
            maybeConcrete = a;
            if maybeConcrete != null {
                assert_eq(maybeConcrete.message(), "a");
                assert_eq(maybeConcrete?.reason ?? "x", "a");
            }

            const outcomes List[Outcome] = [Outcome.failed(a), Outcome.concrete(c), Outcome.ok(7)];
            var seen = 0;
            for outcome in outcomes {
                switch outcome {
                    case Outcome.failed(err):
                        assert_eq(err.message(), "a");
                        const typed Error = err;
                        assert_eq(typed.message, "a");
                        seen += 1;
                    case Outcome.concrete(failure):
                        assert_eq(failure.reason, "different");
                        assert_eq(failure.message(), "different");
                        seen += 2;
                    case Outcome.ok(n):
                        assert_eq(n, 7);
                        seen += 4;
                }
            }
            assert_eq(seen, 7);
            std.io.println(holder);
            std.io.println(outcomes);
            std.io.println(maybe);
            std.io.println(a);
        }
    "#;
    parity_with_memory(source);
}

#[test]
fn custom_error_memory_receipts_cleanup_on_throw_and_catch() {
    let source = r#"
        struct Failure impl Error {
            label string;
            items List[string];
            fixed Array[string,2];
            func message() string { return this.label + this.items[0] + this.fixed[1]; }
        }
        func raise(text string) int throws {
            defer { std.io.print("d"); }
            const local = ["x", text];
            throw Failure{label:"raised", items:local, fixed:Array[string,2](["p","q"])};
        }
        func main() int {
            var caught = 0;
            try {
                raise("y");
            } catch e {
                assert_eq(e.message(), "raisedxq");
                assert_eq(e.message, "raisedxq");
                caught += 1;
            }
            var shared Error = Failure{label:"cell", items:["m"], fixed:Array[string,2](["n","o"])};
            var calls = 0;
            const trigger = func() int throws {
                calls += 1;
                defer { calls += 10; }
                throw shared;
            };
            try {
                trigger();
            } catch e {
                assert_eq(e.message(), "cellmo");
                assert_eq(e.message, "cellmo");
            }
            assert_eq(calls, 11);
            std.io.print("!");
            return caught;
        }
    "#;
    let (checked, module) = compiled(source);
    let stats = MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats)
        .unwrap_or_else(|e| panic!("{source}\n{e}"));
    let reference =
        yuz::runtime::execute(checked.program()).unwrap_or_else(|e| panic!("{source}\n{e}"));
    assert_eq!(actual.stdout, "d!", "{source}");
    assert_eq!(actual.stdout, reference.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    assert_eq!(actual.value.as_int(), Some(1));
    drop(actual);
    drop(reference);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "{source}"
    );

    let uncaught = r#"
        struct Failure impl Error {
            label string;
            items List[string];
            fixed Array[string,2];
            func message() string { return this.label + this.items[0] + this.fixed[1]; }
        }
        func main() throws {
            const held = Failure{label:"escaped", items:["a","b"], fixed:Array[string,2](["c","d"])};
            throw held;
        }
    "#;
    let (checked, module) = compiled(uncaught);
    let stats = MemoryStats::default();
    let vm_error =
        execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap_err();
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert_eq!(vm_error.message, "uncaught Error: escapedad");
    assert_eq!(vm_error.message, reference_error.message);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn uncaught_custom_error_message_and_span_match_reference() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            func message() string { return "custom:" + this.reason; }
        }
        func mark(x int) {}
        func main() throws {
            defer { mark(1); }
            throw Failure{reason:"escaped"};
        }
    "#;
    let (checked, module) = compiled(source);
    let stats = MemoryStats::default();
    let mut witness = MarkWitness(Vec::new());
    let vm_error = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert_eq!(vm_error.message, "uncaught Error: custom:escaped");
    assert_eq!(vm_error.message, reference_error.message);
    assert_eq!(vm_error.span, reference_error.span);
    assert_eq!(witness.0, vec![1]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn custom_error_with_ref_and_throws_methods() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            code int;
            func message() string { return this.reason; }
            func bump(ref total int, delta int) int throws {
                if this.code < 0 {
                    throw Failure{reason:this.reason + "!", code:this.code};
                }
                this.code += delta;
                total += this.code;
                return this.code;
            }
            func tag(prefix string) string { return prefix + this.reason; }
        }
        func main() {
            var failure = Failure{reason:"start", code:2};
            var total = 10;
            var bumped = 0;
            try {
                bumped = failure.bump(ref total, 3);
            } catch e {
                panic("unexpected");
            }
            assert_eq(bumped, 5);
            assert_eq(total, 15);
            assert_eq(failure.code, 5);
            assert_eq(failure.tag(">"), ">start");
            failure.reason += ":mutated";
            const snapshot = failure;
            const negative = Failure{reason:"negative", code:-4};
            try {
                negative.bump(ref total, 1);
            } catch e {
                assert_eq(e.message(), "negative!");
                assert_eq(e.message, "negative!");
            }
            assert_eq(total, 15);
            failure.reason = "thrown";
            failure.code = 9;
            try {
                throw failure;
            } catch e {
                assert_eq(e.message(), "thrown");
                assert_eq(e.message, "thrown");
            }
            assert_eq(failure.code, 9);
            assert_eq(snapshot.reason, "start:mutated");
            assert_eq(snapshot.code, 5);
            std.io.println(failure);
            std.io.println(snapshot);
        }
    "#;
    parity(source);
}

#[test]
fn custom_error_in_generic_helpers_and_interfaces() {
    let source = r#"
        interface Label {
            func label() string;
        }
        struct Failure impl Error, Label {
            reason string;
            func message() string { return this.reason; }
            func label() string { return "failure:" + this.reason; }
        }
        func keep[T Error](value T) T { return value; }
        func raise[T Error](value T) int throws { throw value; }
        func describe(value Label) string { return value.label(); }
        func describeGeneric[T Label](value T) string { return value.label(); }
        func relay(value Label) string { return describe(value); }
        func readError(value Error) string { return value.message() + "|" + value.message; }
        func main() {
            const failure = Failure{reason:"generic"};
            assert_eq(failure.message(), "generic");
            const kept = keep[Failure](failure);
            assert_eq(kept.message(), "generic");
            const asError Error = keep[Failure](failure);
            assert_eq(readError(asError), "generic|generic");
            assert_eq(asError.message(), "generic");
            assert_eq(asError.message, "generic");
            const labelled Label = failure;
            assert_eq(describe(labelled), "failure:generic");
            assert_eq(relay(failure), "failure:generic");
            assert_eq(describeGeneric[Failure](failure), "failure:generic");
            try {
                raise[Failure](failure);
                panic("unreachable");
            } catch e {
                assert_eq(e.message(), "generic");
                assert_eq(e.message, "generic");
            }
            std.io.println(describe(labelled));
            std.io.println(asError.message);
        }
    "#;
    parity_expected(source, "failure:generic\ngeneric\n");
}

#[test]
fn custom_error_formatting_printing_and_equality() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            code int;
            func message() string { return this.reason; }
        }
        struct Pair {
            failure Failure;
            error Error;
        }
        func main() {
            const a = Failure{reason:"same", code:1};
            const b = Failure{reason:"same", code:1};
            const c = Failure{reason:"same", code:2};
            assert(a == b);
            assert(a != c);
            assert_eq(a, b);
            assert_eq(Error("std"), Error("std"));
            assert(Error("std") != Error("other"));
            const left Error = a;
            const right Error = b;
            assert_eq(left, right);
            const all List[Error] = [a, Error("std"), c];
            const pair = Pair{failure:a, error:right};
            std.io.println(a);
            std.io.println(Error("std"));
            std.io.println(left);
            std.io.println(all);
            std.io.println(pair);
        }
    "#;
    let expected = concat!(
        "Failure { code: 1, reason: same }\n",
        "Error { message: std }\n",
        "Failure { code: 1, reason: same }\n",
        "[Failure { code: 1, reason: same }, Error { message: std }, Failure { code: 2, reason: same }]\n",
        "Pair { error: Failure { code: 1, reason: same }, failure: Failure { code: 1, reason: same } }\n",
    );
    parity_expected(source, expected);
}

#[test]
fn custom_error_malformed_bytecode_and_shape_checks() {
    for source in [
        "struct Failure impl Error {reason string;}",
        "struct Failure impl Error {message string;}",
        "struct Failure impl Error {func message() int {return 1;}}",
        "struct Failure impl Error {func message() string throws {return \"\";}}",
        "struct Failure impl Error {func message(prefix string) string {return prefix;}}",
        "struct Failure impl Error {func message() string? {return null;}}",
        "struct Failure impl Error {func message[T]() string {return \"\";}}",
    ] {
        let error = yuz::compile_checked(source).unwrap_err();
        assert!(
            error.message.contains("Error requires message() string"),
            "wanted Error requires message() string, got {error}\n{source}"
        );
    }

    let prefix =
        "struct Failure impl Error {reason string; func message() string {return this.reason;}}";
    for (body, needle) in [
        (
            "func fail() int throws {throw Failure{reason:\"x\"};}func main(){const value=fail();}",
            "requires try",
        ),
        (
            "func fail() int throws {throw Failure{reason:\"x\"};}func main() throws {fail();}",
            "requires try",
        ),
        (
            "func main(){throw Failure{reason:\"x\"};}",
            "requires throws",
        ),
    ] {
        let source = format!("{prefix}{body}");
        let error = yuz::compile_checked(&source).unwrap_err();
        assert!(
            error.message.contains(needle),
            "wanted {needle:?}, got {error}\n{source}"
        );
    }
    for source in [
        format!("{prefix}func main(){{const f=Failure{{reason:\"x\"}};f.message(1);}}"),
        format!(
            "{prefix}func main() throws {{throw plain();}}func plain() int {{std.io.println(\"must not run\");return 1;}}"
        ),
        "struct Plain{reason string;}func main() throws{throw Plain{reason:\"x\"};}".to_string(),
    ] {
        assert!(yuz::compile_checked(&source).is_err(), "accepted {source}");
    }

    let source = r#"
        struct Failure impl Error {
            reason string;
            func message() string { return "rt:" + this.reason; }
        }
        func fail() int throws { throw Failure{reason:"round"}; }
        func main() string {
            var text = "";
            try {
                fail();
            } catch e {
                text = e.message();
            }
            return text;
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
    assert_eq!(actual.value.to_string(), "rt:round");
    let mut old = decoded.clone();
    old.version = 0;
    assert!(
        vm::verify::verify(&old)
            .unwrap_err()
            .message
            .contains("version")
    );
}

#[test]
fn custom_error_panic_defers_and_nested_try_cleanup() {
    let source = r#"
        struct Failure impl Error {
            reason string;
            func message() string { return this.reason; }
        }
        func mark(x int) {}
        func main() {
            defer { mark(3); }
            try {
                defer { mark(2); }
                try {
                    throw Failure{reason:"nested"};
                } catch e {
                    mark(1);
                    assert_eq(e.message(), "nested");
                }
                panic("defect");
            } catch e {
                mark(99);
            }
        }
    "#;
    let (checked, module) = compiled(source);
    let stats = MemoryStats::default();
    let mut witness = MarkWitness(Vec::new());
    let vm_error = execute::execute_with_native_and_memory_stats(
        &module,
        &Options::default(),
        &mut witness,
        &stats,
    )
    .unwrap_err();
    let reference_error = yuz::runtime::execute(checked.program()).unwrap_err();
    assert!(vm_error.message.contains("panic: defect"), "{vm_error}");
    assert!(
        reference_error.message.contains("panic: defect"),
        "{reference_error}"
    );
    assert_eq!(witness.0, vec![1, 2, 3]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
