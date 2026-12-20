#![cfg(feature = "llvm-jit")]
use std::{path::PathBuf, rc::Rc};
use yuz::{
    jit::{emit, native},
    vm::{
        execute::{self, HeapString, NativeDispatcher, Options, Value},
        lower,
    },
};

fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}

fn library() -> PathBuf {
    native::library_path().unwrap()
}

fn policy(hot_threshold: u64) -> native::TieringPolicy {
    native::TieringPolicy {
        hot_threshold,
        max_compiled_functions: 8,
    }
}

fn int_value(value: i64) -> Value {
    Value::Int {
        value: value as u64,
        bits: 64,
        signed: true,
    }
}

fn string_value(value: &str) -> Value {
    Value::String(Rc::new(HeapString::new(value)))
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_values_literals_operators_builtins_and_calls_match_vm() {
    let m = module(
        r#"
        use std.io;
        func identity(s string) string { return s; }
        func literal() string { return "a\"b\\c\n\0猫😀"; }
        func empty() string { return ""; }
        func charLen(s string) int { return s.len(); }
        func concat(a string, b string) string { return a + b; }
        func eq(a string, b string) bool { return a == b; }
        func ne(a string, b string) bool { return a != b; }
        func lt(a string, b string) bool { return a < b; }
        func le(a string, b string) bool { return a <= b; }
        func gt(a string, b string) bool { return a > b; }
        func ge(a string, b string) bool { return a >= b; }
        func assertSame(a string, b string) { assert_eq(a, b); }
        func contains(a string, b string) bool { return std.string.contains(a, b); }
        func startsWith(a string, b string) bool { return std.string.startsWith(a, b); }
        func endsWith(a string, b string) bool { return std.string.endsWith(a, b); }
        func indexOf(a string, b string) int { return std.string.indexOf(a, b); }
        func lastIndexOf(a string, b string) int { return std.string.lastIndexOf(a, b); }
        func trim(s string) string { return std.string.trim(s); }
        func trimStart(s string) string { return std.string.trimStart(s); }
        func trimEnd(s string) string { return std.string.trimEnd(s); }
        func toLower(s string) string { return std.string.toLower(s); }
        func toUpper(s string) string { return std.string.toUpper(s); }
        func replace(s string, from string, to string) string { return std.string.replace(s, from, to); }
        func direct(s string) string { return identity(concat(s, "!")); }
        func main() {
            io.println(identity("猫😀"));
            io.println(literal());
            io.println(empty());
            io.println(charLen("A猫😀"));
            io.println(concat("猫", "😀"));
            io.println(eq("abc", "abc"));
            io.println(ne("abc", "abd"));
            io.println(lt("abc", "abd"));
            io.println(le("abc", "abc"));
            io.println(gt("abd", "abc"));
            io.println(ge("abc", "abc"));
            assertSame("猫😀", "猫😀");
            io.println(contains("A猫😀B", "猫😀"));
            io.println(startsWith("猫😀", "猫"));
            io.println(endsWith("猫😀", "😀"));
            io.println(indexOf("a猫b猫", "猫"));
            io.println(lastIndexOf("a猫b猫", "猫"));
            io.println(indexOf("abc", ""));
            io.println(lastIndexOf("a猫", ""));
            io.println(indexOf("abc", "z"));
            io.println(trim(" \t 猫 \n"));
            io.println(trimStart(" \t 猫 \n"));
            io.println(trimEnd(" \t 猫 \n"));
            io.println(toLower("İΟΣ"));
            io.println(toUpper("猫ß"));
            io.println(replace("a猫b猫", "猫", "😀"));
            io.println(replace("abc", "", "-"));
            io.println(direct("native"));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    for expected in [
        "identity",
        "literal",
        "empty",
        "charLen",
        "concat",
        "eq",
        "ne",
        "lt",
        "le",
        "gt",
        "ge",
        "assertSame",
        "contains",
        "startsWith",
        "endsWith",
        "indexOf",
        "lastIndexOf",
        "trim",
        "trimStart",
        "trimEnd",
        "toLower",
        "toUpper",
        "replace",
        "direct",
    ] {
        assert!(
            eligible
                .iter()
                .any(|id| m.functions[*id as usize].name == expected),
            "string helper {expected} should be native eligible"
        );
    }
    let main = m.functions.iter().position(|f| f.name == "main").unwrap() as u32;
    assert!(
        !eligible.contains(&main),
        "io.println main remains VM-executed and dispatches native string helpers"
    );
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(
        report.native_calls > 0,
        "VM main must call compiled native string kernels"
    );
    assert!(report.execution.stdout.contains("猫SS"));
    assert!(report.execution.stdout.contains("-a-b-c-"));
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_entry_returns_owned_value_and_releases_locals() {
    let m = module(
        r#"
        func main() string { return "猫" + std.string.toUpper("ß"); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible, vec![m.entry]);
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, 1);
    assert_eq!(report.native_calls, 1);
    let Value::String(value) = &report.execution.value else {
        panic!("string entry result expected");
    };
    assert_eq!(&***value, "猫SS");
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_string_hot_loop_osr_matches_vm_sync_and_async() {
    let m = module(
        r#"
        use std.io;
        func hot(n int) string {
            var label = "seed";
            var total = 0;
            for i in 0..n {
                total += i;
                if i % 1024 == 0 { label = "x"; }
                if i == n - 1 { label = label + "!"; }
            }
            if total >= 0 { return std.string.toUpper(label) + ":ok"; }
            return "unreachable";
        }
        func main() { io.println(hot(1000000)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "hot");
    let expected = execute::execute(&m).unwrap();
    let tiering = policy(4);
    let sync = native::execute_tiered(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(sync.execution, expected);
    assert_eq!(sync.compiled_functions, 1);
    assert!(sync.native_calls >= 1);
    assert_eq!(sync.vm_calls, 1);
    assert_eq!(sync.compilation_failures, 0);
    assert!(sync.last_compile_error.is_none());
    let asynchronous =
        native::execute_tiered_async(&m, &Options::default(), tiering, &library()).unwrap();
    assert_eq!(asynchronous.execution, expected);
    assert_eq!(asynchronous.compiled_functions, 1);
    assert!(asynchronous.native_calls >= 1);
    assert_eq!(asynchronous.vm_calls, 1);
    assert_eq!(asynchronous.compilation_failures, 0);
    assert!(asynchronous.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn direct_native_calls_mix_scalar_and_string_while_recursion_stays_vm() {
    let m = module(
        r#"
        use std.io;
        func label(n int) string {
            if n > 0 { return "positive"; }
            return "other";
        }
        func count(s string) int { return s.len(); }
        func combine(s string, n int) string { return s + label(n); }
        func mixed(a string, b string) string {
            if count(a) > 0 { return b + ":" + a; }
            return a;
        }
        func recursive(s string, n int) string {
            if n == 0 { return s; }
            return recursive(s, n - 1);
        }
        func main() {
            io.println(combine("cat", 3));
            io.println(mixed("猫", "dog"));
            io.println(mixed("", "狗"));
            assert_eq(count(combine("猫", 0)), 6);
            io.println(recursive("rec", 3));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    for expected in ["label", "count", "combine", "mixed"] {
        assert!(
            names.contains(&expected),
            "mixed scalar/String helper {expected} should be native eligible"
        );
    }
    assert!(
        !names.contains(&"recursive"),
        "direct recursion must stay VM-ineligible even with String signatures"
    );
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls >= 5);

    let combine_id = m
        .functions
        .iter()
        .position(|f| f.name == "combine")
        .unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let mut steps = 0;
    let value = dispatcher
        .call(
            &m,
            combine_id,
            &[string_value("x"), int_value(2)],
            &mut steps,
        )
        .unwrap()
        .unwrap();
    let Value::String(text) = value else {
        panic!("string result expected");
    };
    assert_eq!(&**text, "xpositive");
    assert!(steps > 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn string_failures_release_live_values_and_map_exact_diagnostics_without_replay() {
    let cases = [
        (
            r#"
            use std.io;
            func fail(s string, n int) string {
                const held = std.string.toUpper(s);
                const q = 1 / n;
                if q > 0 { return held; }
                return held;
            }
            func main() { fail("猫", 0); io.println("done"); }
            "#,
            "division by zero",
            "LLVM: division by zero",
        ),
        (
            r#"
            use std.io;
            func fail(s string, n int) string {
                const held = std.string.trim(s);
                assert(n == 1);
                return held;
            }
            func main() { fail(" 猫 ", 0); io.println("done"); }
            "#,
            "assertion failed",
            "LLVM: assertion failed",
        ),
        (
            r#"
            use std.io;
            func fail(s string, t string) string {
                const held = std.string.toUpper(s);
                assert_eq(held, t);
                return held;
            }
            func main() { fail("ß", "no"); io.println("done"); }
            "#,
            "assert_eq failed",
            "LLVM: assert_eq failed",
        ),
        (
            r#"
            use std.io;
            func fail(s string, n int) char {
                const held = std.string.trim(s);
                const bad = char(n);
                return bad;
            }
            func main() { fail(" 猫 ", -1); io.println("done"); }
            "#,
            "invalid Unicode scalar",
            "LLVM: invalid Unicode scalar",
        ),
        (
            r#"
            use std.io;
            func fail(s string, n int) string {
                const held = std.string.toUpper(s);
                switch n { case 1: return held; }
                return held;
            }
            func main() { fail("猫", 2); io.println("done"); }
            "#,
            "non-exhaustive match: no arm matched",
            "non-exhaustive match: no arm matched",
        ),
    ];
    for (source, fragment, message) in cases {
        let m = module(source);
        let eligible = emit::eligible_functions(&m).unwrap();
        let fail = m.functions.iter().position(|f| f.name == "fail").unwrap();
        assert!(
            eligible.contains(&(fail as u32)),
            "{fragment}: String fail function must be dispatcher-called native"
        );
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(fragment), "{fragment}: {vm}");
        let actual = native::execute(&m).unwrap_err();
        assert_eq!(actual.span, vm.span, "{fragment}: {actual}");
        assert_eq!(actual.message, message, "{fragment}");
    }

    // Repeated failing native calls must balance the borrowed argument count
    // and release every live String register without double free.
    let m = module(cases[0].0);
    let fail = m.functions.iter().position(|f| f.name == "fail").unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let argument = string_value("猫");
    for _ in 0..64 {
        let mut steps = 0;
        let error = dispatcher
            .call(&m, fail, &[argument.clone(), int_value(0)], &mut steps)
            .unwrap_err();
        assert!(error.message.contains("division by zero"));
        let Value::String(rc) = &argument else {
            unreachable!()
        };
        assert_eq!(
            Rc::strong_count(rc),
            1,
            "failed native call must release its retained String argument"
        );
    }

    // A managed VM caller runs its defer cleanup for the terminal native
    // diagnostic without replaying or catching it.
    let m = module(
        r#"
        func fail(s string, d int) string {
            var held = std.string.toUpper(s);
            const q = 1 / d;
            return held;
        }
        func main() {
            defer { assert(false); }
            try { fail("猫", 0); } catch e { panic("incorrect catch"); }
        }
    "#,
    );
    let expected = execute::execute(&m).unwrap_err();
    assert!(
        expected.message.contains("assertion failed"),
        "managed caller defer cleanup must run: {expected}"
    );
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(1)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(actual, expected);
    assert!(dispatcher.compiled_functions() >= 1);
    assert!(dispatcher.native_calls >= 1);
    assert_eq!(dispatcher.compilation_failures, 0);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn string_ownership_survives_repeated_vm_dispatches_and_direct_calls() {
    let m = module(
        r#"
        use std.io;
        func passthrough(s string) string { return s; }
        func decorate(s string) string { return "[" + std.string.toUpper(s) + "]"; }
        func main() {
            assert_eq(passthrough("ok"), "ok");
            var total = 0;
            for i in 0..1000 {
                const value = decorate("猫ß");
                assert_eq(value, "[猫SS]");
                total += value.len();
            }
            io.println(total);
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let expected = execute::execute(&m).unwrap();
    for _ in 0..3 {
        let report = native::execute_report(&m, &Options::default()).unwrap();
        assert_eq!(report.execution, expected);
        assert_eq!(report.compiled_functions, eligible.len());
        assert_eq!(
            report.native_calls, 1001,
            "passthrough once plus each VM loop iteration dispatching decorate once"
        );
    }

    let passthrough = m
        .functions
        .iter()
        .position(|f| f.name == "passthrough")
        .unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let argument = string_value("猫😀");
    for _ in 0..1000 {
        let mut steps = 0;
        let result = dispatcher
            .call(&m, passthrough, std::slice::from_ref(&argument), &mut steps)
            .unwrap()
            .unwrap();
        let Value::String(returned) = &result else {
            panic!("string result expected");
        };
        assert_eq!(&***returned, "猫😀");
        let Value::String(argument_rc) = &argument else {
            unreachable!()
        };
        assert_eq!(
            Rc::strong_count(argument_rc),
            2,
            "caller argument plus returned native handle"
        );
        drop(result);
        assert_eq!(
            Rc::strong_count(argument_rc),
            1,
            "dropping the returned handle leaves the caller argument owned"
        );
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn osr_string_loop_failure_releases_live_strings_and_reports_exact_span() {
    let m = module(
        r#"
        use std.io;
        func fail(n int) string {
            var result = "start";
            for i in 0..n {
                if i % 100 == 0 { result = std.string.toUpper("猫"); }
                if i == 50 {
                    const q = 1 / (i - 50);
                    if q > 0 { result = "never"; }
                }
            }
            return result;
        }
        func main() { io.println(fail(200)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert!(
        eligible
            .iter()
            .any(|id| m.functions[*id as usize].name == "fail")
    );
    assert!(
        !eligible
            .iter()
            .any(|id| m.functions[*id as usize].name == "main")
    );
    let vm = execute::execute(&m).unwrap_err();
    assert!(vm.message.contains("division by zero"), "{vm}");
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(2)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(
        actual.message,
        format!("LLVM: {}", vm.message.strip_prefix("VM: ").unwrap())
    );
    assert_eq!(actual.span, vm.span);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(dispatcher.vm_calls, 1);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
}
