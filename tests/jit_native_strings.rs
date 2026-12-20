#![cfg(feature = "llvm-jit")]
use std::{path::PathBuf, rc::Rc};
use yuz::{
    jit::{emit, native},
    vm::{
        execute::{
            self, HeapString, MemoryStats, NativeDispatcher, Options, ResourceLimits, Value,
        },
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
fn direct_native_calls_mix_scalar_and_string_and_allow_string_recursion() {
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
    for expected in ["label", "count", "combine", "mixed", "recursive"] {
        assert!(
            names.contains(&expected),
            "mixed scalar/String helper {expected} should be native eligible"
        );
    }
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

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_index_and_slice_unicode_semantics_match_vm() {
    let m = module(
        r#"
        use std.io;
        use std.string as s;
        func at(text string, i int) char { return text[i]; }
        func first(text string) string { return text[..=1]; }
        func middle(text string) string { return text[1..3]; }
        func tail(text string) string { const rest = text[2:]; return rest; }
        func wrap(text string) string { return "[" + text + "]"; }
        func decorated(text string) string { return wrap(first(text)); }
        func sumCodes(text string) int {
            var total = 0;
            for i in 0..text.len() {
                const ch = text[i];
                total += int(ch);
            }
            return total;
        }
        func main() {
            const text = "A猫😀Bé";
            io.println(at(text, 0));
            io.println(at(text, 1));
            io.println(at(text, 2));
            io.println(at(text, 4));
            io.println(text.len());
            io.println(first(text));
            io.println(middle(text));
            io.println(tail(text));
            io.println(decorated(text));
            io.println(text[..]);
            io.println(text[1..=3]);
            io.println(text[2:2]);
            io.println(text[..0]);
            io.println(text[1:3][1:2]);
            io.println(text[1:3] + "!");
            io.println(s.contains(text[1..3], "😀"));
            assert_eq(text[1..3], "猫😀");
            assert_eq(middle("xa😀b"), "a😀");
            assert_eq(wrap(text[..=1]), "[A猫]");
            assert_eq(sumCodes("A猫😀"), 65 + 29483 + 128512);
            io.println(sumCodes("A猫😀Bé"));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    for expected in [
        "at",
        "first",
        "middle",
        "tail",
        "wrap",
        "decorated",
        "sumCodes",
    ] {
        assert!(
            eligible
                .iter()
                .any(|id| m.functions[*id as usize].name == expected),
            "string index/slice helper {expected} should be native eligible"
        );
    }
    let main = m.functions.iter().position(|f| f.name == "main").unwrap() as u32;
    assert!(!eligible.contains(&main));
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let middle_id = m.functions.iter().position(|f| f.name == "middle").unwrap() as u32;
    let at_id = m.functions.iter().position(|f| f.name == "at").unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let argument = string_value("猫a😀b");
    let mut steps = 0;
    let returned = dispatcher
        .call(&m, middle_id, std::slice::from_ref(&argument), &mut steps)
        .unwrap()
        .unwrap();
    let Value::String(slice) = &returned else {
        panic!("string slice result expected");
    };
    assert_eq!(&***slice, "a😀");
    let Value::String(argument_rc) = &argument else {
        unreachable!()
    };
    assert!(!Rc::ptr_eq(argument_rc, slice));
    assert_eq!(
        Rc::strong_count(argument_rc),
        1,
        "direct slice call must release its retained String argument"
    );
    drop(returned);
    let mut steps = 0;
    let ch = dispatcher
        .call(&m, at_id, &[argument.clone(), int_value(1)], &mut steps)
        .unwrap()
        .unwrap();
    assert_eq!(ch, Value::Char('a'));
    assert_eq!(Rc::strong_count(argument_rc), 1);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn string_index_and_slice_failures_map_exact_spans_and_release_live_values() {
    let cases = [
        (
            r#"
            use std.io;
            func fail(s string, i int) char {
                const held = std.string.toUpper(s);
                const ch = s[i];
                return ch;
            }
            func main() { fail("猫", 2); io.println("done"); }
            "#,
            "index out of bounds",
            "LLVM: index out of bounds",
        ),
        (
            r#"
            use std.io;
            func fail(s string, i int) char {
                const held = std.string.trim(s);
                const ch = s[i];
                return ch;
            }
            func main() { fail("猫", -1); io.println("done"); }
            "#,
            "negative index or slice bound",
            "LLVM: index out of bounds",
        ),
        (
            r#"
            use std.io;
            func fail(s string, end int) string {
                const held = std.string.toUpper(s);
                const part = s[0:end];
                return part;
            }
            func main() { fail("猫a😀", 4); io.println("done"); }
            "#,
            "slice bounds out of range",
            "LLVM: slice bounds out of range",
        ),
        (
            r#"
            use std.io;
            func fail(s string, start int) string {
                const held = std.string.trim(s);
                const part = s[start:];
                return part;
            }
            func main() { fail("猫a😀", -1); io.println("done"); }
            "#,
            "negative index or slice bound",
            "LLVM: slice bounds out of range",
        ),
        (
            r#"
            use std.io;
            func fail(s string, end int) string {
                const held = std.string.toUpper(s);
                const part = s[..=end];
                return part;
            }
            func main() { fail("猫a😀", 3); io.println("done"); }
            "#,
            "slice bounds out of range",
            "LLVM: slice bounds out of range",
        ),
    ];
    for (source, vm_fragment, native_message) in cases {
        let m = module(source);
        let eligible = emit::eligible_functions(&m).unwrap();
        let fail = m.functions.iter().position(|f| f.name == "fail").unwrap();
        assert!(
            eligible.contains(&(fail as u32)),
            "{vm_fragment}: failing String index/slice function must be native eligible"
        );
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains(vm_fragment), "{vm_fragment}: {vm}");
        let actual = native::execute(&m).unwrap_err();
        assert_eq!(actual.span, vm.span, "{vm_fragment}: {actual}");
        assert_eq!(actual.message, native_message, "{vm_fragment}");
    }

    // Repeated failing native calls must balance the borrowed argument count
    // and release every live String local without leaking or double-freeing.
    let index_module = module(cases[0].0);
    let index_fail = index_module
        .functions
        .iter()
        .position(|f| f.name == "fail")
        .unwrap() as u32;
    let slice_module = module(cases[2].0);
    let slice_fail = slice_module
        .functions
        .iter()
        .position(|f| f.name == "fail")
        .unwrap() as u32;
    for (m_case, fail, args, message) in [
        (
            &index_module,
            index_fail,
            vec![string_value("猫"), int_value(2)],
            "LLVM: index out of bounds",
        ),
        (
            &slice_module,
            slice_fail,
            vec![string_value("猫a😀"), int_value(4)],
            "LLVM: slice bounds out of range",
        ),
    ] {
        let mut dispatcher = native::Dispatcher::new(m_case, &library()).unwrap();
        let Value::String(argument) = &args[0] else {
            unreachable!()
        };
        for _ in 0..64 {
            let mut steps = 0;
            let error = dispatcher
                .call(m_case, fail, &args, &mut steps)
                .unwrap_err();
            assert_eq!(error.message, message);
            assert_eq!(Rc::strong_count(argument), 1);
        }
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn tiered_string_index_and_slice_hot_loop_osr_matches_vm_sync_and_async() {
    let m = module(
        r#"
        use std.io;
        func scan(s string, n int) int {
            var total = 0;
            var last = "";
            for i in 0..n {
                const c = s[i % s.len()];
                const part = s[0..=1];
                total += int(c) + part.len();
                last = part;
            }
            if n > 0 { assert_eq(last, s[0..=1]); }
            return total;
        }
        func main() { io.println(scan("A猫😀", 100000)); }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), 1);
    assert_eq!(m.functions[eligible[0] as usize].name, "scan");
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
fn osr_string_index_failure_releases_live_strings_and_reports_exact_span() {
    let m = module(
        r#"
        use std.io;
        func fail(s string, n int) int {
            var label = std.string.toUpper("猫");
            var total = 0;
            for i in 0..n {
                if i == 50 {
                    const bad = s[i];
                    total += int(bad);
                }
                total += label.len();
            }
            return total;
        }
        func main() { io.println(fail("猫😀", 200)); }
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
    assert!(vm.message.contains("index out of bounds"), "{vm}");
    let mut dispatcher = native::TieredDispatcher::new(&m, &library(), policy(2)).unwrap();
    let actual =
        execute::execute_with_native(&m, &Options::default(), &mut dispatcher).unwrap_err();
    assert_eq!(actual.message, "LLVM: index out of bounds");
    assert_eq!(actual.span, vm.span);
    assert_eq!(dispatcher.compiled_functions(), 1);
    assert_eq!(dispatcher.native_calls, 1);
    assert_eq!(dispatcher.vm_calls, 1);
    assert_eq!(dispatcher.compilation_failures, 0);
    assert!(dispatcher.last_compile_error.is_none());
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn string_slice_ownership_balances_repeated_direct_calls_and_vm_dispatches() {
    let m = module(
        r#"
        use std.io;
        func cut(s string, start int, end int) string { return s[start..end]; }
        func at(s string, i int) char { return s[i]; }
        func main() {
            const text = "A猫😀B";
            assert_eq(cut(text, 1, 3), "猫😀");
            assert_eq(cut(text, 2, 2), "");
            assert_eq(at(text, 2), '😀');
            var total = 0;
            for i in 0..400 {
                const part = cut("A猫😀B", 1, 4);
                assert_eq(part, "猫😀B");
                total += int(at(part, 1));
            }
            io.println(total);
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    assert!(names.contains(&"cut"));
    assert!(names.contains(&"at"));
    assert!(!names.contains(&"main"));
    let expected = execute::execute(&m).unwrap();
    for _ in 0..2 {
        let report = native::execute_report(&m, &Options::default()).unwrap();
        assert_eq!(report.execution, expected);
        assert_eq!(report.compiled_functions, eligible.len());
        assert_eq!(
            report.native_calls,
            3 + 400 * 2,
            "three direct calls plus cut/at per VM loop iteration"
        );
    }

    let cut_id = m.functions.iter().position(|f| f.name == "cut").unwrap() as u32;
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let argument = string_value("A猫😀B");
    let mut args = [argument.clone(), int_value(1), int_value(3)];
    let Value::String(argument_rc) = &argument else {
        unreachable!()
    };
    for _ in 0..1000 {
        let mut steps = 0;
        let result = dispatcher
            .call(&m, cut_id, &args, &mut steps)
            .unwrap()
            .unwrap();
        let Value::String(returned) = &result else {
            panic!("string slice result expected");
        };
        assert_eq!(&***returned, "猫😀");
        assert!(
            !Rc::ptr_eq(argument_rc, returned),
            "slice result must be an independent owned String allocation"
        );
        assert_eq!(
            Rc::strong_count(argument_rc),
            2,
            "caller argument plus cloned call argument; kernel must release its retained handle"
        );
        drop(result);
    }
    args[1] = int_value(2);
    args[2] = int_value(2);
    let mut steps = 0;
    let empty = dispatcher
        .call(&m, cut_id, &args, &mut steps)
        .unwrap()
        .unwrap();
    let Value::String(empty_rc) = &empty else {
        panic!("empty slice must still return an owned String handle");
    };
    assert_eq!(&***empty_rc, "");
    assert!(!Rc::ptr_eq(argument_rc, empty_rc));
    assert_eq!(Rc::strong_count(argument_rc), 2);
    drop(empty);
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_allocations_charge_vm_memory_stats_and_release_them() {
    let m = module(
        r#"
        func build() string { return "ab" + "cd"; }
        func cut(text string) string { return text[0:3]; }
        func main() string {
            const first = build();
            const second = cut("wxyz");
            assert_eq(first, "abcd");
            assert_eq(second, "wxy");
            return first + second;
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    for expected in ["build", "cut"] {
        assert!(names.contains(&expected), "{expected} should be native eligible");
    }
    let stats = MemoryStats::default();
    let mut dispatcher = native::Dispatcher::new(&m, &library()).unwrap();
    let execution = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut dispatcher,
        &stats,
    )
    .unwrap();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(execution.value.to_string(), "abcdwxy");
    let live_bytes = stats.live_bytes();
    assert!(
        live_bytes > 0 && stats.live_allocations() > 0,
        "returned native String must stay charged to the shared VM stats"
    );
    drop(execution);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "dropping the returned native String releases its receipt"
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_budget_failures_match_vm_diagnostics_without_replay() {
    let concat = module(
        r#"
        func build() string { return "ab" + "cd"; }
        func main() string { return build(); }
    "#,
    );
    let options = Options {
        limits: ResourceLimits {
            string_bytes: Some(3),
            ..ResourceLimits::default()
        },
        ..Options::default()
    };
    let vm_error = execute::execute_with_options(&concat, &options).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&concat, &library()).unwrap();
    let stats = MemoryStats::default();
    let native_error = execute::execute_with_native_and_memory_stats(
        &concat,
        &options,
        &mut dispatcher,
        &stats,
    )
    .unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0),
        "failed native String allocation leaves no receipt"
    );

    let replace = module(
        r#"
        func sub(text string) string { return std.string.replace(text, "a", "xyz"); }
        func main() string { return sub("a"); }
    "#,
    );
    let options = Options {
        limits: ResourceLimits {
            string_bytes: Some(2),
            ..ResourceLimits::default()
        },
        ..Options::default()
    };
    let vm_error = execute::execute_with_options(&replace, &options).unwrap_err();
    let mut dispatcher = native::Dispatcher::new(&replace, &library()).unwrap();
    let stats = MemoryStats::default();
    let native_error = execute::execute_with_native_and_memory_stats(
        &replace,
        &options,
        &mut dispatcher,
        &stats,
    )
    .unwrap_err();
    assert!(dispatcher.native_calls > 0);
    assert_eq!(
        native_error.message.replacen("LLVM: ", "", 1),
        vm_error.message.replacen("VM: ", "", 1)
    );
    assert_eq!(native_error.span, vm_error.span);
    assert_eq!(
        (stats.live_bytes(), stats.live_allocations()),
        (0, 0)
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_string_split_chars_join_and_list_clone_match_vm() {
    let m = module(
        r#"
        use std.io;
        func splitJoin(text string, sep string) string {
            const parts = std.string.split(text, sep);
            return std.string.join(parts, "|");
        }
        func charsCount(text string) int {
            const chars = std.string.chars(text);
            return chars.len();
        }
        func cloneJoin(text string, sep string) string {
            const parts = std.string.split(text, sep);
            const copy = parts.clone();
            return std.string.join(copy, "+");
        }
        func main() {
            io.println(splitJoin("a猫b", "猫"));
            io.println(charsCount("A猫😀"));
            io.println(cloneJoin("x-y-z", "-"));
        }
    "#,
    );
    let eligible = emit::eligible_functions(&m).unwrap();
    let names: Vec<_> = eligible
        .iter()
        .map(|id| m.functions[*id as usize].name.as_str())
        .collect();
    for expected in ["splitJoin", "charsCount", "cloneJoin"] {
        assert!(
            names.contains(&expected),
            "{expected} should be native eligible: {names:?}"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Options::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.execution.stdout, "a|b\n3\nx+y+z\n");
    assert!(report.native_calls > 0);
}
