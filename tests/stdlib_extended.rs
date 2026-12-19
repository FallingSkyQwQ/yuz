//! Extended standard-library string and math coverage.
//!
//! The fixtures stay small and deterministic. Each valid program is executed
//! through both the checked VM bytecode path and the reference interpreter, and
//! allocation receipts are checked where ownership crosses calls or results.

use yuz::ast::Type;
use yuz::hir::{CheckedProgram, ErrorEffect};
use yuz::vm::{
    self,
    execute::{self, MemoryStats, Options},
    ir::Module,
};

fn checked(source: &str) -> CheckedProgram {
    yuz::compile_checked(source).unwrap_or_else(|error| panic!("{source}\n{error}"))
}

fn lowered(checked: &CheckedProgram, source: &str) -> Module {
    let module = vm::lower::lower_checked(checked, "main")
        .unwrap_or_else(|error| panic!("lower: {source}\n{error}"));
    vm::verify::verify(&module).unwrap_or_else(|error| panic!("verify: {source}\n{error}"));
    module
}

fn parity(source: &str) -> Module {
    let checked = checked(source);
    let module = lowered(&checked, source);
    let reference = yuz::runtime::execute(checked.program())
        .unwrap_or_else(|error| panic!("reference: {source}\n{error}"));
    let actual = execute::execute(&module).unwrap_or_else(|error| panic!("VM: {source}\n{error}"));
    assert_eq!(actual.stdout, reference.stdout, "{source}");
    assert_eq!(
        actual.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    module
}

fn local<'a>(checked: &'a CheckedProgram, name: &str) -> &'a yuz::hir::Binding {
    checked
        .semantics()
        .bindings
        .iter()
        .find(|binding| binding.name == name)
        .unwrap_or_else(|| panic!("missing binding `{name}`"))
}

fn assert_vm_releases(module: &Module) {
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(module, &Options::default(), &stats)
        .unwrap_or_else(|error| panic!("VM with stats: {error}"));
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn string_index_of_and_last_index_use_unicode_scalar_positions() {
    parity(
        r#"
        use std.string as s;
        func main() {
            const text = "猫a😀b猫a";
            assert_eq(s.indexOf(text, "猫"), 0);
            assert_eq(s.lastIndexOf(text, "猫"), 4);
            assert_eq(s.indexOf(text, "a"), 1);
            assert_eq(s.lastIndexOf(text, "a"), 5);
            assert_eq(s.indexOf(text, "😀"), 2);
            assert_eq(s.lastIndexOf(text, "😀"), 2);
            assert_eq(s.indexOf(text, "b"), 3);
            assert_eq(s.lastIndexOf(text, "b"), 3);
            assert_eq(s.indexOf(text, "😀b"), 2);
            assert_eq(s.indexOf(text, "猫a"), 0);
            assert_eq(s.lastIndexOf(text, "猫a"), 4);
            assert_eq(s.indexOf(text, "猫x"), -1);
            assert_eq(s.lastIndexOf(text, "猫x"), -1);
            assert_eq(s.indexOf(text, ""), 0);
            assert_eq(s.lastIndexOf(text, ""), 6);
            assert_eq(s.indexOf("", ""), 0);
            assert_eq(s.lastIndexOf("", ""), 0);
            assert_eq(s.indexOf("", "猫"), -1);
            assert_eq(s.lastIndexOf("", "猫"), -1);
            assert_eq(s.indexOf("猫猫", "猫"), 0);
            assert_eq(s.lastIndexOf("猫猫", "猫"), 1);

            std.io.println(s.indexOf(text, "猫"));
            std.io.println(s.lastIndexOf(text, "猫"));
            std.io.println(s.indexOf(text, "a"));
            std.io.println(s.lastIndexOf(text, "a"));
            std.io.println(s.indexOf(text, "😀b"));
            std.io.println(s.indexOf(text, "x"));
            std.io.println(s.lastIndexOf(text, ""));
        }
        "#,
    );
}

#[test]
fn string_trim_start_end_and_chars_preserve_unicode_scalars() {
    parity(
        r#"
        use std.string as s;
        func main() {
            const text = " \t\n　猫😀 \t　";
            assert_eq(s.trimStart(text), "猫😀 \t　");
            assert_eq(s.trimEnd(text), " \t\n　猫😀");
            assert_eq(s.trimStart(" \t\n　"), "");
            assert_eq(s.trimEnd(" \t\n　"), "");
            assert_eq(s.trimStart(""), "");
            assert_eq(s.trimEnd(""), "");
            assert_eq(s.trimStart("\u{200b} 猫 "), "\u{200b} 猫 ");
            assert_eq(s.trimEnd(" 猫 \u{200b}"), " 猫 \u{200b}");

            const letters = s.chars("a猫😀");
            assert_eq(letters.len(), 3);
            assert_eq(letters[0], 'a');
            assert_eq(letters[1], '猫');
            assert_eq(letters[2], '😀');

            const marks = s.chars("e\u{301}");
            assert_eq(marks.len(), 2);
            assert_eq(marks[0], 'e');
            assert_eq(marks[1], '\u{301}');

            const empty = s.chars("");
            assert_eq(empty.len(), 0);
            assert_eq(s.chars("猫").len(), 1);

            std.io.println(s.trimStart("　 猫 "));
            std.io.println(s.trimEnd(" 猫 　"));
            std.io.println(letters.len());
            std.io.println(letters[1]);
            std.io.println(marks.len());
        }
        "#,
    );
}

#[test]
fn string_operations_work_in_vm_reference_and_release_memory() {
    let module = parity(
        r#"
        use std.string as s;
        func inspect(text string) int {
            const start = s.trimStart(text);
            const end = s.trimEnd(text);
            const firstCat = s.indexOf(start, "猫");
            const lastA = s.lastIndexOf(end, "a");
            var letters = s.chars(end);
            letters.push('!');
            return firstCat + lastA + letters.len() + start.len() + end.len();
        }
        func main() int {
            const text = " \t猫a😀猫a　\n";
            const start = s.trimStart(text);
            const end = s.trimEnd(text);
            const index = s.indexOf(start, "猫");
            const last = s.lastIndexOf(end, "a");
            const letters = s.chars(end);
            assert_eq(start, "猫a😀猫a　\n");
            assert_eq(end, " \t猫a😀猫a");
            assert_eq(index, 0);
            assert_eq(last, 6);
            assert_eq(letters.len(), 7);
            assert_eq(letters[2], '猫');
            assert_eq(letters[4], '😀');
            assert_eq(letters[6], 'a');
            assert_eq(s.lastIndexOf("猫😀", ""), 2);
            assert_eq(s.trimStart(" \t\n　"), "");
            assert_eq(s.trimEnd("　\n\t "), "");

            std.io.println(s.trimStart("　猫 "));
            std.io.println(s.trimEnd(" 猫　"));
            std.io.println(s.indexOf("猫a猫", "a"));
            std.io.println(s.lastIndexOf("猫a猫", "猫"));
            std.io.println(letters.len());
            std.io.println(letters[4]);
            std.io.println(letters[6]);

            const total = inspect(text);
            assert_eq(total, 28);
            return total;
        }
        "#,
    );
    assert_vm_releases(&module);
}

#[test]
fn math_extended_functions_match_vm_and_reference() {
    parity(
        r#"
        use std.math as m;
        use std.math.tan as tangent;
        func main() float64 {
            assert_eq(m.tan(0), 0.0);
            assert_eq(m.tan(int8(0)), 0.0);
            assert_eq(tangent(0), 0.0);
            assert_eq(m.asin(0), 0.0);
            assert_eq(m.asin(float32(0)), 0.0);
            assert_eq(m.acos(1), 0.0);
            assert_eq(m.acos(uint16(1)), 0.0);
            assert_eq(m.atan(0), 0.0);
            assert_eq(m.atan(float64(0)), 0.0);
            assert_eq(m.atan2(0, 1), 0.0);
            assert_eq(m.atan2(int8(0), uint64(1)), 0.0);
            assert(m.atan2(1, 0) > 1.57 && m.atan2(1, 0) < 1.58);
            assert(m.atan2(0, -1) > 3.14 && m.atan2(0, -1) < 3.15);
            assert(m.atan(1) > 0.78 && m.atan(1) < 0.79);
            assert(m.asin(1) > 1.57 && m.asin(1) < 1.58);
            assert(m.acos(0) > 1.57 && m.acos(0) < 1.58);

            assert_eq(m.log10(1000), 3.0);
            assert_eq(m.log10(int32(1000)), 3.0);
            assert_eq(m.log2(8), 3.0);
            assert_eq(m.log2(1024), 10.0);
            assert_eq(m.log2(float32(8)), 3.0);

            assert_eq(m.sinh(0), 0.0);
            assert_eq(m.cosh(0), 1.0);
            assert_eq(m.tanh(0), 0.0);
            assert_eq(m.tanh(1000), 1.0);

            assert_eq(m.trunc(-1.5), -1.0);
            assert_eq(m.trunc(2.9), 2.0);
            assert_eq(m.trunc(int8(-3)), -3.0);
            assert_eq(m.trunc(uint8(3)), 3.0);
            assert_eq(m.trunc(float32(-2.9)), -2.0);

            std.io.println(m.log10(1000));
            std.io.println(m.log2(8));
            std.io.println(m.trunc(-1.5));
            std.io.println(m.cosh(0));
            std.io.println(m.tan(0));
            std.io.println(m.atan2(0, 1));
            std.io.println(m.sinh(0));
            return m.log2(float32(8));
        }
        "#,
    );
}

#[test]
fn math_extended_special_values_follow_float_semantics() {
    parity(
        r#"
        use std.math as m;
        func main() bool {
            assert(m.isNaN(m.log10(-1)));
            assert(m.isNaN(m.log2(-1)));
            assert(m.isNaN(m.asin(2)));
            assert(m.isNaN(m.asin(-2)));
            assert(m.isNaN(m.acos(2)));
            assert(m.isNaN(m.acos(-2)));
            assert(m.isNaN(m.atan(m.log10(-1))));
            assert(!m.isFinite(m.log10(0)) && !m.isNaN(m.log10(0)));
            assert(!m.isFinite(m.log2(0)) && !m.isNaN(m.log2(0)));
            assert(!m.isFinite(m.cosh(1000)) && !m.isNaN(m.cosh(1000)));
            assert(!m.isFinite(m.sinh(1000)) && !m.isNaN(m.sinh(1000)));
            assert(m.isFinite(m.tan(0)));
            assert(m.isFinite(m.atan2(1, 0)));
            assert(m.isFinite(m.tanh(1000)));
            assert(m.isFinite(m.log10(1000)));
            assert(m.isNaN(m.trunc(m.log10(-1))));
            assert(!m.isFinite(m.trunc(m.cosh(1000))));
            return m.isNaN(m.log10(-1));
        }
        "#,
    );
}

#[test]
fn extended_stdlib_checked_types_and_effects() {
    let program = checked(
        r#"
        use std.string as s;
        use std.math as m;
        func main() {
            const index = s.indexOf("猫a😀", "😀");
            const last = s.lastIndexOf("猫a😀", "a");
            const start = s.trimStart(" 猫 ");
            const end = s.trimEnd(" 猫 ");
            const chars = s.chars("猫😀");
            const tangent = m.tan(0);
            const arcsine = m.asin(0);
            const arccosine = m.acos(1);
            const arctangent = m.atan(0);
            const angle = m.atan2(0, 1);
            const base10 = m.log10(1000);
            const base2 = m.log2(8);
            const hyperbolicSine = m.sinh(0);
            const hyperbolicCosine = m.cosh(0);
            const hyperbolicTangent = m.tanh(0);
            const truncated = m.trunc(-1.5);
        }
        "#,
    );
    let chars = Type::Named("List".into(), vec![Type::named("char")]);
    for name in ["index", "last"] {
        assert_eq!(local(&program, name).ty, Type::named("int"), "{name}");
    }
    for name in ["start", "end"] {
        assert_eq!(local(&program, name).ty, Type::named("string"), "{name}");
    }
    assert_eq!(local(&program, "chars").ty, chars);
    for name in [
        "tangent",
        "arcsine",
        "arccosine",
        "arctangent",
        "angle",
        "base10",
        "base2",
        "hyperbolicSine",
        "hyperbolicCosine",
        "hyperbolicTangent",
        "truncated",
    ] {
        assert_eq!(local(&program, name).ty, Type::named("float64"), "{name}");
    }
    assert!(
        program
            .semantics()
            .expressions
            .values()
            .any(|expression| expression.ty == chars),
        "chars call expression has List[char] result type"
    );
    assert!(
        program
            .semantics()
            .expressions
            .values()
            .any(|expression| expression.ty == Type::named("float64")),
        "extended math call expression has float64 result type"
    );
    assert!(
        program
            .semantics()
            .expressions
            .values()
            .all(|expression| expression.error_effect == ErrorEffect::Infallible),
        "extended string/math calls are infallible"
    );
}

#[test]
fn extended_stdlib_rejects_bad_shape_before_execution() {
    for source in [
        // Wrong arity.
        r#"func main(){std.string.indexOf("a");}"#,
        r#"func main(){std.string.lastIndexOf("a","b","c");}"#,
        r#"func main(){std.string.trimStart();}"#,
        r#"func main(){std.string.trimEnd("a","b");}"#,
        r#"func main(){std.string.chars();}"#,
        r#"func main(){std.string.chars("a","b");}"#,
        r#"func main(){std.math.tan();}"#,
        r#"func main(){std.math.tan(1,2);}"#,
        r#"func main(){std.math.atan2(1);}"#,
        r#"func main(){std.math.atan2(1,2,3);}"#,
        r#"func main(){std.math.log10();}"#,
        r#"func main(){std.math.trunc(1,2);}"#,
        // Non-string arguments to string exports.
        r#"func main(){std.string.indexOf(1,"a");}"#,
        r#"func main(){std.string.indexOf("a",false);}"#,
        r#"func main(){std.string.lastIndexOf(1,"a");}"#,
        r#"func main(){std.string.trimStart(1);}"#,
        r#"func main(){std.string.trimEnd(true);}"#,
        r#"func main(){std.string.chars(1);}"#,
        r#"func main(){std.string.chars(["a"]);}"#,
        // Non-numeric arguments to math exports.
        r#"func main(){std.math.tan("x");}"#,
        r#"func main(){std.math.asin(true);}"#,
        r#"func main(){std.math.atan2(1,"x");}"#,
        r#"func main(){std.math.atan2("y",1);}"#,
        r#"func main(){std.math.log10(false);}"#,
        r#"func main(){std.math.log2([1]);}"#,
        r#"func main(){std.math.sinh("x");}"#,
        r#"func main(){std.math.tanh(true);}"#,
        r#"func main(){std.math.trunc("1");}"#,
        // Explicit ref arguments are rejected by every export.
        r#"func main(){var s="x";std.string.indexOf(ref s,"x");}"#,
        r#"func main(){var s="x";std.string.trimStart(ref s);}"#,
        r#"func main(){var s="x";std.string.trimEnd(ref s);}"#,
        r#"func main(){var s="x";std.string.chars(ref s);}"#,
        r#"func main(){var n=1;std.math.tan(ref n);}"#,
        r#"func main(){var n=1;std.math.atan2(1,ref n);}"#,
        r#"func main(){var n=1;std.math.trunc(ref n);}"#,
        // Explicit generic arguments are rejected by every export.
        r#"func main(){std.math.tan[float64](1);}"#,
        r#"func main(){std.math.atan2[float64](1,2);}"#,
        r#"func main(){std.string.chars[char]("x");}"#,
        r#"func main(){std.string.chars[int]("x");}"#,
        r#"func main(){std.string.indexOf[int]("x","x");}"#,
        r#"func main(){std.string.trimStart[int]("x");}"#,
    ] {
        assert!(
            yuz::compile_checked(source).is_err(),
            "accepted malformed call: {source}"
        );
    }
}

#[test]
fn extended_stdlib_available_through_imports_and_aliases() {
    parity(
        r#"
        use std.string as s;
        use std.string.chars as toChars;
        use std.math as m;
        use std.math.tan as tangent;
        use std.math.atan2 as angle;
        use std.math.log2 as binaryLog;
        func main() int {
            const text = s.trimStart(" \t猫😀　 ");
            const trimmed = s.trimEnd(text);
            assert_eq(trimmed, "猫😀");
            assert_eq(s.indexOf(trimmed, "😀"), 1);
            assert_eq(s.lastIndexOf(trimmed, "猫"), 0);

            const items = toChars(trimmed);
            assert_eq(items.len(), 2);
            assert_eq(items[0], '猫');
            assert_eq(items[1], '😀');

            assert_eq(tangent(0), 0.0);
            assert_eq(m.tan(0), 0.0);
            assert_eq(angle(0, 1), 0.0);
            assert(m.atan2(1, 0) > 1.57 && m.atan2(1, 0) < 1.58);
            assert_eq(m.trunc(-1.5), -1.0);
            assert_eq(binaryLog(8), 3.0);
            assert_eq(m.log2(8), 3.0);

            std.io.println(trimmed);
            std.io.println(items.len());
            std.io.println(binaryLog(8));
            std.io.println(tangent(0));
            return items.len();
        }
        "#,
    );
}

#[test]
fn string_chars_result_is_independent_list_on_clone_and_return() {
    let module = parity(
        r#"
        use std.string as s;
        func make(text string) List[char] {
            return s.chars(text);
        }
        func main() int {
            const first = s.chars("猫😀");
            const second = s.chars("猫😀");
            first.push('!');
            assert_eq(first.len(), 3);
            assert_eq(second.len(), 2);
            assert_eq(second[0], '猫');
            assert_eq(second[1], '😀');

            const copy = second.clone();
            copy.push('?');
            assert_eq(second.len(), 2);
            assert_eq(copy.len(), 3);
            assert_eq(copy[0], '猫');
            assert_eq(copy[2], '?');

            const returned = make("a猫");
            returned.push('!');
            assert_eq(returned.len(), 3);
            assert_eq(returned[0], 'a');
            assert_eq(returned[1], '猫');
            assert_eq(returned[2], '!');

            std.io.println(first.len());
            std.io.println(copy.len());
            return returned.len();
        }
        "#,
    );
    assert_vm_releases(&module);

    let returned = parity(
        r#"
        use std.string as s;
        func main() List[char] {
            return s.chars("a猫😀");
        }
        "#,
    );
    let stats = MemoryStats::default();
    let result = execute::execute_with_memory_stats(&returned, &Options::default(), &stats)
        .unwrap_or_else(|error| panic!("VM with stats: {error}"));
    assert!(
        stats.live_allocations() > 0,
        "returned chars list keeps a live receipt"
    );
    let alias = result.value.clone();
    drop(result);
    assert!(
        stats.live_allocations() > 0,
        "cloned result keeps the receipt alive"
    );
    drop(alias);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
