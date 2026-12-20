//! Differential structured task tests for the reference evaluator and the
//! verified bytecode VM. The current schedule is deterministic/eager: every
//! spawn runs its child to completion before the parent resumes.

use yuz::{
    ast::Diagnostic,
    vm::{
        self,
        execute::{self, MemoryStats, NativeDispatcher, Options, Value},
        ir::{FORMAT_VERSION, FunctionId, Module},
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

fn parity_memory(source: &str) -> Module {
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
fn spawn_wait_multiple_tasks_and_repeated_wait_parity() {
    let module = parity_expected(
        r#"
        func main() {
            const first = spawn { return 6 * 7; };
            const second = spawn { return 9 * 9; };
            std.io.println(first.wait());
            std.io.println(second.wait());
            assert_eq(first.wait(), 42);
            assert_eq(second.wait(), 81);
        }
        "#,
        "42\n81\n",
    );
    assert!(module.functions.iter().any(|f| {
        f.code
            .iter()
            .any(|i| matches!(i.op, vm::ir::Op::TaskSpawn { .. }))
    }));
    assert!(module.functions.iter().any(|f| {
        f.code
            .iter()
            .any(|i| matches!(i.op, vm::ir::Op::TaskWait { .. }))
    }));
}

#[test]
fn task_captures_share_mutable_var_cells() {
    parity_memory(
        r#"
        func main() {
            var value = 0;
            const task = spawn {
                value += 5;
                value *= 2;
                return value;
            };
            assert_eq(task.wait(), 10);
            assert_eq(value, 10);
            const copied = 3;
            const isolated = spawn {
                return copied + 1;
            };
            assert_eq(isolated.wait(), 4);
            assert_eq(copied, 3);
        }
        "#,
    );
}

#[test]
fn nested_spawns_and_parallel_groups_finish_in_order() {
    parity_expected(
        r#"
        func compute(n int) int throws {
            if n == 0 {
                throw Error("zero");
            }
            const inner = spawn { return n * 2; };
            return inner.wait();
        }
        func main() throws {
            const outer = spawn {
                const a = spawn { return 3; };
                const b = spawn { return 4; };
                return a.wait() + b.wait();
            };
            std.io.println(outer.wait());
            var total = 0;
            parallel {
                const left = spawn { return 5; };
                const right = spawn { return 6; };
                total = left.wait() + right.wait();
            }
            assert_eq(total, 11);
            var caught = "";
            try {
                parallel {
                    const failed = spawn { return try compute(0); };
                }
            } catch e {
                caught = e.message();
            }
            assert_eq(caught, "zero");
            std.io.println(try compute(4));
        }
        "#,
        "7\n8\n",
    );
}

#[test]
fn parallel_unobserved_failure_propagates_and_wait_observes_errors() {
    parity_memory(
        r#"
        func fail() int throws { throw Error("bad"); }
        func main() {
            var caught = "";
            try {
                parallel {
                    const failing = spawn { return try fail(); };
                }
            } catch e {
                caught = e.message();
            }
            assert_eq(caught, "bad");

            var first = "";
            var second = "";
            var group_caught = "";
            try {
                parallel {
                    const failing = spawn { return try fail(); };
                    try { failing.wait(); } catch e { first = e.message(); }
                    try { failing.wait(); } catch e { second = e.message(); }
                }
            } catch e {
                group_caught = e.message();
            }
            assert_eq(first, "bad");
            assert_eq(second, "bad");
            assert_eq(group_caught, "");

            var caught_in_function = "";
            try {
                propagate();
            } catch e {
                caught_in_function = e.message();
            }
            assert_eq(caught_in_function, "boom");
        }
        func propagate() int throws {
            const task = spawn { return try failWith("boom"); };
            return try task.wait();
        }
        func failWith(message string) int throws {
            throw Error(message);
        }
        "#,
    );
}

#[test]
fn wait_can_catch_task_failure_inside_a_fallible_function() {
    parity_expected(
        r#"
        func fail() int throws { throw Error("boom"); }
        func work() int throws {
            const task = spawn { return try fail(); };
            try {
                return task.wait();
            } catch e {
                if e.message() == "boom" {
                    return 7;
                }
            }
            return 0;
        }
        func main() throws {
            std.io.println(try work());
            assert_eq(try work(), 7);
        }
        "#,
        "7\n",
    );
}

#[test]
fn parent_failure_cancels_group_before_deferred_cleanup() {
    parity_expected(
        r#"
        func main() {
            var log List[string] = [];
            try {
                parallel {
                    defer { log.push("cleanup"); }
                    const task = spawn { throw Error("child"); };
                    log.push("body");
                    throw Error("parent");
                }
            } catch e {
                log.push(e.message());
            }
            assert_eq(log, ["body", "cleanup", "parent"]);
        }
        "#,
        "",
    );
}

#[test]
fn break_and_return_through_parallel_finalize_groups() {
    parity(
        r#"
        func early() int {
            parallel {
                const task = spawn { return 9; };
                if task.wait() == 9 {
                    return 9;
                }
            }
            return 0;
        }
        func main() {
            assert_eq(early(), 9);
            var total = 0;
            var i = 0;
            loop {
                parallel {
                    const task = spawn { return 2; };
                    total += task.wait();
                    if i == 2 {
                        break;
                    }
                    i += 1;
                }
            }
            assert_eq(total, 6);
            assert_eq(i, 2);
        }
        "#,
    );
}

#[test]
fn task_handles_expire_when_owner_or_group_exits() {
    let source = r#"
        func main() {
            var escaped = func() int { return 0; };
            parallel {
                const task = spawn { return 5; };
                escaped = func() int { return task.wait(); };
            }
            escaped();
        }
    "#;
    let (checked, module) = compiled(source);
    let error = execute::execute(&module).unwrap_err();
    let reference = yuz::runtime::execute(checked.program()).unwrap_err();
    assert!(error.message.contains("task handle has expired"), "{error}");
    assert!(
        reference.message.contains("task handle has expired"),
        "{reference}"
    );
}

fn rejected_task_escape(source: &str) {
    let error = yuz::compile_checked(source).unwrap_err();
    assert!(
        error
            .message
            .contains("task handles cannot escape their owner"),
        "expected task escape error, got {error}\n{source}"
    );
}

#[test]
fn task_handles_cannot_cross_static_owner_boundaries() {
    for source in [
        "func escaped() Task[int] { const task = spawn { return 5; }; return task.wait(); }",
        "func take(task Task[int]) {}",
        "struct Holder { task Task[int]; }",
        "func main() { const f = func() Task[int] { const task = spawn { return 1; }; return task; }; }",
        "func main() { const f = func(task Task[int]) int { return 0; }; }",
        "func main() { const task = spawn { return 1; }; const f = func() { return task; }; }",
        "func main() { const outer = spawn { return spawn { return 1; }; }; }",
        "func main() { const tasks List[Task[int]] = []; }",
        "func main() { const xs = Array[Task[int], 1]([]); }",
        "enum Holder { task(Task[int]); }",
        "interface Holder { func task() Task[int]; }",
        "func id[T](x T) T { return x; } func main() { const task = spawn { return 1; }; const held = id[Task[int]](task); }",
    ] {
        rejected_task_escape(source);
    }
}

#[test]
fn local_inferred_tasks_and_wait_results_remain_allowed() {
    yuz::compile_checked(
        r#"
        func fail() int throws { throw Error("boom"); }
        func work() int throws {
            const task = spawn { return try fail(); };
            return try task.wait();
        }
        func main() {
            const task = spawn { return 5; };
            assert_eq(task.wait(), 5);
            const grouped = spawn { return 7; };
            parallel {
                const nested = spawn { return 8; };
                assert_eq(grouped.wait() + nested.wait(), 15);
            }
        }
        "#,
    )
    .unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn task_ir_serializes_roundtrip_and_verifies() {
    let source = r#"
        func main() {
            const task = spawn { return 1 + 2; };
            assert_eq(task.wait(), 3);
            parallel {
                const other = spawn { return 4; };
                assert_eq(other.wait(), 4);
            }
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
    let mut old = decoded;
    old.version = FORMAT_VERSION - 1;
    assert!(
        vm::verify::verify(&old)
            .unwrap_err()
            .message
            .contains("version")
    );
}

struct NoNativeDispatch;
impl NativeDispatcher for NoNativeDispatch {
    fn call(
        &mut self,
        _: &Module,
        function: FunctionId,
        _: &[Value],
        _: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        Err(Diagnostic::new(
            format!("unexpected native/AST fallback for task function {function}"),
            Default::default(),
        ))
    }
}

#[test]
fn tasks_execute_in_verified_vm_without_native_or_ast_fallback() {
    let source = r#"
        func main() {
            const task = spawn { return 1 + 2; };
            assert_eq(task.wait(), 3);
            parallel {
                const other = spawn { return 4; };
                assert_eq(other.wait(), 4);
            }
        }
    "#;
    let (_, module) = compiled(source);
    let mut native = NoNativeDispatch;
    execute::execute_with_native(&module, &Options::default(), &mut native).unwrap();
}
