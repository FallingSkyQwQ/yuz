use std::rc::{Rc, Weak};
use yuz::ast::{BinaryOp, Diagnostic, Span};
use yuz::vm::{
    execute::{self, HeapString, NativeDispatcher, Options, Value},
    ir::*,
};

use yuz::vm::{lifetime, verify};

fn instruction(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::new(1, 2),
    }
}
fn function(types: Vec<ValueType>, ret: ValueType, ops: Vec<Op>) -> Function {
    Function {
        name: "main".into(),
        params: vec![],
        return_type: ret,
        registers: types,
        code: ops.into_iter().map(instruction).collect(),
        preserve: vec![],
        span: Span::default(),
    }
}
fn module(f: Function) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![f],
        layouts: Vec::new(),
    }
}
fn string(dst: Register, value: &str) -> Op {
    Op::Constant {
        dst,
        value: Constant::String(value.into()),
    }
}
fn int(dst: Register, value: u64) -> Op {
    Op::Constant {
        dst,
        value: Constant::Int(value),
    }
}
fn unit(dst: Register) -> Op {
    Op::Constant {
        dst,
        value: Constant::Unit,
    }
}
fn print(dst: Register, src: Register) -> Op {
    Op::Builtin {
        dst,
        builtin: Builtin::Println,
        args: vec![src],
    }
}
fn stable(module: &mut Module) {
    let once = module.clone();
    lifetime::optimize(module).unwrap();
    assert_eq!(*module, once, "a second optimization must not add Drops");
}

#[test]
fn releases_temporaries_after_calls_and_preserves_lexical_bindings() {
    let array = ValueType::Array {
        element: Box::new(ValueType::int()),
        len: 1,
    };
    let slice = ValueType::Slice {
        element: Box::new(ValueType::int()),
    };
    let mut main = function(
        vec![
            ValueType::String,
            ValueType::String,
            ValueType::String,
            ValueType::String,
            ValueType::Unit,
            ValueType::int(),
            array,
            slice,
            ValueType::int(),
        ],
        ValueType::Unit,
        vec![
            string(0, "local"),
            string(1, "temporary"),
            string(3, "unused"),
            Op::Call {
                dst: 2,
                function: 1,
                args: vec![1],
            },
            print(4, 2),
            Op::Call {
                dst: 4,
                function: 2,
                args: vec![0],
            },
            Op::Call {
                dst: 4,
                function: 3,
                args: vec![],
            },
            int(5, 7),
            Op::Array {
                dst: 6,
                values: vec![5],
            },
            Op::Cast { dst: 7, src: 6 },
            Op::Len { dst: 8, base: 7 },
            print(4, 8),
            Op::Drop { src: 0 },
            Op::Call {
                dst: 4,
                function: 3,
                args: vec![],
            },
            Op::Return { src: 4 },
        ],
    );
    main.preserve = vec![0];
    let mut m = module(main);
    let mut identity = function(
        vec![ValueType::String],
        ValueType::String,
        vec![Op::Return { src: 0 }],
    );
    identity.params = vec![Parameter {
        ty: ValueType::String,
        mutable: false,
    }];
    identity.preserve = vec![0];
    let mut capture = function(
        vec![ValueType::String, ValueType::Unit],
        ValueType::Unit,
        vec![unit(1), Op::Return { src: 1 }],
    );
    capture.params = identity.params.clone();
    capture.preserve = vec![0];
    let probe = function(
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![unit(0), Op::Return { src: 0 }],
    );
    m.functions.extend([identity, capture, probe]);
    let baseline = execute::execute(&m).unwrap();
    lifetime::optimize(&mut m).unwrap();
    verify::verify(&m).unwrap();
    let code = &m.functions[0].code;
    for (predicate, register) in [("unused", 3), ("call", 1), ("array", 6), ("slice", 7)] {
        let index = code
            .iter()
            .position(|i| match (&i.op, predicate) {
                (
                    Op::Constant {
                        value: Constant::String(s),
                        ..
                    },
                    "unused",
                ) => s == "unused",
                (Op::Call { function: 1, .. }, "call") => true,
                (Op::Cast { dst: 7, .. }, "array") => true,
                (Op::Len { base: 7, .. }, "slice") => true,
                _ => false,
            })
            .unwrap();
        assert!(matches!(code[index + 1].op, Op::Drop { src } if src == register));
    }
    assert_eq!(
        code.iter()
            .filter(|i| matches!(i.op, Op::Drop { src: 0 }))
            .count(),
        1
    );
    struct Observe {
        temporary: Option<Weak<HeapString>>,
        local: Option<Weak<HeapString>>,
        probes: usize,
    }
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            _: &Module,
            function: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            match function {
                1 => {
                    let Value::String(s) = &args[0] else {
                        panic!("string argument")
                    };
                    self.temporary = Some(Rc::downgrade(s));
                }
                2 => {
                    let Value::String(s) = &args[0] else {
                        panic!("string argument")
                    };
                    self.local = Some(Rc::downgrade(s));
                }
                3 => {
                    assert!(
                        self.temporary.as_ref().unwrap().upgrade().is_none(),
                        "last temporary handle must release"
                    );
                    assert_eq!(
                        self.local.as_ref().unwrap().upgrade().is_some(),
                        self.probes == 0,
                        "preserved local survives last use, then lexical Drop releases it"
                    );
                    self.probes += 1;
                }
                _ => unreachable!(),
            }
            Ok(None) // exercise the unchanged ordinary call-frame path
        }
    }
    let mut observer = Observe {
        temporary: None,
        local: None,
        probes: 0,
    };
    let result = execute::execute_with_native(&m, &Options::default(), &mut observer).unwrap();
    assert_eq!(
        (result.stdout, result.value),
        (baseline.stdout, baseline.value)
    );
    assert_eq!(
        result.steps,
        baseline.steps + (m.functions[0].code.len() - 15) as u64
    );
    assert_eq!(observer.probes, 2);
    stable(&mut m);
}

#[test]
fn cfg_liveness_handles_backedges_joins_unreachable_and_retargets_branches() {
    for limit in [0, 3] {
        for choose in [false, true] {
            let mut m = module(function(
                vec![
                    ValueType::String,
                    ValueType::int(),
                    ValueType::int(),
                    ValueType::int(),
                    ValueType::Bool,
                    ValueType::Unit,
                    ValueType::String,
                    ValueType::String,
                    ValueType::int(),
                    ValueType::Bool,
                ],
                ValueType::Unit,
                vec![
                    string(0, "loop"),
                    int(1, 0),
                    int(2, limit),
                    int(3, 1),
                    Op::Constant {
                        dst: 9,
                        value: Constant::Bool(choose),
                    },
                    Op::Binary {
                        dst: 4,
                        op: BinaryOp::Lt,
                        left: 1,
                        right: 2,
                    },
                    Op::Branch {
                        condition: 4,
                        if_true: 7,
                        if_false: 11,
                    },
                    print(5, 0),
                    Op::Binary {
                        dst: 1,
                        op: BinaryOp::Add,
                        left: 1,
                        right: 3,
                    },
                    Op::Jump { target: 5 },
                    string(7, "unreachable"),
                    Op::Branch {
                        condition: 9,
                        if_true: 12,
                        if_false: 14,
                    },
                    string(6, "true"),
                    Op::Jump { target: 15 },
                    string(6, "false"),
                    print(5, 6),
                    Op::Len { dst: 8, base: 0 },
                    print(5, 8),
                    Op::Return { src: 5 },
                ],
            ));
            let baseline = execute::execute(&m).unwrap();
            lifetime::optimize(&mut m).unwrap();
            verify::verify(&m).unwrap();
            let result = execute::execute(&m).unwrap();
            assert_eq!(
                (result.stdout, result.value),
                (baseline.stdout, baseline.value)
            );
            let code = &m.functions[0].code;
            let len = code
                .iter()
                .position(|i| matches!(i.op, Op::Len { base: 0, .. }))
                .unwrap();
            assert!(matches!(code[len + 1].op, Op::Drop { src: 0 }));
            assert!(
                !code[..len]
                    .iter()
                    .any(|i| matches!(i.op, Op::Drop { src: 0 })),
                "the reference stays live across the loop backedge"
            );
            let join = code
                .iter()
                .position(|i| matches!(i.op, Op::Builtin { ref args, .. } if args == &[6]))
                .unwrap();
            assert!(matches!(code[join + 1].op, Op::Drop { src: 6 }));
            stable(&mut m);
        }
    }
}

#[test]
fn drop_kills_initialization_is_idempotent_and_metadata_is_validated() {
    let base = module(function(
        vec![ValueType::String, ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Drop { src: 0 },
            Op::Drop { src: 0 },
            string(0, "value"),
            Op::Drop { src: 0 },
            unit(1),
            Op::Return { src: 1 },
        ],
    ));
    assert_eq!(execute::execute(&base).unwrap().steps, 6);
    let mut m = base.clone();
    m.functions[0].code[4] = instruction(Op::Copy { dst: 0, src: 0 });
    assert!(
        verify::verify(&m)
            .unwrap_err()
            .message
            .contains("read before initialization")
    );
    let before = m.clone();
    assert!(lifetime::optimize(&mut m).is_err());
    assert_eq!(m, before, "invalid input must remain untouched");
    let mut m = base.clone();
    m.functions[0]
        .code
        .push(instruction(Op::Drop { src: u32::MAX }));
    assert!(
        verify::verify(&m)
            .unwrap_err()
            .message
            .contains("out of bounds"),
        "unreachable Drops must also check bounds"
    );
    for (preserve, message) in [
        (vec![99], "out of bounds"),
        (vec![0, 0], "duplicate"),
        (vec![0, 1, 0], "exceeds register count"),
    ] {
        let mut m = base.clone();
        m.functions[0].preserve = preserve;
        assert!(verify::verify(&m).unwrap_err().message.contains(message));
    }
    let joined = module(function(
        vec![ValueType::String, ValueType::Bool, ValueType::Unit],
        ValueType::String,
        vec![
            string(0, "join"),
            Op::Constant {
                dst: 1,
                value: Constant::Bool(false),
            },
            Op::Branch {
                condition: 1,
                if_true: 3,
                if_false: 5,
            },
            Op::Drop { src: 0 },
            Op::Jump { target: 6 },
            Op::Jump { target: 6 },
            Op::Return { src: 0 },
        ],
    ));
    assert!(
        verify::verify(&joined)
            .unwrap_err()
            .message
            .contains("read before initialization")
    );
    let looped = module(function(
        vec![ValueType::String, ValueType::Unit],
        ValueType::Unit,
        vec![
            string(0, "loop"),
            print(1, 0),
            Op::Drop { src: 0 },
            Op::Jump { target: 1 },
        ],
    ));
    assert!(
        verify::verify(&looped)
            .unwrap_err()
            .message
            .contains("read before initialization")
    );
    let scalar = module(function(
        vec![ValueType::int()],
        ValueType::int(),
        vec![Op::Drop { src: 0 }, int(0, 5), Op::Return { src: 0 }],
    ));
    assert_eq!(execute::execute(&scalar).unwrap().value.as_int(), Some(5));
    let mut m = base;
    lifetime::optimize(&mut m).unwrap();
    stable(&mut m);
}

#[test]
fn lexical_break_continue_and_return_release_only_exited_scopes_in_reverse_order() {
    let program = yuz::parser::parse(
        r#"
        func capture(s string) {}
        func probe(phase int) {}
        func main() string {
            const kept = "function"; capture(kept);
            var outer = 0;
            while outer < 2 {
                probe(3);
                const outer_kept = "outer"; capture(outer_kept);
                var inner = 0;
                while inner < 2 {
                    probe(2);
                    const loop_local = "inner"; capture(loop_local);
                    {
                        const a = "nested-a"; const z = "nested-z";
                        capture(a); capture(z);
                        inner += 1;
                        if inner == 1 { continue; }
                        break;
                    }
                }
                probe(0);
                outer += 1;
                if outer == 1 { continue; }
                break;
            }
            probe(1);
            { const abandon = "return-local"; capture(abandon); return kept; }
        }
    "#,
    )
    .unwrap();
    let m = yuz::vm::lower::lower(&program, "main").unwrap();
    verify::verify(&m).unwrap();
    let main = &m.functions[m.entry as usize];
    let mut release_edges = 0;
    for (pc, instruction) in main.code.iter().enumerate() {
        if !matches!(instruction.op, Op::Jump { .. } | Op::Return { .. }) {
            continue;
        }
        let drops: Vec<_> = main.code[..pc]
            .iter()
            .rev()
            .take_while(|i| matches!(i.op, Op::Drop { .. }))
            .filter_map(|i| match i.op {
                Op::Drop { src } if main.preserve.contains(&src) => Some(src),
                _ => None,
            })
            .collect();
        if drops.len() >= 2 {
            assert!(
                drops.windows(2).all(|pair| pair[0] < pair[1]),
                "backward traversal must reverse descending releases"
            );
            release_edges += 1;
        }
        if let Op::Return { src } = instruction.op {
            assert!(!drops.contains(&src));
        }
    }
    assert!(release_edges >= 3);
    struct Observe {
        strings: std::collections::BTreeMap<String, Weak<HeapString>>,
        probes: usize,
    }
    impl Observe {
        fn alive(&self, key: &str) -> bool {
            self.strings.get(key).is_some_and(|s| s.upgrade().is_some())
        }
    }
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            match module.functions[function as usize].name.as_str() {
                "capture" => {
                    let Value::String(s) = &args[0] else {
                        panic!("string")
                    };
                    self.strings.insert(s.to_string(), Rc::downgrade(s));
                }
                "probe" => {
                    assert!(
                        self.alive("function"),
                        "inner/outer control flow must preserve function local"
                    );
                    match args[0].as_int().unwrap() {
                        0 | 2 => assert!(
                            self.alive("outer"),
                            "inner continue must preserve outer loop local"
                        ),
                        1 | 3 => assert!(
                            !self.alive("outer"),
                            "outer break/continue releases outer local"
                        ),
                        _ => unreachable!(),
                    }
                    for key in ["inner", "nested-a", "nested-z"] {
                        assert!(!self.alive(key), "exited inner scope retained {key}");
                    }
                    self.probes += 1;
                }
                _ => unreachable!(),
            }
            Ok(Some(Value::Unit))
        }
    }
    let stats = execute::MemoryStats::default();
    let mut observer = Observe {
        strings: Default::default(),
        probes: 0,
    };
    let result = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut observer,
        &stats,
    )
    .unwrap();
    assert_eq!(result.value.to_string(), "function");
    assert_eq!(observer.probes, 9);
    assert!(!observer.alive("return-local"));
    assert!(
        observer.alive("function"),
        "return source survives all lexical releases"
    );
    assert_eq!(stats.live_allocations(), 1);
    drop(result);
    assert!(!observer.alive("function"));
    assert_eq!(stats.live_bytes(), 0);
}

#[test]
fn iterator_scopes_release_snapshots_on_break_zero_trip_and_early_return() {
    let mut program = yuz::parser::parse(
        r#"
        func capture(s string) {}
        func probe(phase int) {}
        func main() string {
            const kept = "kept"; capture(kept);
            for item in ["iter-first", "iter-second"] {
                capture(item);
                const body = "body"; capture(body);
                if item == "iter-first" { continue; }
                break;
            }
            probe(0);
            const empty Array[string, 0] = [];
            for unused in empty { capture(unused); }
            probe(1);
            for item in ["return-item"] {
                capture(item);
                const abandon = "abandon"; capture(abandon);
                return item;
            }
            return kept;
        }
    "#,
    )
    .unwrap();
    // The current frontend emits List/Vec literals; this lifetime test feeds the
    // lowerer's already-supported fixed-array AST, not new language syntax.
    for item in &mut program.items {
        let yuz::ast::Item::Function(f) = item else {
            continue;
        };
        if f.name != "main" {
            continue;
        }
        for stmt in &mut f.body {
            let expr = match &mut stmt.kind {
                yuz::ast::StmtKind::For { iterable, .. } => iterable,
                yuz::ast::StmtKind::Let { value, .. } => value,
                _ => continue,
            };
            if let yuz::ast::ExprKind::Vec(values) = &mut expr.kind {
                expr.kind = yuz::ast::ExprKind::Array(std::mem::take(values));
            }
        }
    }
    let m = yuz::vm::lower::lower(&program, "main").unwrap();
    struct Observe {
        stats: execute::MemoryStats,
        strings: std::collections::BTreeMap<String, Weak<HeapString>>,
        probes: usize,
    }
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            match module.functions[function as usize].name.as_str() {
                "capture" => {
                    let Value::String(s) = &args[0] else {
                        panic!("string")
                    };
                    self.strings.insert(s.to_string(), Rc::downgrade(s));
                }
                "probe" => {
                    for key in ["iter-first", "iter-second", "body"] {
                        assert!(
                            self.strings.get(key).unwrap().upgrade().is_none(),
                            "iterator scope retained {key}"
                        );
                    }
                    let expected = if args[0].as_int() == Some(0) { 1 } else { 2 };
                    assert_eq!(
                        self.stats.live_allocations(),
                        expected,
                        "only kept string and (after zero-trip) lexical empty array remain"
                    );
                    self.probes += 1;
                }
                _ => unreachable!(),
            }
            Ok(Some(Value::Unit))
        }
    }
    let stats = execute::MemoryStats::default();
    let mut observer = Observe {
        stats: stats.clone(),
        strings: Default::default(),
        probes: 0,
    };
    let result = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut observer,
        &stats,
    )
    .unwrap();
    assert_eq!(observer.probes, 2);
    assert_eq!(result.value.to_string(), "return-item");
    assert_eq!(
        stats.live_allocations(),
        1,
        "early return releases iterator snapshot, enclosing locals and empty array"
    );
    for key in ["kept", "abandon"] {
        assert!(observer.strings[key].upgrade().is_none());
    }
    assert!(observer.strings["return-item"].upgrade().is_some());
    drop(result);
    assert_eq!(stats.live_bytes(), 0);
}
