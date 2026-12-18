use yuz::ast::{BinaryOp, Diagnostic, Span};
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Options, Value},
    ir::*,
};

const MIB: usize = 1024 * 1024;
fn instruction(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::default(),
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
    }
}
fn integer(dst: Register, value: u64) -> Op {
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
fn text(dst: Register, value: String) -> Op {
    Op::Constant {
        dst,
        value: Constant::String(value),
    }
}
fn run(m: &Module, stats: &MemoryStats) -> execute::Execution {
    execute::execute_with_memory_stats(m, &Options::default(), stats).unwrap()
}

#[test]
fn freed_allocations_can_cumulatively_exceed_64_mib() {
    // Twelve iterations allocate 144 MiB total, but only a 4 MiB source and
    // 8 MiB concatenation are live together. String Copy is just one alias.
    let m = module(function(
        vec![
            ValueType::int(),
            ValueType::int(),
            ValueType::int(),
            ValueType::String,
            ValueType::String,
            ValueType::String,
            ValueType::Bool,
            ValueType::Unit,
        ],
        ValueType::Unit,
        vec![
            integer(0, 0),
            integer(1, 12),
            integer(2, 1),
            text(3, "x".repeat(4 * MIB)),
            Op::Copy { dst: 4, src: 3 },
            Op::Binary {
                dst: 5,
                op: BinaryOp::Add,
                left: 3,
                right: 4,
            },
            Op::Drop { src: 3 },
            Op::Drop { src: 4 },
            Op::Drop { src: 5 },
            Op::Binary {
                dst: 0,
                op: BinaryOp::Add,
                left: 0,
                right: 2,
            },
            Op::Binary {
                dst: 6,
                op: BinaryOp::Lt,
                left: 0,
                right: 1,
            },
            Op::Branch {
                condition: 6,
                if_true: 3,
                if_false: 12,
            },
            unit(7),
            Op::Return { src: 7 },
        ],
    ));
    let stats = MemoryStats::default();
    assert_eq!(run(&m, &stats).value, Value::Unit);
    assert!((12 * MIB..13 * MIB).contains(&stats.peak_live_bytes()));
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn aliases_array_value_copies_and_returned_values_keep_exact_owners() {
    let array = ValueType::Array {
        element: Box::new(ValueType::String),
        len: 1,
    };
    let slice = ValueType::Slice {
        element: Box::new(ValueType::String),
    };
    struct Observe(MemoryStats);
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            // String + original array + independent Array Copy. Neither Slice
            // cast adds a charge, and native scalar return adds no allocation.
            assert_eq!(self.0.live_allocations(), 3);
            Ok(Some(Value::Unit))
        }
    }
    for return_array in [false, true] {
        let mut m = module(function(
            vec![
                ValueType::String,
                array.clone(),
                array.clone(),
                slice.clone(),
                slice.clone(),
                ValueType::Unit,
            ],
            if return_array {
                array.clone()
            } else {
                slice.clone()
            },
            vec![
                text(0, "kept".into()),
                Op::Array {
                    dst: 1,
                    values: vec![0],
                },
                Op::Copy { dst: 2, src: 1 },
                Op::Cast { dst: 3, src: 1 },
                Op::Cast { dst: 4, src: 2 },
                Op::Call {
                    dst: 5,
                    function: 1,
                    args: vec![],
                },
                Op::Drop { src: 0 },
                Op::Return {
                    src: if return_array { 2 } else { 3 },
                },
            ],
        ));
        m.functions.push(function(
            vec![ValueType::Unit],
            ValueType::Unit,
            vec![unit(0), Op::Return { src: 0 }],
        ));
        let stats = MemoryStats::default();
        let mut observer = Observe(stats.clone());
        let result = execute::execute_with_native_and_memory_stats(
            &m,
            &Options::default(),
            &mut observer,
            &stats,
        )
        .unwrap();
        assert_eq!(
            stats.live_allocations(),
            2,
            "only returned backing + shared string survive"
        );
        let bytes = stats.live_bytes();
        let alias = result.value.clone();
        let inspected = alias.elements().unwrap();
        assert_eq!(inspected[0].to_string(), "kept");
        assert_eq!(
            stats.live_bytes(),
            bytes,
            "handle inspection/aliasing allocates no tracked payload"
        );
        drop(result);
        assert_eq!(
            stats.live_bytes(),
            bytes,
            "returned handles outlive Execution"
        );
        drop(alias);
        assert_eq!(
            stats.live_allocations(),
            1,
            "inspection snapshot still owns its string element"
        );
        assert!(stats.live_bytes() < bytes);
        drop(inspected);
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
}

#[test]
fn live_cap_rejects_without_charging_failure_and_releases_partial_execution() {
    let array = ValueType::Array {
        element: Box::new(ValueType::String),
        len: 8,
    };
    let slice = ValueType::Slice {
        element: Box::new(ValueType::String),
    };
    let mut m = module(function(
        vec![
            ValueType::String,
            array,
            slice.clone(),
            ValueType::int(),
            ValueType::int(),
            ValueType::int(),
            ValueType::String,
            ValueType::Bool,
            ValueType::Unit,
        ],
        ValueType::Unit,
        vec![
            text(0, String::new()),
            Op::Array {
                dst: 1,
                values: vec![0; 8],
            },
            Op::Cast { dst: 2, src: 1 },
            Op::Drop { src: 0 },
            integer(3, 0),
            integer(4, 8),
            integer(5, 1),
            text(6, "x".repeat(8 * MIB)),
            Op::StoreIndex {
                base: 1,
                index: 3,
                value: 6,
            },
            Op::Call {
                dst: 8,
                function: 1,
                args: vec![2, 3],
            },
            Op::Drop { src: 6 },
            Op::Binary {
                dst: 3,
                op: BinaryOp::Add,
                left: 3,
                right: 5,
            },
            Op::Binary {
                dst: 7,
                op: BinaryOp::Lt,
                left: 3,
                right: 4,
            },
            Op::Branch {
                condition: 7,
                if_true: 7,
                if_false: 14,
            },
            unit(8),
            Op::Return { src: 8 },
        ],
    ));
    let mut probe = function(
        vec![slice.clone(), ValueType::int(), ValueType::Unit],
        ValueType::Unit,
        vec![unit(2), Op::Return { src: 2 }],
    );
    probe.params = vec![
        Parameter {
            ty: slice,
            mutable: false,
        },
        Parameter {
            ty: ValueType::int(),
            mutable: false,
        },
    ];
    m.functions.push(probe);
    struct Observe {
        stats: MemoryStats,
        retained: Option<Value>,
        calls: usize,
        last_bytes: usize,
    }
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.calls += 1;
            self.last_bytes = self.stats.live_bytes();
            self.retained = Some(args[0].clone());
            Ok(Some(Value::Unit))
        }
    }
    let stats = MemoryStats::default();
    let mut observer = Observe {
        stats: stats.clone(),
        retained: None,
        calls: 0,
        last_bytes: 0,
    };
    let error = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut observer,
        &stats,
    )
    .unwrap_err();
    assert!(
        error
            .message
            .contains("live heap allocation exceeds 64 MiB"),
        "{error}"
    );
    assert_eq!(observer.calls, 7);
    assert_eq!(
        stats.live_bytes(),
        observer.last_bytes,
        "failed eighth charge must not remain reserved"
    );
    assert_eq!(
        stats.live_allocations(),
        9,
        "retained slice owns backing, seven large strings and empty last slot"
    );
    assert!(stats.peak_live_bytes() <= 64 * MIB);
    drop(observer);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    // The very same accounting state is reusable after the failed run.
    let result = run(
        &module(function(
            vec![ValueType::String],
            ValueType::String,
            vec![text(0, "after rollback".into()), Op::Return { src: 0 }],
        )),
        &stats,
    );
    assert_eq!(stats.live_allocations(), 1);
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
