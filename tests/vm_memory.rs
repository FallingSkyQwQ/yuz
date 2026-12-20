mod support;
use yuz::ast::{BinaryOp, Diagnostic, Span};
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Value},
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
        layouts: Vec::new(),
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
    execute::execute_with_memory_stats(m, &support::bounded_options(), stats).unwrap()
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
            &support::bounded_options(),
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
        &support::bounded_options(),
        &mut observer,
        &stats,
    )
    .unwrap_err();
    assert!(
        error
            .message
            .contains("live heap allocation exceeds configured limit 67108864"),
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

fn nullable_module(source: &str) -> Module {
    let program = yuz::compile(source).unwrap();
    let module = yuz::vm::lower::lower(&program, "main").unwrap();
    yuz::vm::verify::verify(&module).unwrap();
    module
}
#[test]
fn nullable_returns_keep_receipts_until_the_last_external_holder() {
    for (source, allocations) in [
        ("func main() string?{return null;}", 0),
        ("func main() int?{return 7;}", 0),
        ("func main() string?{return \"owned\";}", 1),
        ("func main() List[string]?{return [\"a\",\"b\"];}", 4),
        (
            "func main() Array[string,1]?{return Array[string,1]([\"a\"]);}",
            2,
        ),
        (
            "func main() View[string]?{const values=[\"a\"];return values[:];}",
            2,
        ),
        (
            "func main() Array[string?,2]?{return Array[string?,2]([null,\"b\"]);}",
            2,
        ),
    ] {
        let module = nullable_module(source);
        let stats = MemoryStats::default();
        let result = run(&module, &stats);
        let alias = result.value.clone();
        assert_eq!(stats.live_allocations(), allocations, "{source}");
        drop(result);
        assert_eq!(stats.live_allocations(), allocations, "{source}");
        drop(alias);
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "{source}"
        );
    }
}
#[test]
fn nullable_reference_temporaries_and_lexical_bindings_release_before_next_call() {
    struct Observe(MemoryStats);
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            assert_eq!((self.0.live_bytes(), self.0.live_allocations()), (0, 0));
            Ok(Some(Value::Unit))
        }
    }
    let module = nullable_module(
        r#"func observe(){}func main(){
        {const text string?="released";assert(text!=null);const selected=text??"fallback";assert_eq(selected,"released");}
        {const values List[string?]?=["a",null];const empty string?=null;assert(empty==null);}
        {const array Array[string,1]?=Array[string,1](["b"]);const copy=array??Array[string,1](["c"]);}
        observe();
    }"#,
    );
    let stats = MemoryStats::default();
    let mut hook = Observe(stats.clone());
    yuz::vm::execute::execute_with_native_and_memory_stats(
        &module,
        &support::bounded_options(),
        &mut hook,
        &stats,
    )
    .unwrap();
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    assert!(stats.peak_live_bytes() > 0);
}
#[test]
fn nullable_pop_get_old_backing_and_array_copies_release_on_every_diagnostic_stage() {
    let module = nullable_module(
        r#"func checkpoint(stage int){}func main(){
        checkpoint(0);
        const values List[Array[string?,2]?]=[Array[string?,2]([null,"payload"])];checkpoint(1);
        const old=values[:];checkpoint(2);const copied=values.clone();checkpoint(3);
        const read=values.get(0)??null;checkpoint(4);
        const popped=values.pop()??null;checkpoint(5);assert(values.get(0)==null);
        const array=popped??Array[string?,2]([null,null]);array[1]="changed";checkpoint(6);
        values.push(Array[string?,2](["new",null]));checkpoint(7);
        const retained=old.get(0)??null;const snapshot=read??Array[string?,2]([null,null]);checkpoint(8);
        const maybe Array[string?,2]?=Array[string?,2]([null,"borrowed"]);
        if maybe!=null{const borrowed View[string?]=maybe;borrowed[1]="alias";assert_eq(maybe[1]??"","alias");checkpoint(9);}
        checkpoint(10);
        assert_eq(snapshot[1]??"","payload");std.io.println(copied);checkpoint(11);
    }"#,
    );
    let stats = MemoryStats::default();
    let result = run(&module, &stats);
    assert!(result.steps > 0);
    drop(result);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    struct FailAt {
        stage: i64,
        calls: Vec<i64>,
        vm_entries: usize,
    }
    impl NativeDispatcher for FailAt {
        fn call(
            &mut self,
            m: &Module,
            f: FunctionId,
            args: &[Value],
            steps: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            assert_eq!(m.functions[f as usize].name, "checkpoint");
            assert_eq!(*steps, 0);
            *steps = 1;
            let stage = args[0].as_int().unwrap();
            self.calls.push(stage);
            if stage == self.stage {
                Err(Diagnostic::new(
                    "nullable checkpoint failure",
                    m.functions[f as usize].span,
                ))
            } else {
                Ok(Some(Value::Unit))
            }
        }
        fn on_vm_entry(&mut self, _: &Module, _: FunctionId) {
            self.vm_entries += 1;
        }
    }
    for stage in 0..12 {
        let stats = MemoryStats::default();
        let mut native = FailAt {
            stage,
            calls: vec![],
            vm_entries: 0,
        };
        let error = execute::execute_with_native_and_memory_stats(
            &module,
            &support::bounded_options(),
            &mut native,
            &stats,
        )
        .unwrap_err();
        assert_eq!(
            error.message, "nullable checkpoint failure",
            "stage={stage}"
        );
        assert_eq!(native.calls, (0..=stage).collect::<Vec<_>>());
        assert_eq!(native.vm_entries, 0, "native errors must not replay");
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "stage={stage}"
        );
        if stage > 0 {
            assert!(stats.peak_live_bytes() > 0);
        }
    }
}
#[test]
fn nullable_live_heap_failure_and_checked_unwrap_refund_all_receipts() {
    let source = format!(
        "func main(){{const payload string?=\"{}\";const values List[string?]=[];for i in 0..20{{values.push((payload??\"\")+(payload??\"\"));}}}}",
        "x".repeat(4 * MIB)
    );
    let bytecode = nullable_module(&source);
    let stats = MemoryStats::default();
    let error = execute::execute_with_memory_stats(&bytecode, &support::bounded_options(), &stats)
        .unwrap_err();
    assert!(
        error.message.contains("configured limit 67108864"),
        "{error}"
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    let m = module(function(
        vec![
            ValueType::String,
            ValueType::Nullable(Box::new(ValueType::String)),
        ],
        ValueType::String,
        vec![
            text(0, "held".into()),
            Op::Constant {
                dst: 1,
                value: Constant::Null,
            },
            Op::Unwrap { dst: 0, src: 1 },
            Op::Return { src: 0 },
        ],
    ));
    let stats = MemoryStats::default();
    assert!(
        execute::execute_with_memory_stats(&m, &support::bounded_options(), &stats)
            .unwrap_err()
            .message
            .contains("checked unwrap")
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
