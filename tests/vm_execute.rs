use yuz::ast::{BinaryOp as B, Span, UnaryOp};
use yuz::vm::{
    execute::{self, Options, Value},
    ir::*,
    verify,
};

fn ins(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::new(1, 2),
    }
}
fn function(registers: Vec<ValueType>, return_type: ValueType, ops: Vec<Op>) -> Function {
    Function {
        name: "main".into(),
        params: vec![],
        return_type,
        registers,
        code: ops.into_iter().map(ins).collect(),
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
fn integer(bits: u8, signed: bool) -> ValueType {
    ValueType::Int { bits, signed }
}
fn ci(dst: u32, value: u64) -> Op {
    Op::Constant {
        dst,
        value: Constant::Int(value),
    }
}
fn run(m: &Module) -> execute::Execution {
    execute::execute(m).unwrap_or_else(|d| panic!("{d}"))
}
fn bad(m: &Module, needle: &str) {
    let d = verify::verify(m).unwrap_err();
    assert!(d.message.contains(needle), "wanted {needle:?}, got {d}");
    assert_eq!(
        execute::execute(m).unwrap_err(),
        d,
        "execute must verify before effects"
    );
}

#[test]
fn malformed_bytecode_checks_signatures_unreachable_code_and_bounds() {
    let base = module(function(
        vec![ValueType::int()],
        ValueType::int(),
        vec![ci(0, 42), Op::Return { src: 0 }],
    ));
    let mut m = base.clone();
    m.version += 1;
    bad(&m, "version");
    m = base.clone();
    m.entry = 10;
    bad(&m, "entry");
    m = base.clone();
    m.functions[0].registers[0] = integer(7, true);
    bad(&m, "width");
    m = base.clone();
    m.functions[0].code[0] = ins(ci(u32::MAX, 1));
    bad(&m, "register");
    m = base.clone();
    m.functions[0].code.push(ins(Op::Jump { target: u32::MAX }));
    bad(&m, "branch target");
    m = base.clone();
    m.functions[0].code.push(ins(Op::Call {
        dst: 0,
        function: u32::MAX,
        args: vec![],
    }));
    bad(&m, "function ID");
    m = base.clone();
    m.functions[0].return_type = ValueType::Bool;
    bad(&m, "type mismatch");
    m = base.clone();
    m.functions[0].params.push(Parameter {
        ty: ValueType::int(),
        mutable: true,
    });
    m.functions.push(base.functions[0].clone());
    m.entry = 1;
    bad(&m, "mutable");
    m = base.clone();
    m.functions[0].code.pop();
    bad(&m, "falls off");
    m = base.clone();
    m.functions[0].code.clear();
    bad(&m, "empty code");
    m = base.clone();
    m.functions[0].registers[0] = ValueType::Array {
        element: Box::new(ValueType::int()),
        len: usize::MAX,
    };
    bad(&m, "array length");
    let mut nested = ValueType::int();
    for _ in 0..18 {
        nested = ValueType::Slice {
            element: Box::new(nested),
        };
    }
    m = base.clone();
    m.functions[0].return_type = nested;
    bad(&m, "nesting");
    // A print at the beginning must never allow malformed unreachable code to run.
    m = module(function(
        vec![ValueType::Unit, ValueType::String],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::String("effect".into()),
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Print,
                args: vec![1],
            },
            Op::Return { src: 0 },
            Op::Branch {
                condition: 1,
                if_true: 0,
                if_false: 0,
            },
        ],
    ));
    bad(&m, "type mismatch");
}

#[test]
fn cfg_initialization_uses_intersection_and_loop_fixed_point() {
    let mut m = module(function(
        vec![ValueType::Bool, ValueType::int(), ValueType::int()],
        ValueType::int(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Bool(true),
            },
            Op::Branch {
                condition: 0,
                if_true: 2,
                if_false: 4,
            },
            ci(1, 7),
            Op::Jump { target: 5 },
            Op::Jump { target: 5 },
            Op::Copy { dst: 2, src: 1 },
            Op::Return { src: 2 },
        ],
    ));
    bad(&m, "before initialization");
    m.functions[0].code[4] = ins(ci(1, 8));
    assert_eq!(run(&m).value.as_int(), Some(7));
    m = module(function(
        vec![
            ValueType::int(),
            ValueType::int(),
            ValueType::Bool,
            ValueType::int(),
        ],
        ValueType::int(),
        vec![
            ci(0, 0),
            ci(1, 2),
            Op::Binary {
                dst: 2,
                op: B::Lt,
                left: 0,
                right: 1,
            },
            Op::Branch {
                condition: 2,
                if_true: 4,
                if_false: 7,
            },
            ci(3, 1),
            Op::Binary {
                dst: 0,
                op: B::Add,
                left: 0,
                right: 3,
            },
            Op::Jump { target: 2 },
            Op::Return { src: 3 },
        ],
    ));
    bad(&m, "before initialization"); // zero iterations cannot initialize register 3
    m.functions[0].code[7] = ins(Op::Return { src: 0 });
    assert_eq!(run(&m).value.as_int(), Some(2));
    m = module(function(
        vec![ValueType::int()],
        ValueType::int(),
        vec![Op::Copy { dst: 0, src: 0 }, Op::Return { src: 0 }],
    ));
    bad(&m, "before initialization"); // a destination does not initialize its own input
}

#[test]
fn integer_width_signedness_and_casts_match_reference_runtime() {
    let types = vec![
        integer(8, true),
        integer(8, true),
        integer(8, true),
        integer(8, false),
        integer(8, false),
        integer(8, false),
        integer(64, false),
        integer(64, false),
        integer(64, false),
        ValueType::Unit,
    ];
    let m = module(function(
        types,
        ValueType::Unit,
        vec![
            ci(0, 127),
            ci(1, 1),
            Op::Binary {
                dst: 2,
                op: B::Add,
                left: 0,
                right: 1,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![2],
            },
            ci(0, 128),
            ci(1, u64::MAX),
            Op::Binary {
                dst: 2,
                op: B::Div,
                left: 0,
                right: 1,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![2],
            },
            Op::Binary {
                dst: 2,
                op: B::Rem,
                left: 0,
                right: 1,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![2],
            },
            ci(3, 255),
            ci(4, 1),
            Op::Binary {
                dst: 5,
                op: B::Shr,
                left: 3,
                right: 4,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![5],
            },
            ci(0, 1),
            ci(1, 8),
            Op::Binary {
                dst: 2,
                op: B::Shl,
                left: 0,
                right: 1,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![2],
            },
            ci(6, u64::MAX),
            ci(7, 2),
            Op::Binary {
                dst: 8,
                op: B::Div,
                left: 6,
                right: 7,
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![8],
            },
            Op::Cast { dst: 8, src: 1 },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::Println,
                args: vec![8],
            },
            Op::Return { src: 9 },
        ],
    ));
    let source = "use std.io;func main(){io.println(int8(127)+int8(1));io.println(int8(-128)/int8(-1));io.println(int8(-128)%int8(-1));io.println(uint8(255)>>uint8(1));io.println(int8(1)<<int8(8));io.println(uint64(-1)/uint64(2));io.println(uint64(int8(8)));}";
    let program = yuz::compile(source).unwrap();
    let reference = yuz::runtime::execute(&program).unwrap();
    let lowered = yuz::vm::lower::lower(&program, "main").unwrap();
    assert_eq!(run(&lowered).stdout, reference.stdout);
    assert_eq!(run(&m).stdout, reference.stdout);
    assert_eq!(
        run(&m).stdout,
        "-128\n-128\n0\n127\n1\n9223372036854775807\n8\n"
    );
    // Sign extension on widening and truncation of float-to-int at target width.
    let m = module(function(
        vec![
            integer(8, true),
            integer(64, false),
            ValueType::float(),
            integer(8, true),
        ],
        integer(8, true),
        vec![
            ci(0, 255),
            Op::Cast { dst: 1, src: 0 },
            Op::Constant {
                dst: 2,
                value: Constant::Float(257.9),
            },
            Op::Cast { dst: 3, src: 2 },
            Op::Return { src: 3 },
        ],
    ));
    assert_eq!(run(&m).value.as_int(), Some(1));
}

#[test]
fn f32_is_a_real_numeric_width_and_sqrt_returns_f64() {
    let f32ty = ValueType::Float { bits: 32 };
    let m = module(function(
        vec![
            f32ty.clone(),
            f32ty.clone(),
            f32ty.clone(),
            ValueType::float(),
        ],
        f32ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Float(16_777_216.0),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Float(1.0),
            },
            Op::Binary {
                dst: 2,
                op: B::Add,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 2,
                op: B::Sub,
                left: 2,
                right: 0,
            },
            Op::Builtin {
                dst: 3,
                builtin: Builtin::Sqrt,
                args: vec![2],
            },
            Op::Return { src: 2 },
        ],
    ));
    assert_eq!(run(&m).value, Value::Float32(0.0));
    // This value is just above an f32 midpoint, but f64 conversion loses +1.
    // u64 -> f64 -> f32 would incorrectly round down; direct u64 -> f32 rounds up.
    let raw = (1u64 << 63) + (1u64 << 39) + 1;
    assert_ne!((raw as f32).to_bits(), ((raw as f64) as f32).to_bits());
    let m = module(function(
        vec![integer(64, false), f32ty],
        ValueType::Float { bits: 32 },
        vec![
            ci(0, raw),
            Op::Cast { dst: 1, src: 0 },
            Op::Return { src: 1 },
        ],
    ));
    assert_eq!(run(&m).value, Value::Float32(raw as f32));
}

#[test]
fn arrays_copy_slices_alias_and_replacement_keeps_old_backing() {
    let int = ValueType::int();
    let array = ValueType::Array {
        element: Box::new(int.clone()),
        len: 2,
    };
    let slice = ValueType::Slice {
        element: Box::new(int.clone()),
    };
    let m = module(function(
        vec![
            int.clone(),
            int.clone(),
            int.clone(),
            int.clone(),
            int.clone(),
            array.clone(),
            array,
            slice.clone(),
            slice,
            int,
            ValueType::Unit,
        ],
        ValueType::Unit,
        vec![
            ci(0, 1),
            ci(1, 2),
            ci(2, 0),
            ci(3, 1),
            ci(4, 9),
            Op::Array {
                dst: 5,
                values: vec![0, 1],
            },
            Op::Copy { dst: 6, src: 5 },
            Op::Cast { dst: 7, src: 5 },
            Op::Slice {
                dst: 8,
                base: 7,
                start: Some(3),
                end: Some(3),
                inclusive: true,
            },
            Op::StoreIndex {
                base: 6,
                index: 2,
                value: 4,
            },
            Op::StoreIndex {
                base: 8,
                index: 2,
                value: 4,
            },
            Op::Index {
                dst: 9,
                base: 5,
                index: 2,
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::AssertEq,
                args: vec![9, 0],
            },
            Op::Index {
                dst: 9,
                base: 5,
                index: 3,
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::AssertEq,
                args: vec![9, 4],
            },
            Op::Array {
                dst: 5,
                values: vec![0, 1],
            },
            Op::Index {
                dst: 9,
                base: 7,
                index: 3,
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::AssertEq,
                args: vec![9, 4],
            },
            Op::Len { dst: 9, base: 8 },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::AssertEq,
                args: vec![9, 0],
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::Println,
                args: vec![5],
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::Println,
                args: vec![6],
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::Println,
                args: vec![7],
            },
            Op::Return { src: 10 },
        ],
    ));
    assert_eq!(run(&m).stdout, "[1, 2]\n[9, 2]\n[1, 9]\n");
}

#[test]
fn calls_use_explicit_frames_and_honor_call_depth_limits() {
    let mut m = module(function(
        vec![ValueType::int(), ValueType::int()],
        ValueType::int(),
        vec![
            ci(0, 2048),
            Op::Call {
                dst: 1,
                function: 1,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    let mut recurse = function(
        vec![
            ValueType::int(),
            ValueType::int(),
            ValueType::Bool,
            ValueType::int(),
            ValueType::int(),
            ValueType::int(),
        ],
        ValueType::int(),
        vec![
            ci(1, 0),
            Op::Binary {
                dst: 2,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Branch {
                condition: 2,
                if_true: 3,
                if_false: 4,
            },
            Op::Return { src: 0 },
            ci(3, 1),
            Op::Binary {
                dst: 4,
                op: B::Sub,
                left: 0,
                right: 3,
            },
            Op::Call {
                dst: 5,
                function: 1,
                args: vec![4],
            },
            Op::Return { src: 5 },
        ],
    );
    recurse.name = "recurse".into();
    recurse.params.push(Parameter {
        ty: ValueType::int(),
        mutable: false,
    });
    m.functions.push(recurse);
    assert_eq!(run(&m).value.as_int(), Some(0));
    let d = execute::execute_with_options(
        &m,
        &Options {
            call_depth_limit: Some(16),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(d.message.contains("call depth"));
    assert!(
        execute::execute_with_options(
            &m,
            &Options {
                call_depth_limit: Some(0),
                ..Default::default()
            }
        )
        .unwrap_err()
        .message
        .contains("call depth")
    );
}

#[test]
fn builtin_types_strings_bool_branches_and_runtime_errors() {
    let mut m = module(function(
        vec![
            ValueType::Bool,
            ValueType::Bool,
            ValueType::String,
            ValueType::String,
            ValueType::int(),
            ValueType::Unit,
        ],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Bool(false),
            },
            Op::Unary {
                dst: 1,
                op: UnaryOp::Not,
                src: 0,
            },
            Op::Branch {
                condition: 1,
                if_true: 4,
                if_false: 3,
            },
            Op::Builtin {
                dst: 5,
                builtin: Builtin::Assert,
                args: vec![0],
            },
            Op::Constant {
                dst: 2,
                value: Constant::String("猫".into()),
            },
            Op::Constant {
                dst: 3,
                value: Constant::String("!".into()),
            },
            Op::Binary {
                dst: 2,
                op: B::Add,
                left: 2,
                right: 3,
            },
            Op::Builtin {
                dst: 5,
                builtin: Builtin::Println,
                args: vec![2],
            },
            Op::Len { dst: 4, base: 2 },
            Op::Unary {
                dst: 4,
                op: UnaryOp::Neg,
                src: 4,
            },
            Op::Builtin {
                dst: 4,
                builtin: Builtin::Abs,
                args: vec![4],
            },
            Op::Builtin {
                dst: 5,
                builtin: Builtin::Println,
                args: vec![4],
            },
            Op::Return { src: 5 },
        ],
    ));
    assert_eq!(run(&m).stdout, "猫!\n2\n");
    m.functions[0].code[7] = ins(Op::Builtin {
        dst: 5,
        builtin: Builtin::Println,
        args: vec![2, 3],
    });
    bad(&m, "exactly one");
    m.functions[0].code[7] = ins(Op::Builtin {
        dst: 5,
        builtin: Builtin::AssertEq,
        args: vec![0, 2],
    });
    bad(&m, "type mismatch");
    let int = ValueType::int();
    let a = ValueType::Array {
        element: Box::new(int.clone()),
        len: 1,
    };
    m = module(function(
        vec![int.clone(), int.clone(), a, int],
        ValueType::int(),
        vec![
            ci(0, 1),
            ci(1, u64::MAX),
            Op::Array {
                dst: 2,
                values: vec![0],
            },
            Op::Index {
                dst: 3,
                base: 2,
                index: 1,
            },
            Op::Return { src: 3 },
        ],
    ));
    assert!(
        execute::execute(&m)
            .unwrap_err()
            .message
            .contains("negative index")
    );
    m.functions[0].code[1] = ins(ci(1, 1));
    assert!(
        execute::execute(&m)
            .unwrap_err()
            .message
            .contains("out of bounds")
    );
    m = module(function(
        vec![ValueType::int(), ValueType::int()],
        ValueType::int(),
        vec![
            ci(0, 1),
            ci(1, 0),
            Op::Binary {
                dst: 0,
                op: B::Div,
                left: 0,
                right: 1,
            },
            Op::Return { src: 0 },
        ],
    ));
    assert!(
        execute::execute(&m)
            .unwrap_err()
            .message
            .contains("division by zero")
    );
}

#[test]
fn native_call_hook_counts_steps_saturatingly_validates_results_and_never_replays_errors() {
    use yuz::vm::execute::NativeDispatcher;
    struct Native {
        mode: u8,
        calls: usize,
        seen_executed_steps: u64,
        vm_entries: usize,
    }
    impl NativeDispatcher for Native {
        fn call(
            &mut self,
            module: &Module,
            function: FunctionId,
            args: &[Value],
            executed_steps: &mut u64,
        ) -> Result<Option<Value>, yuz::ast::Diagnostic> {
            self.calls += 1;
            self.seen_executed_steps = *executed_steps;
            assert_eq!(*executed_steps, 0, "each callee starts a fresh observation");
            assert_eq!(function, 1); // entry itself is never offered
            assert_eq!(module.functions[function as usize].params.len(), 1);
            assert_eq!(args[0].as_int(), Some(41));
            match self.mode {
                1 => return Ok(None),
                3 => {
                    *executed_steps = 1;
                    return Ok(None);
                }
                4 => {
                    *executed_steps = 2;
                    return Err(yuz::ast::Diagnostic::new("native failed", Span::new(8, 9)));
                }
                5 => *executed_steps = u64::MAX,
                6 => *executed_steps = u64::MAX - 1,
                7 => *executed_steps = 0,
                _ => *executed_steps = 3,
            }
            Ok(Some(if self.mode == 2 {
                Value::Bool(true)
            } else {
                Value::Int {
                    value: 42,
                    bits: 64,
                    signed: true,
                }
            }))
        }
        fn on_vm_entry(&mut self, _: &Module, _: FunctionId) {
            self.vm_entries += 1;
        }
    }
    let mut m = module(function(
        vec![ValueType::int(), ValueType::int(), ValueType::Unit],
        ValueType::int(),
        vec![
            ci(0, 41),
            Op::Call {
                dst: 1,
                function: 1,
                args: vec![0],
            },
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Println,
                args: vec![1],
            },
            Op::Return { src: 1 },
        ],
    ));
    let mut leaf = function(
        vec![ValueType::int(), ValueType::int(), ValueType::int()],
        ValueType::int(),
        vec![
            ci(1, 1),
            Op::Binary {
                dst: 2,
                op: B::Add,
                left: 0,
                right: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    leaf.params.push(Parameter {
        ty: ValueType::int(),
        mutable: false,
    });
    m.functions.push(leaf);
    let baseline = run(&m);
    assert_eq!(baseline.steps, 7);
    let options = Options {
        call_depth_limit: Some(1),
        ..Default::default()
    };
    let mut native = Native {
        mode: 0,
        calls: 0,
        seen_executed_steps: 0,
        vm_entries: 0,
    };
    assert_eq!(
        execute::execute_with_native(&m, &options, &mut native).unwrap(),
        baseline
    );
    assert_eq!(
        (native.calls, native.seen_executed_steps, native.vm_entries),
        (1, 0, 0)
    );
    assert!(
        execute::execute_with_options(&m, &options)
            .unwrap_err()
            .message
            .contains("call depth")
    );
    let options = Options {
        call_depth_limit: Some(4),
        ..Default::default()
    };
    native.mode = 1;
    assert_eq!(
        execute::execute_with_native(&m, &options, &mut native).unwrap(),
        baseline
    );
    assert_eq!(native.vm_entries, 1);
    native.mode = 3;
    assert_eq!(
        execute::execute_with_native(&m, &options, &mut native)
            .unwrap()
            .steps,
        baseline.steps + 1
    );
    assert_eq!(native.vm_entries, 2);
    native.mode = 7;
    assert_eq!(
        execute::execute_with_native(&m, &options, &mut native)
            .unwrap()
            .steps,
        baseline.steps - 3
    );
    for mode in [5, 6] {
        native.mode = mode;
        let result = execute::execute_with_native(&m, &options, &mut native).unwrap();
        assert_eq!(result.steps, u64::MAX);
        assert_eq!(result.value, baseline.value);
        assert_eq!(
            result.stdout, baseline.stdout,
            "VM continues after saturation"
        );
    }
    let mut two_calls = m.clone();
    two_calls.functions[0].code.insert(
        2,
        ins(Op::Call {
            dst: 1,
            function: 1,
            args: vec![0],
        }),
    );
    native.mode = 5;
    native.calls = 0;
    let result = execute::execute_with_native(&two_calls, &options, &mut native).unwrap();
    assert_eq!(result.steps, u64::MAX);
    assert_eq!(result.stdout, baseline.stdout);
    assert_eq!(native.calls, 2);
    native.mode = 2;
    native.calls = 0;
    native.vm_entries = 0;
    assert!(
        execute::execute_with_native(&m, &options, &mut native)
            .unwrap_err()
            .message
            .contains("return type")
    );
    assert_eq!((native.calls, native.vm_entries), (1, 0));
    native.mode = 4;
    native.calls = 0;
    assert_eq!(
        execute::execute_with_native(&m, &options, &mut native).unwrap_err(),
        yuz::ast::Diagnostic::new("native failed", Span::new(8, 9))
    );
    assert_eq!((native.calls, native.vm_entries), (1, 0));
}

#[test]
fn complete_vm_program_returns_after_more_than_ten_million_steps() {
    // Compile and lower a full finite program, then run only the real VM.
    // No native mock or reference-runtime instruction counter is involved.
    let program = yuz::compile(
        "func main() int{var total=0;for var i=0;i<1500000;i+=1{total+=1;}return total;}",
    )
    .unwrap();
    let module = yuz::vm::lower::lower(&program, "main").unwrap();
    let result = execute::execute(&module).unwrap();
    assert_eq!(result.value.as_int(), Some(1_500_000));
    assert!(
        result.steps > 10_000_000,
        "actual VM steps: {}",
        result.steps
    );
}
