use ast::{BinaryOp as B, Span, UnaryOp};
use vm::ir::*;
use yuz::{ast, vm};

use yuz::jit::emit as emitter;

fn function(
    params: Vec<ValueType>,
    registers: Vec<ValueType>,
    ret: ValueType,
    ops: Vec<Op>,
) -> Function {
    let preserve = (0..params.len() as Register).collect();
    Function {
        name: "untrusted.name\n@not_a_symbol".into(),
        params: params
            .into_iter()
            .map(|ty| Parameter { ty, mutable: false })
            .collect(),
        registers,
        return_type: ret,
        preserve,
        span: Span::default(),
        code: ops
            .into_iter()
            .map(|op| Instruction {
                op,
                span: Span::new(1, 2),
            })
            .collect(),
    }
}
fn unit_function() -> Function {
    function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Return { src: 0 },
        ],
    )
}
fn module(functions: Vec<Function>) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions,
        layouts: Vec::new(),
    }
}
fn int(bits: u8, signed: bool) -> ValueType {
    ValueType::Int { bits, signed }
}
fn kernel(ir: &str, id: usize) -> &str {
    ir.split(&format!("define i32 @yuz_kernel_{id}("))
        .nth(1)
        .unwrap()
        .split("}\n")
        .next()
        .unwrap()
}
fn conversion(source: ValueType, target: ValueType) -> Function {
    function(
        vec![source.clone()],
        vec![source, target.clone()],
        target,
        vec![Op::Cast { dst: 1, src: 0 }, Op::Return { src: 1 }],
    )
}

#[test]
fn scalar_abi_counts_every_pc_saturatingly_and_guards_wrapping_division_and_loops() {
    let mut functions = vec![unit_function()];
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            let t = int(bits, signed);
            functions.push(function(
                vec![t.clone(), t.clone()],
                vec![
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    t.clone(),
                    ValueType::Bool,
                    ValueType::Unit,
                    t.clone(),
                    t.clone(),
                ],
                t,
                vec![
                    Op::Binary {
                        dst: 2,
                        op: B::Div,
                        left: 0,
                        right: 1,
                    },
                    Op::Binary {
                        dst: 3,
                        op: B::Rem,
                        left: 0,
                        right: 1,
                    },
                    Op::Binary {
                        dst: 4,
                        op: B::Shr,
                        left: 0,
                        right: 1,
                    },
                    Op::Constant {
                        dst: 7,
                        value: Constant::Int(0),
                    },
                    Op::Constant {
                        dst: 8,
                        value: Constant::Int(1),
                    },
                    Op::Binary {
                        dst: 5,
                        op: B::Lt,
                        left: 7,
                        right: 1,
                    },
                    Op::Branch {
                        condition: 5,
                        if_true: 7,
                        if_false: 11,
                    },
                    Op::Binary {
                        dst: 7,
                        op: B::Add,
                        left: 7,
                        right: 8,
                    },
                    Op::Drop { src: 6 },
                    Op::Jump { target: 5 },
                    Op::Constant {
                        dst: 6,
                        value: Constant::Unit,
                    },
                    Op::Builtin {
                        dst: 2,
                        builtin: Builtin::Abs,
                        args: vec![2],
                    },
                    Op::Return { src: 2 },
                ],
            ));
        }
    }
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, (0..9).collect::<Vec<_>>());
    assert!(!emission.ir.contains("untrusted") && !emission.ir.contains("not_a_symbol"));
    assert!(
        emission
            .ir
            .contains("ptr noalias readonly %args, ptr noalias %out, ptr noalias %steps")
    );
    for (id, f) in m.functions.iter().enumerate() {
        let body = kernel(&emission.ir, id);
        assert_eq!(
            body.matches("load i64, ptr %steps, align 8").count(),
            f.code.len()
        );
        assert_eq!(body.matches(" = add i64 %steps_").count(), f.code.len());
        assert_eq!(body.matches(" = select i1 %full_").count(), f.code.len());
        assert!(!body.contains("ret i32 1"));
        for forbidden in [
            "%budget",
            "%empty_",
            "%remaining_",
            "limit",
            "sub i64 %steps_",
        ] {
            assert!(!body.contains(forbidden), "unexpected {forbidden}");
        }
        for pc in 0..f.code.len() {
            assert!(body.contains(&format!(
                "bb{pc}:
  %steps_{pc} = load i64, ptr %steps, align 8
  %full_{pc} = icmp eq i64 %steps_{pc}, -1
  %incremented_{pc} = add i64 %steps_{pc}, 1
  %counted_{pc} = select i1 %full_{pc}, i64 -1, i64 %incremented_{pc}
  store i64 %counted_{pc}, ptr %steps, align 8"
            )));
            assert!(
                !body.contains(&format!("op{pc}:")),
                "counting does not gate PC execution"
            );
        }
        assert!(body.contains("ret i32 0"));
        if id == 0 {
            continue;
        }
        let ValueType::Int { bits, signed } = f.params[0].ty else {
            panic!()
        };
        assert!(body.contains("error0:\n  store i64 0, ptr %out, align 8\n  ret i32 2"));
        assert!(body.contains("error1:\n  store i64 1, ptr %out, align 8\n  ret i32 2"));
        assert!(body.contains("store i8 0, ptr %r6"));
        assert!(body.contains("br label %bb5") && body.contains("label %bb7, label %bb11"));
        assert!(body.contains(&format!(", {}", bits - 1)));
        if signed {
            let divisor = body.find("select i1").unwrap();
            let division = body.find(&format!("sdiv i{bits}")).unwrap();
            assert!(
                divisor < division,
                "safe divisor substitution precedes division"
            );
            assert!(body.contains(&format!(", i{bits} 1, i{bits} %v")));
            assert!(body.contains(&format!(", {}", 1u64 << (bits - 1))));
            assert!(
                body.contains(&format!("srem i{bits}")) && body.contains(&format!("ashr i{bits}"))
            );
        } else {
            assert!(
                body.contains(&format!("udiv i{bits}")) && body.contains(&format!("urem i{bits}"))
            );
            assert!(body.contains(&format!("lshr i{bits}")));
        }
    }
    for forbidden in [
        " nsw ",
        " nuw ",
        " fast ",
        " exact ",
        "@untrusted",
        "@yuz_kernel_9",
    ] {
        assert!(!emission.ir.contains(forbidden), "unexpected {forbidden}");
    }
}

#[test]
fn float_widths_bit_abi_casts_and_intrinsics_preserve_numeric_contracts() {
    let f32ty = ValueType::Float { bits: 32 };
    let f64ty = ValueType::float();
    let mut functions = vec![
        unit_function(),
        conversion(int(64, false), f32ty.clone()),
        conversion(f64ty.clone(), int(8, true)),
        conversion(f32ty.clone(), int(64, false)),
        conversion(int(8, true), f64ty.clone()),
        conversion(int(8, false), int(64, false)),
        conversion(int(8, true), int(64, true)),
        conversion(int(64, false), int(8, false)),
        conversion(f64ty.clone(), f32ty.clone()),
        conversion(f32ty.clone(), f64ty.clone()),
    ];
    functions.push(function(
        vec![f32ty.clone(), f32ty.clone()],
        vec![
            f32ty.clone(),
            f32ty.clone(),
            f32ty,
            ValueType::Bool,
            ValueType::Bool,
            f64ty,
        ],
        ValueType::float(),
        vec![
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
                right: 1,
            },
            Op::Binary {
                dst: 2,
                op: B::Mul,
                left: 2,
                right: 1,
            },
            Op::Binary {
                dst: 2,
                op: B::Div,
                left: 2,
                right: 1,
            },
            Op::Binary {
                dst: 3,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 4,
                op: B::Ne,
                left: 0,
                right: 1,
            },
            Op::Unary {
                dst: 2,
                op: UnaryOp::Neg,
                src: 2,
            },
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Abs,
                args: vec![2],
            },
            Op::Builtin {
                dst: 5,
                builtin: Builtin::Sqrt,
                args: vec![2],
            },
            Op::Drop { src: 2 },
            Op::Return { src: 5 },
        ],
    ));
    functions.push(function(
        vec![ValueType::Bool, ValueType::Unit],
        vec![ValueType::Bool, ValueType::Unit, ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Unary {
                dst: 2,
                op: UnaryOp::Not,
                src: 0,
            },
            Op::Return { src: 2 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![ValueType::float(), ValueType::Float { bits: 32 }],
        ValueType::float(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Float(f64::from_bits(0x7ff8_0000_0000_1234)),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Float(f64::INFINITY),
            },
            Op::Return { src: 0 },
        ],
    ));
    // Check both widths and both nonzero/zero numerators with +/-zero divisors.
    // Native execution is parent-owned; the public emitter must guard both
    // signs of zero, report the failing PC, and emit nonzero fdiv without fast math.
    let first_zero_div = functions.len();
    for bits in [32, 64] {
        for (numerator, denominator) in [(1.0, 0.0), (0.0, -0.0)] {
            let t = ValueType::Float { bits };
            functions.push(function(
                vec![],
                vec![t.clone(), t.clone(), t.clone()],
                t,
                vec![
                    Op::Constant {
                        dst: 0,
                        value: Constant::Float(numerator),
                    },
                    Op::Constant {
                        dst: 1,
                        value: Constant::Float(denominator),
                    },
                    Op::Binary {
                        dst: 2,
                        op: B::Div,
                        left: 0,
                        right: 1,
                    },
                    Op::Return { src: 2 },
                ],
            ));
        }
    }
    let emission = emitter::emit(&module(functions)).unwrap();
    for id in first_zero_div..first_zero_div + 4 {
        assert!(emission.functions.contains(&(id as FunctionId)));
        let body = kernel(&emission.ir, id);
        assert!(body.contains("fdiv "));
        let t = if id < first_zero_div + 2 {
            "float"
        } else {
            "double"
        };
        assert!(body.contains(&format!("fcmp oeq {t}")) && body.contains(", 0.000000e+00"));
        assert!(body.contains("error2:\n  store i64 2, ptr %out, align 8\n  ret i32 2"));
        assert!(
            body.find("math2:").unwrap() < body.find("fdiv ").unwrap(),
            "normal floating division follows the guarded error branch"
        );
        assert!(!body.contains(" fast "));
    }
    let direct = kernel(&emission.ir, 1);
    assert!(direct.contains("uitofp i64") && direct.contains(" to float"));
    assert!(
        !direct.contains("double"),
        "u64 -> f32 must not double-round through f64"
    );
    assert!(
        direct.contains("bitcast float")
            && direct.contains(" to i32")
            && direct.contains("zext i32")
    );
    let narrow = kernel(&emission.ir, 2);
    assert!(
        narrow.contains("@llvm.fptosi.sat.i64.f64")
            && narrow.contains("trunc i64")
            && narrow.contains(" to i8")
    );
    assert!(kernel(&emission.ir, 3).contains("@llvm.fptoui.sat.i64.f32"));
    assert!(kernel(&emission.ir, 4).contains("sitofp i8"));
    assert!(kernel(&emission.ir, 5).contains("zext i8"));
    assert!(kernel(&emission.ir, 6).contains("sext i8"));
    assert!(kernel(&emission.ir, 7).contains("trunc i64"));
    assert!(kernel(&emission.ir, 8).contains("fptrunc double"));
    assert!(kernel(&emission.ir, 9).contains("fpext float"));
    let math = kernel(&emission.ir, 10);
    for operation in [
        "fadd float",
        "fsub float",
        "fmul float",
        "fdiv float",
        "fcmp oeq float",
        "fcmp une float",
        "fneg float",
        "@llvm.fabs.f32",
        "@llvm.sqrt.f64",
        "fpext float",
    ] {
        assert!(math.contains(operation), "missing {operation}");
    }
    assert!(math.contains("error3:\n  store i64 3, ptr %out, align 8\n  ret i32 2"));
    assert!(math.contains("fcmp oeq float") && math.contains(", 0.000000e+00"));
    assert!(!math.contains("frem ") && !math.contains(" fast "));
    assert!(math.contains("store float 0.000000e+00, ptr %r2"));
    let boolean = kernel(&emission.ir, 11);
    assert!(boolean.contains("trunc i64") && boolean.contains(" to i1"));
    assert!(boolean.contains("%r1 = alloca i8") && boolean.contains("store i8 0, ptr %r1"));
    assert!(boolean.contains("xor i1") && boolean.contains("zext i1"));
    let constants = kernel(&emission.ir, 12);
    assert!(constants.contains(&format!(
        "bitcast i64 {} to double",
        0x7ff8_0000_0000_1234u64
    )));
    assert!(constants.contains(&format!("bitcast i32 {} to float", f32::INFINITY.to_bits())));
    for declaration in [
        "declare i64 @llvm.fptosi.sat.i64.f64(double)",
        "declare i64 @llvm.fptoui.sat.i64.f32(float)",
        "declare float @llvm.fabs.f32(float)",
        "declare double @llvm.sqrt.f64(double)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1);
    }
}

#[test]
fn eligibility_never_emits_heap_calls_or_effects_and_limits_text_after_verifying() {
    let mut functions = vec![unit_function()];
    functions.push(function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Call {
                dst: 0,
                function: 0,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![ValueType::String],
        ValueType::String,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::String("heap".into()),
            },
            Op::Return { src: 0 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Println,
                args: vec![0],
            },
            Op::Return { src: 0 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![ValueType::Bool, ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Bool(true),
            },
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Assert,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![
            ValueType::int(),
            ValueType::Array {
                element: Box::new(ValueType::int()),
                len: 1,
            },
            ValueType::int(),
        ],
        ValueType::int(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(0),
            },
            Op::Array {
                dst: 1,
                values: vec![0],
            },
            Op::Index {
                dst: 2,
                base: 1,
                index: 0,
            },
            Op::Return { src: 2 },
        ],
    ));
    let mut unreachable_call = unit_function();
    unreachable_call.code.push(Instruction {
        op: Op::Call {
            dst: 0,
            function: 0,
            args: vec![],
        },
        span: Span::default(),
    });
    functions.push(unreachable_call);
    for bits in [32, 64] {
        for unreachable in [false, true] {
            let t = ValueType::Float { bits };
            let rem = Op::Binary {
                dst: 2,
                op: B::Rem,
                left: 0,
                right: 1,
            };
            let ops = if unreachable {
                vec![Op::Return { src: 0 }, rem]
            } else {
                vec![rem, Op::Return { src: 2 }]
            };
            functions.push(function(
                vec![t.clone(), t.clone()],
                vec![t.clone(), t.clone(), t.clone()],
                t,
                ops,
            ));
        }
    }
    let mut m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    // String constants and native Array helpers are eligible, while the print
    // function stays VM-side; functions 1, 2 and 6 call only eligible helpers,
    // function 4 is a scalar assert, function 5 builds/indexes a native Array,
    // and the float remainder functions lower through host runtime wrappers.
    assert_eq!(emission.functions, vec![0, 1, 2, 4, 5, 6, 7, 8, 9, 10]);
    assert_eq!(emission.ir.matches("define i32").count(), 10);
    assert!(!emission.ir.contains("untrusted"));
    assert!(emission.ir.contains("private unnamed_addr constant"));
    assert!(
        !emission.ir.contains("@yuz_kernel_3("),
        "print functions must stay VM-side"
    );
    assert_eq!(emission.ir.matches("call i32 @yuz_kernel_0(").count(), 2);
    assert!(
        !emission.ir.contains("frem "),
        "float remainder must call host runtime wrappers instead of LLVM frem"
    );
    assert_eq!(
        emission
            .ir
            .matches("call float @yuz_rt_fmod_f32(float ")
            .count(),
        2
    );
    assert_eq!(
        emission
            .ir
            .matches("call double @yuz_rt_fmod_f64(double ")
            .count(),
        2
    );
    for declaration in [
        "declare float @yuz_rt_fmod_f32(float, float)",
        "declare double @yuz_rt_fmod_f64(double, double)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1, "{declaration}");
    }
    m.functions[2].code[0].op = Op::Drop { src: u32::MAX };
    let diagnostic = emitter::emit(&m).unwrap_err();
    assert!(
        diagnostic.message.contains("verification"),
        "invalid ineligible code must still reject"
    );
    let mut invalid = module(vec![unit_function()]);
    invalid.version += 1;
    assert!(
        emitter::emit(&invalid)
            .unwrap_err()
            .message
            .contains("version")
    );
    let only_effects = module(vec![m.functions[3].clone()]);
    assert_eq!(
        emitter::emit(&only_effects).unwrap(),
        emitter::Emission {
            ir: String::new(),
            functions: vec![],
            osr: vec![]
        }
    );
    let mut huge = unit_function();
    huge.code = vec![
        Instruction {
            op: Op::Constant {
                dst: 0,
                value: Constant::Unit
            },
            span: Span::default()
        };
        150_000
    ];
    huge.code.push(Instruction {
        op: Op::Return { src: 0 },
        span: Span::default(),
    });
    // Counting has fewer blocks than the old kernel, but IR remains size-bounded.
    let diagnostic = match emitter::emit(&module(vec![huge])) {
        Err(diagnostic) => diagnostic,
        Ok(emission) => panic!(
            "expected IR size rejection, emitted {} bytes",
            emission.ir.len()
        ),
    };
    assert!(diagnostic.message.contains("32 MiB"));
}

#[test]
fn nonrecursive_scalar_call_chains_are_eligible_and_emit_direct_kernel_calls() {
    let i64ty = int(64, true);
    let entry = unit_function();
    let leaf = function(
        vec![i64ty.clone(), i64ty.clone()],
        vec![i64ty.clone(), i64ty.clone(), i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Binary {
                dst: 2,
                op: B::Add,
                left: 0,
                right: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let middle = function(
        vec![i64ty.clone()],
        vec![i64ty.clone(), i64ty.clone(), i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::Int(1),
            },
            Op::Call {
                dst: 2,
                function: 1,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let top = function(
        vec![i64ty.clone()],
        vec![i64ty.clone(), i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 1,
                function: 2,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let emission = emitter::emit(&module(vec![entry, leaf, middle, top])).unwrap();
    assert_eq!(emission.functions, vec![0, 1, 2, 3]);
    let leaf_body = kernel(&emission.ir, 1);
    assert!(!leaf_body.contains("call i32 @yuz_kernel_"));
    let middle_body = kernel(&emission.ir, 2);
    assert!(middle_body.contains("%scratch = alloca i64, i64 3, align 8"));
    assert!(middle_body.contains("%call_args_1 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(middle_body.contains("%call_out_1 = getelementptr i64, ptr %scratch, i64 2"));
    assert!(
        middle_body.find("%call_out_1 = getelementptr").unwrap()
            < middle_body.find("br label %bb0").unwrap(),
        "shared scratch slot aliases are defined in the entry prologue"
    );
    assert!(
        middle_body
            .contains("call i32 @yuz_kernel_1(ptr %call_args_1, ptr %call_out_1, ptr %steps)")
    );
    assert!(middle_body.contains("call_failed1:\n  store i64 1, ptr %out, align 8\n  ret i32 %v"));
    assert!(!middle_body.contains("call_invalid1:") && !middle_body.contains("call_error1:"));
    assert!(middle_body.contains("call_ok1:"));
    let top_body = kernel(&emission.ir, 3);
    assert!(top_body.contains("%scratch = alloca i64, i64 2, align 8"));
    assert!(top_body.contains("%call_args_0 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(
        top_body.contains("call i32 @yuz_kernel_2(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
}

#[test]
fn scalar_call_abi_preserves_narrow_int_bool_float_and_unit_bits() {
    let bool_ty = ValueType::Bool;
    let i8ty = int(8, true);
    let i16ty = int(16, false);
    let i32ty = int(32, true);
    let i64ty = int(64, true);
    let f32ty = ValueType::Float { bits: 32 };
    let f64ty = ValueType::float();
    let unit = ValueType::Unit;
    let params = vec![
        bool_ty,
        i8ty,
        i16ty,
        i32ty,
        i64ty.clone(),
        f32ty,
        f64ty.clone(),
        unit,
    ];
    let entry = unit_function();
    let mut callee_regs = params.clone();
    callee_regs.push(f64ty.clone());
    let callee = function(
        params.clone(),
        callee_regs.clone(),
        f64ty.clone(),
        vec![Op::Copy { dst: 8, src: 6 }, Op::Return { src: 8 }],
    );
    let caller = function(
        params.clone(),
        callee_regs,
        f64ty.clone(),
        vec![
            Op::Call {
                dst: 8,
                function: 1,
                args: vec![0, 1, 2, 3, 4, 5, 6, 7],
            },
            Op::Return { src: 8 },
        ],
    );
    let unit_callee = function(
        vec![i64ty.clone()],
        vec![i64ty.clone(), ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::Unit,
            },
            Op::Return { src: 1 },
        ],
    );
    let unit_caller = function(
        vec![i64ty],
        vec![int(64, true), ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Call {
                dst: 1,
                function: 3,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let emission = emitter::emit(&module(vec![
        entry,
        callee,
        caller,
        unit_callee,
        unit_caller,
    ]))
    .unwrap();
    assert_eq!(emission.functions, vec![0, 1, 2, 3, 4]);
    let body = kernel(&emission.ir, 2);
    assert!(body.contains("call i32 @yuz_kernel_1(ptr %call_args_0, ptr %call_out_0, ptr %steps)"));
    let call_site = body
        .split("bb0:")
        .nth(1)
        .unwrap()
        .split("call_failed0:")
        .next()
        .unwrap();
    for encoded in [
        "zext i1 ",
        "zext i8 ",
        "zext i16 ",
        "zext i32 ",
        "bitcast float",
        "bitcast double",
        "load i64, ptr %r4",
        "to i64",
        "store i64 0, ptr",
    ] {
        assert!(call_site.contains(encoded), "missing {encoded}");
    }
    assert!(
        call_site.matches("store i64").count() >= 8,
        "all eight arguments use the u64 slot ABI"
    );
    let result = body
        .split("call_ok0:")
        .nth(1)
        .unwrap()
        .split("bb1:")
        .next()
        .unwrap();
    assert!(result.contains("load i64, ptr %call_out_0, align 8"));
    assert!(result.contains("bitcast i64") && result.contains(" to double"));
    assert!(result.contains("store double ") && result.contains("ptr %r8"));
    let unit_caller_body = kernel(&emission.ir, 4);
    assert!(
        unit_caller_body
            .contains("call i32 @yuz_kernel_3(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    let unit_result = unit_caller_body
        .split("call_ok0:")
        .nth(1)
        .unwrap()
        .split("bb1:")
        .next()
        .unwrap();
    assert!(unit_result.contains("store i8 0, ptr %r1"));
    assert!(!unit_result.contains("bitcast") && !unit_result.contains("trunc"));
}

#[test]
fn recursive_and_mutual_scalar_call_graphs_emit_depth_checked_direct_calls() {
    let i64ty = int(64, true);
    let recursive = |callee: FunctionId| {
        function(
            vec![i64ty.clone()],
            vec![i64ty.clone(), i64ty.clone()],
            i64ty.clone(),
            vec![
                Op::Call {
                    dst: 1,
                    function: callee,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        )
    };
    let leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(1),
            },
            Op::Return { src: 0 },
        ],
    );
    let calls_leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 7,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let m = module(vec![
        unit_function(),
        recursive(1), // direct recursion
        recursive(3), // mutual recursion with function 3
        recursive(2),
        recursive(1), // calls direct recursion
        recursive(2), // calls mutual recursion
        recursive(4), // transitive caller of recursion
        leaf,
        calls_leaf,
    ]);
    assert_eq!(
        emitter::eligible_functions(&m).unwrap(),
        (0..9).collect::<Vec<_>>()
    );
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, (0..9).collect::<Vec<_>>());
    assert_eq!(emission.ir.matches("define i32").count(), 9);
    let recursive_body = kernel(&emission.ir, 1);
    assert!(recursive_body.contains("%depth_base_ptr = getelementptr i64, ptr %steps, i64 1"));
    assert!(recursive_body.contains("%depth_limit_ptr = getelementptr i64, ptr %steps, i64 2"));
    assert!(recursive_body.contains("%depth_native_ptr = getelementptr i64, ptr %steps, i64 3"));
    assert!(recursive_body.contains("call_depth_limit0:"));
    assert!(recursive_body.contains("call_depth_native0:"));
    assert!(recursive_body.contains("store i64 0, ptr %out, align 8\n  ret i32 10"));
    assert!(recursive_body.contains("store i64 0, ptr %out, align 8\n  ret i32 11"));
    assert!(
        recursive_body
            .contains("call i32 @yuz_kernel_1(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    let mutual_body = kernel(&emission.ir, 2);
    assert!(
        mutual_body
            .contains("call i32 @yuz_kernel_3(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    let transitive_body = kernel(&emission.ir, 6);
    assert!(
        transitive_body
            .contains("call i32 @yuz_kernel_4(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    let leaf_body = kernel(&emission.ir, 7);
    assert!(
        !leaf_body.contains("%depth_base_ptr")
            && !leaf_body.contains("call_depth_limit")
            && !leaf_body.contains("call_depth_native"),
        "functions without calls need no call-depth state"
    );
    let caller_body = kernel(&emission.ir, 8);
    assert!(
        caller_body
            .contains("call i32 @yuz_kernel_7(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
}

#[test]
fn emit_functions_includes_transitive_callees_without_duplicates_or_unselected_kernels() {
    let i64ty = int(64, true);
    let leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(1),
            },
            Op::Return { src: 0 },
        ],
    );
    let middle = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 0,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let top = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 1,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let unrelated = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(3),
            },
            Op::Return { src: 0 },
        ],
    );
    let heap = function(
        vec![],
        vec![ValueType::String],
        ValueType::String,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::String("heap".into()),
            },
            Op::Return { src: 0 },
        ],
    );
    let print = function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Println,
                args: vec![0],
            },
            Op::Return { src: 0 },
        ],
    );
    let m = module(vec![leaf, middle, top, unrelated, heap, print]);
    let all = emitter::emit_functions(&m, &[2]).unwrap();
    assert_eq!(all.functions, vec![0, 1, 2]);
    assert_eq!(all.ir.matches("define i32").count(), 3);
    for id in 0..3 {
        assert_eq!(
            all.ir
                .matches(&format!("define i32 @yuz_kernel_{id}("))
                .count(),
            1
        );
    }
    assert!(
        !all.ir.contains("@yuz_kernel_3(")
            && !all.ir.contains("@yuz_kernel_4(")
            && !all.ir.contains("@yuz_kernel_5(")
    );
    assert!(
        all.ir
            .contains("call i32 @yuz_kernel_1(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    assert!(
        all.ir
            .contains("call i32 @yuz_kernel_0(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    let selected_only = emitter::emit_functions(&m, &[3]).unwrap();
    assert_eq!(selected_only.functions, vec![3]);
    assert_eq!(selected_only.ir.matches("define i32").count(), 1);
    assert!(
        !selected_only.ir.contains("@yuz_kernel_0(")
            && !selected_only.ir.contains("@yuz_kernel_1(")
            && !selected_only.ir.contains("@yuz_kernel_2(")
    );
    let string_selected = emitter::emit_functions(&m, &[4]).unwrap();
    assert_eq!(string_selected.functions, vec![4]);
    assert_eq!(string_selected.ir.matches("define i32").count(), 1);
    assert!(!string_selected.ir.contains("@yuz_kernel_0("));
    let duplicates = emitter::emit_functions(&m, &[1, 0, 1]).unwrap();
    assert_eq!(duplicates.functions, vec![0, 1]);
    assert_eq!(duplicates.ir.matches("define i32").count(), 2);
    assert_eq!(duplicates.ir.matches("call i32 @yuz_kernel_0(").count(), 1);
    let declined = emitter::emit_functions(&m, &[5]).unwrap();
    assert_eq!(declined.functions, Vec::<FunctionId>::new());
    assert!(declined.ir.is_empty());
    let out_of_bounds = emitter::emit_functions(&m, &[99]).unwrap_err();
    assert!(out_of_bounds.message.contains("out of bounds"));
}

#[test]
fn osr_emission_targets_only_static_backward_jump_and_branch_edges() {
    let i64ty = int(64, true);
    let loop_ops = |branch_backward: bool| {
        let mut ops = vec![
            Op::Constant {
                dst: 1,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 2,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(1),
            },
            Op::Binary {
                dst: 4,
                op: B::Lt,
                left: 2,
                right: 0,
            },
        ];
        if branch_backward {
            ops.extend([
                Op::Binary {
                    dst: 1,
                    op: B::Add,
                    left: 1,
                    right: 2,
                },
                Op::Binary {
                    dst: 2,
                    op: B::Add,
                    left: 2,
                    right: 3,
                },
                Op::Branch {
                    condition: 4,
                    if_true: 3,
                    if_false: 7,
                },
                Op::Return { src: 1 },
            ]);
        } else {
            ops.extend([
                Op::Branch {
                    condition: 4,
                    if_true: 5,
                    if_false: 8,
                },
                Op::Binary {
                    dst: 1,
                    op: B::Add,
                    left: 1,
                    right: 2,
                },
                Op::Binary {
                    dst: 2,
                    op: B::Add,
                    left: 2,
                    right: 3,
                },
                Op::Jump { target: 3 },
                Op::Return { src: 1 },
            ]);
        }
        ops
    };
    let registers = vec![
        i64ty.clone(),
        i64ty.clone(),
        i64ty.clone(),
        i64ty.clone(),
        ValueType::Bool,
    ];
    let jump_loop = function(
        vec![i64ty.clone()],
        registers.clone(),
        i64ty.clone(),
        loop_ops(false),
    );
    let branch_loop = function(
        vec![i64ty.clone()],
        registers,
        i64ty.clone(),
        loop_ops(true),
    );
    let forward_only = function(
        vec![],
        vec![i64ty.clone(), ValueType::Bool],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(7),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Bool(true),
            },
            Op::Branch {
                condition: 1,
                if_true: 3,
                if_false: 3,
            },
            Op::Return { src: 0 },
        ],
    );
    let m = module(vec![unit_function(), jump_loop, branch_loop, forward_only]);
    let jump = emitter::emit_function_with_osr(&m, 1).unwrap();
    assert_eq!(jump.functions, vec![1]);
    assert_eq!(jump.osr, vec![(1, 3)]);
    assert!(jump.ir.contains("define i32 @yuz_kernel_1("));
    assert!(jump.ir.contains(
        "define i32 @yuz_osr_1_3(ptr noalias readonly %args, ptr noalias %out, ptr noalias %steps) {"
    ));
    assert_eq!(jump.ir.matches("define i32 @yuz_osr_").count(), 1);
    let osr_body = jump
        .ir
        .split("define i32 @yuz_osr_1_3(")
        .nth(1)
        .unwrap()
        .split("}\n")
        .next()
        .unwrap();
    assert_eq!(
        osr_body
            .matches("getelementptr i64, ptr %args, i64 ")
            .count(),
        5,
        "every scalar register slot is decoded at OSR entry"
    );
    assert!(osr_body.contains("%r0 = alloca i64"));
    assert!(osr_body.contains("%r4 = alloca i1"));
    assert!(osr_body.contains("  br label %bb3\n"));
    let branch = emitter::emit_function_with_osr(&m, 2).unwrap();
    assert_eq!(branch.functions, vec![2]);
    assert_eq!(branch.osr, vec![(2, 3)]);
    assert!(branch.ir.contains("define i32 @yuz_osr_2_3("));
    assert_eq!(branch.ir.matches("define i32 @yuz_osr_").count(), 1);
    let forward = emitter::emit_function_with_osr(&m, 3).unwrap();
    assert_eq!(forward.functions, vec![3]);
    assert!(forward.osr.is_empty());
    assert!(forward.ir.contains("define i32 @yuz_kernel_3("));
    assert!(!forward.ir.contains("@yuz_osr_"));
    let straight = emitter::emit_function_with_osr(&m, 0).unwrap();
    assert_eq!(straight.functions, vec![0]);
    assert!(straight.osr.is_empty());
    assert!(!straight.ir.contains("@yuz_osr_"));
    let ordinary = emitter::emit_functions(&m, &[1, 2]).unwrap();
    assert!(ordinary.osr.is_empty());
    assert!(!ordinary.ir.contains("@yuz_osr_"));
    let all = emitter::emit(&m).unwrap();
    assert!(all.osr.is_empty());
    assert!(!all.ir.contains("@yuz_osr_"));
}

#[test]
fn osr_emission_keeps_callees_unique_and_emits_recursive_self_calls() {
    let i64ty = int(64, true);
    let leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(5),
            },
            Op::Return { src: 0 },
        ],
    );
    let top = function(
        vec![],
        vec![
            i64ty.clone(),
            i64ty.clone(),
            i64ty.clone(),
            i64ty.clone(),
            ValueType::Bool,
        ],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 2,
                value: Constant::Int(1),
            },
            Op::Call {
                dst: 3,
                function: 1,
                args: vec![],
            },
            Op::Binary {
                dst: 4,
                op: B::Lt,
                left: 1,
                right: 2,
            },
            Op::Branch {
                condition: 4,
                if_true: 6,
                if_false: 9,
            },
            Op::Binary {
                dst: 0,
                op: B::Add,
                left: 0,
                right: 3,
            },
            Op::Binary {
                dst: 1,
                op: B::Add,
                left: 1,
                right: 2,
            },
            Op::Jump { target: 4 },
            Op::Return { src: 0 },
        ],
    );
    let recursive = function(
        vec![i64ty.clone()],
        vec![i64ty.clone(), i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 1,
                function: 3,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let m = module(vec![unit_function(), leaf, top, recursive]);
    assert_eq!(
        emitter::eligible_functions(&m).unwrap(),
        vec![0, 1, 2, 3],
        "recursive self-calls stay eligible alongside acyclic helpers"
    );
    let emission = emitter::emit_function_with_osr(&m, 2).unwrap();
    assert_eq!(emission.functions, vec![1, 2]);
    assert_eq!(emission.osr, vec![(2, 4)]);
    assert_eq!(emission.ir.matches("define i32 @yuz_kernel_1(").count(), 1);
    assert_eq!(emission.ir.matches("define i32 @yuz_kernel_2(").count(), 1);
    assert_eq!(emission.ir.matches("define i32 @yuz_osr_").count(), 1);
    assert!(emission.ir.contains("define i32 @yuz_osr_2_4("));
    assert!(!emission.ir.contains("@yuz_osr_1_"));
    assert!(
        emission
            .ir
            .contains("call i32 @yuz_kernel_1(ptr %call_args_3, ptr %call_out_3, ptr %steps)")
    );
    let recursive = emitter::emit_function_with_osr(&m, 3).unwrap();
    assert_eq!(recursive.functions, vec![3]);
    assert!(recursive.osr.is_empty());
    assert_eq!(recursive.ir.matches("define i32 @yuz_kernel_3(").count(), 1);
    assert_eq!(
        recursive
            .ir
            .matches("call i32 @yuz_kernel_3(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
            .count(),
        1,
        "recursive selection emits one kernel with one direct self-call"
    );
}

#[test]
fn char_scalar_abi_constants_comparisons_and_direct_calls_emit_expected_ir() {
    let char_ty = ValueType::Char;
    let identity = function(
        vec![char_ty.clone()],
        vec![char_ty.clone(), char_ty.clone()],
        char_ty.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let constant = function(
        vec![],
        vec![char_ty.clone()],
        char_ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Char('猫'),
            },
            Op::Return { src: 0 },
        ],
    );
    let comparisons = function(
        vec![char_ty.clone(), char_ty.clone()],
        vec![
            char_ty.clone(),
            char_ty.clone(),
            ValueType::Bool,
            ValueType::Bool,
            ValueType::Bool,
            ValueType::Bool,
            ValueType::Bool,
            ValueType::Bool,
        ],
        ValueType::Bool,
        vec![
            Op::Binary {
                dst: 2,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 3,
                op: B::Ne,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 4,
                op: B::Lt,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 5,
                op: B::Le,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 6,
                op: B::Gt,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 7,
                op: B::Ge,
                left: 0,
                right: 1,
            },
            Op::Return { src: 7 },
        ],
    );
    let char_callee = function(
        vec![char_ty.clone()],
        vec![char_ty.clone(), char_ty.clone()],
        char_ty.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let char_caller = function(
        vec![char_ty.clone()],
        vec![char_ty.clone(), char_ty.clone()],
        char_ty.clone(),
        vec![
            Op::Call {
                dst: 1,
                function: 4,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let m = module(vec![
        unit_function(),
        identity,
        constant,
        comparisons,
        char_callee,
        char_caller,
    ]);
    let eligible = emitter::eligible_functions(&m).unwrap();
    assert_eq!(eligible, vec![0, 1, 2, 3, 4, 5]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, eligible);

    let identity_body = kernel(&emission.ir, 1);
    assert!(identity_body.contains("%r0 = alloca i32"));
    assert!(identity_body.contains("%r1 = alloca i32"));
    assert!(identity_body.contains("trunc i64 %v1 to i32"));
    assert!(identity_body.contains("store i32 %v2, ptr %r0"));
    assert!(identity_body.contains("zext i32 "));
    assert!(identity_body.contains(" to i64"));
    assert!(identity_body.contains("store i64 "));
    assert!(identity_body.contains("ptr %out, align 8"));

    let constant_body = kernel(&emission.ir, 2);
    assert!(constant_body.contains("store i32 29483, ptr %r0"));
    assert!(constant_body.contains("zext i32 "));

    let comparisons_body = kernel(&emission.ir, 3);
    for predicate in [
        "icmp eq i32",
        "icmp ne i32",
        "icmp ult i32",
        "icmp ule i32",
        "icmp ugt i32",
        "icmp uge i32",
    ] {
        assert!(comparisons_body.contains(predicate), "missing {predicate}");
    }
    for forbidden in [
        "icmp slt i32",
        "icmp sle i32",
        "icmp sgt i32",
        "icmp sge i32",
    ] {
        assert!(
            !comparisons_body.contains(forbidden),
            "unexpected {forbidden}"
        );
    }

    let caller_body = kernel(&emission.ir, 5);
    assert!(caller_body.contains("%call_args_0 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(caller_body.contains("%call_out_0 = getelementptr i64, ptr %scratch, i64 1"));
    let call_site = caller_body
        .split("bb0:")
        .nth(1)
        .unwrap()
        .split("call_failed0:")
        .next()
        .unwrap();
    assert!(call_site.contains("zext i32 "));
    assert!(call_site.contains(" to i64"));
    assert!(call_site.contains("store i64 "));
    assert!(
        call_site.contains("call i32 @yuz_kernel_4(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    assert!(caller_body.contains("call_failed0:"));
    let failed = caller_body
        .split("call_failed0:")
        .nth(1)
        .unwrap()
        .split("call_ok0:")
        .next()
        .unwrap();
    assert!(failed.contains("store i64 0, ptr %out, align 8"));
    assert!(failed.contains("ret i32 %v"));
    assert!(!caller_body.contains("call_invalid0:"));
    assert!(!caller_body.contains("call_error0:"));
    let call_result = caller_body
        .split("call_ok0:")
        .nth(1)
        .unwrap()
        .split("bb1:")
        .next()
        .unwrap();
    assert!(call_result.contains("load i64, ptr %call_out_0, align 8"));
    assert!(call_result.contains("trunc i64 "));
    assert!(call_result.contains(" to i32"));
    assert!(call_result.contains("store i32 "));
}

#[test]
fn char_int_casts_emit_width_conversions_and_validated_unicode_error_paths() {
    let char_ty = ValueType::Char;
    let mut functions = vec![unit_function()];
    // Char -> int for every width and signedness.
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            functions.push(conversion(char_ty.clone(), int(bits, signed)));
        }
    }
    let first_to_char = functions.len();
    // Int -> char for every source width and signedness.
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            functions.push(conversion(int(bits, signed), char_ty.clone()));
        }
    }
    let m = module(functions);
    let eligible = emitter::eligible_functions(&m).unwrap();
    assert_eq!(eligible.len(), m.functions.len());
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, eligible);

    let mut id = 1;
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            let body = kernel(&emission.ir, id);
            assert!(
                body.contains("store i32 %v2, ptr %r0"),
                "char parameter decode {bits}/{signed}"
            );
            match bits {
                32 => {
                    assert!(
                        body.contains("store i32 %v3, ptr %r1"),
                        "direct i32 char cast {bits}/{signed}"
                    );
                }
                64 => {
                    assert!(
                        body.contains("%v4 = zext i32 %v3 to i64"),
                        "zext i64 char cast {bits}/{signed}"
                    );
                    assert!(
                        body.contains("store i64 %v4, ptr %r1"),
                        "store i64 char cast {bits}/{signed}"
                    );
                }
                _ => {
                    assert!(
                        body.contains(&format!("%v4 = trunc i32 %v3 to i{bits}")),
                        "trunc char cast {bits}/{signed}"
                    );
                    assert!(body.contains(&format!("store i{bits} %v4, ptr %r1")));
                }
            }
            id += 1;
        }
    }
    assert_eq!(id, first_to_char);
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            let body = kernel(&emission.ir, id);
            if signed {
                assert!(
                    body.contains(&format!("icmp slt i{bits} ")),
                    "negative signed validation {bits}/{signed}"
                );
            } else {
                assert!(
                    !body.contains("icmp slt "),
                    "unsigned source skips sign validation {bits}/{signed}"
                );
            }
            assert!(body.contains("icmp ugt i64 "));
            assert!(body.contains(", 1114111"));
            assert!(body.contains("icmp uge i64 "));
            assert!(body.contains(", 55296"));
            assert!(body.contains("icmp ule i64 "));
            assert!(body.contains(", 57343"));
            assert!(body.contains("and i1 "));
            assert!(body.contains("or i1 "));
            assert!(body.contains("br i1 "));
            assert!(body.contains("label %cast_error0, label %cast_ok0"));
            assert!(body.contains(
                "cast_error0:\n  store i64 0, ptr %out, align 8\n  ret i32 3\ncast_ok0:"
            ));
            let ok = body
                .split("cast_ok0:")
                .nth(1)
                .unwrap()
                .split("bb1:")
                .next()
                .unwrap();
            assert!(ok.contains("trunc i64 "), "candidate trunc {bits}/{signed}");
            assert!(ok.contains(" to i32"), "candidate i32 {bits}/{signed}");
            assert!(
                ok.contains("store i32 "),
                "destination store {bits}/{signed}"
            );
            id += 1;
        }
    }
}

#[test]
fn min_max_native_builtins_emit_typed_compare_select_and_float_nan_checks() {
    let mut functions = vec![unit_function()];
    let integer_start = functions.len() as u32;
    for builtin in [Builtin::Min, Builtin::Max] {
        for bits in [8, 16, 32, 64] {
            for signed in [true, false] {
                let t = int(bits, signed);
                functions.push(function(
                    vec![t.clone(), t.clone()],
                    vec![t.clone(), t.clone(), t.clone()],
                    t,
                    vec![
                        Op::Builtin {
                            dst: 2,
                            builtin,
                            args: vec![0, 1],
                        },
                        Op::Return { src: 2 },
                    ],
                ));
            }
        }
    }
    let float_start = functions.len() as u32;
    for builtin in [Builtin::Min, Builtin::Max] {
        for bits in [32, 64] {
            let t = ValueType::Float { bits };
            functions.push(function(
                vec![t.clone(), t.clone()],
                vec![t.clone(), t.clone(), t.clone()],
                t,
                vec![
                    Op::Builtin {
                        dst: 2,
                        builtin,
                        args: vec![0, 1],
                    },
                    Op::Return { src: 2 },
                ],
            ));
        }
    }
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(
        emission.functions,
        (0..m.functions.len() as FunctionId).collect::<Vec<_>>()
    );
    let mut id = integer_start;
    for builtin in [Builtin::Min, Builtin::Max] {
        for bits in [8, 16, 32, 64] {
            for signed in [true, false] {
                let predicate = match (builtin == Builtin::Min, signed) {
                    (true, true) => "slt",
                    (false, true) => "sgt",
                    (true, false) => "ult",
                    (false, false) => "ugt",
                };
                let body = kernel(&emission.ir, id as usize);
                assert!(
                    body.contains(&format!("icmp {predicate} i{bits} ")),
                    "missing {predicate} i{bits} for {builtin:?}"
                );
                assert!(
                    body.matches("select i1 ").count() >= 2,
                    "min/max must select between loaded operands for {builtin:?} i{bits}"
                );
                assert!(body.contains(&format!(", i{bits} ")));
                assert!(!body.contains("fcmp "));
                id += 1;
            }
        }
    }
    assert_eq!(id, float_start);
    for builtin in [Builtin::Min, Builtin::Max] {
        for bits in [32, 64] {
            let llvm_ty = if bits == 32 { "float" } else { "double" };
            let predicate = if builtin == Builtin::Min {
                "olt"
            } else {
                "ogt"
            };
            let body = kernel(&emission.ir, id as usize);
            assert!(
                body.contains(&format!("fcmp {predicate} {llvm_ty} ")),
                "missing ordered {predicate} {llvm_ty} for {builtin:?}"
            );
            assert_eq!(
                body.matches(&format!("fcmp uno {llvm_ty} ")).count(),
                2,
                "float min/max must test both operands for NaN"
            );
            assert!(
                body.matches("select i1 ").count() >= 4,
                "float min/max must select the ordered winner and both NaN cases"
            );
            id += 1;
        }
    }
    assert!(!emission.ir.contains("declare "));
    assert!(!emission.ir.contains("@llvm."));
    assert!(!emission.ir.contains("call "));
    for forbidden in [
        "fmin",
        "fmax",
        "llvm.minnum",
        "llvm.maxnum",
        " fast ",
        " nnan ",
        " ninf ",
        " nsz ",
    ] {
        assert!(!emission.ir.contains(forbidden), "unexpected {forbidden}");
    }
}

#[test]
fn is_finite_and_is_nan_native_builtins_emit_constant_integer_and_pure_float_ir() {
    let mut functions = vec![unit_function()];
    let integer_start = functions.len() as u32;
    for builtin in [Builtin::IsNaN, Builtin::IsFinite] {
        for bits in [8, 16, 32, 64] {
            for signed in [true, false] {
                let t = int(bits, signed);
                functions.push(function(
                    vec![t.clone()],
                    vec![t, ValueType::Bool],
                    ValueType::Bool,
                    vec![
                        Op::Builtin {
                            dst: 1,
                            builtin,
                            args: vec![0],
                        },
                        Op::Return { src: 1 },
                    ],
                ));
            }
        }
    }
    let float_start = functions.len() as u32;
    for builtin in [Builtin::IsNaN, Builtin::IsFinite] {
        for bits in [32, 64] {
            let t = ValueType::Float { bits };
            functions.push(function(
                vec![t.clone()],
                vec![t, ValueType::Bool],
                ValueType::Bool,
                vec![
                    Op::Builtin {
                        dst: 1,
                        builtin,
                        args: vec![0],
                    },
                    Op::Return { src: 1 },
                ],
            ));
        }
    }
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(
        emission.functions,
        (0..m.functions.len() as FunctionId).collect::<Vec<_>>()
    );
    let mut id = integer_start;
    for builtin in [Builtin::IsNaN, Builtin::IsFinite] {
        for bits in [8, 16, 32, 64] {
            for signed in [true, false] {
                let body = kernel(&emission.ir, id as usize);
                let expected = if builtin == Builtin::IsNaN {
                    "store i1 0, ptr %r1"
                } else {
                    "store i1 1, ptr %r1"
                };
                assert!(
                    body.contains(expected),
                    "integer {builtin:?} i{bits}/{signed} must store a constant bool"
                );
                assert!(!body.contains("fcmp "));
                assert!(!body.contains("fsub "));
                id += 1;
            }
        }
    }
    assert_eq!(id, float_start);
    for builtin in [Builtin::IsNaN, Builtin::IsFinite] {
        for bits in [32, 64] {
            let llvm_ty = if bits == 32 { "float" } else { "double" };
            let body = kernel(&emission.ir, id as usize);
            match builtin {
                Builtin::IsNaN => {
                    assert!(body.contains(&format!("fcmp uno {llvm_ty} ")));
                    assert!(!body.contains("fsub "));
                }
                Builtin::IsFinite => {
                    assert_eq!(body.matches(&format!("fcmp ord {llvm_ty} ")).count(), 2);
                    assert!(body.contains(&format!("fsub {llvm_ty} ")));
                    assert!(body.contains("and i1 "));
                    assert!(!body.contains(&format!("fcmp uno {llvm_ty} ")));
                }
                _ => unreachable!(),
            }
            assert!(body.contains("store i1 "));
            id += 1;
        }
    }
    assert!(!emission.ir.contains("declare "));
    assert!(!emission.ir.contains("@llvm."));
    assert!(!emission.ir.contains("call "));
    for forbidden in [" fast ", " nnan ", " ninf ", " nsz "] {
        assert!(!emission.ir.contains(forbidden), "unexpected {forbidden}");
    }
}

#[test]
fn min_max_finite_and_math_builtins_are_native_eligible_while_string_stays_vm() {
    let i64ty = int(64, true);
    let u32ty = int(32, false);
    let i8ty = int(8, true);
    let f32ty = ValueType::Float { bits: 32 };
    let f64ty = ValueType::float();
    let mut functions = vec![unit_function()];
    functions.push(function(
        vec![i64ty.clone(), i64ty.clone()],
        vec![i64ty.clone(), i64ty.clone(), i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Min,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    functions.push(function(
        vec![u32ty.clone(), u32ty.clone()],
        vec![u32ty.clone(), u32ty.clone(), u32ty.clone()],
        u32ty.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Max,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    functions.push(function(
        vec![i8ty.clone()],
        vec![i8ty, ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::IsFinite,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![f32ty.clone()],
        vec![f32ty, ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::IsNaN,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    let unary_float_builtin = |builtin: Builtin| {
        function(
            vec![f64ty.clone()],
            vec![f64ty.clone(), f64ty.clone()],
            f64ty.clone(),
            vec![
                Op::Builtin {
                    dst: 1,
                    builtin,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        )
    };
    functions.push(unary_float_builtin(Builtin::Floor));
    functions.push(unary_float_builtin(Builtin::Sin));
    functions.push(function(
        vec![f64ty.clone(), f64ty.clone()],
        vec![f64ty.clone(), f64ty.clone(), f64ty.clone()],
        f64ty.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Pow,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    functions.push(function(
        vec![ValueType::String],
        vec![ValueType::String, ValueType::String],
        ValueType::String,
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::ToUpper,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![ValueType::String, ValueType::String],
        vec![
            ValueType::String,
            ValueType::String,
            ValueType::List {
                element: Box::new(ValueType::String),
            },
        ],
        ValueType::List {
            element: Box::new(ValueType::String),
        },
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Split,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    let m = module(functions);
    let ids = emitter::eligible_functions(&m).unwrap();
    assert_eq!(ids, vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, ids);
    assert_eq!(emission.ir.matches("define i32 @yuz_kernel_").count(), 10);
    assert!(
        emission
            .ir
            .contains("declare double @yuz_rt_sin_f64(double)")
    );
    assert!(
        emission
            .ir
            .contains("declare double @yuz_rt_pow_f64(double, double)")
    );
    assert!(kernel(&emission.ir, 6).contains("call double @yuz_rt_sin_f64(double "));
    assert!(kernel(&emission.ir, 7).contains("call double @yuz_rt_pow_f64(double "));
    assert!(kernel(&emission.ir, 8).contains("call ptr @yuz_rt_string_to_upper(ptr "));
    assert_eq!(
        emission
            .ir
            .matches("declare ptr @yuz_rt_string_to_upper(ptr)")
            .count(),
        1
    );
    assert!(
        kernel(&emission.ir, 9).contains("call ptr @yuz_rt_string_split(ptr "),
        "list-producing string split is native with managed List results"
    );
}

#[test]
fn transcendental_math_and_float_remainder_emit_host_wrapper_calls_and_stay_eligible() {
    let f32ty = ValueType::Float { bits: 32 };
    let f64ty = ValueType::float();
    let mut functions = vec![unit_function()];
    let unary = [
        (Builtin::Sin, "yuz_rt_sin_f64"),
        (Builtin::Cos, "yuz_rt_cos_f64"),
        (Builtin::Tan, "yuz_rt_tan_f64"),
        (Builtin::Asin, "yuz_rt_asin_f64"),
        (Builtin::Acos, "yuz_rt_acos_f64"),
        (Builtin::Atan, "yuz_rt_atan_f64"),
        (Builtin::Exp, "yuz_rt_exp_f64"),
        (Builtin::Log, "yuz_rt_log_f64"),
        (Builtin::Log10, "yuz_rt_log10_f64"),
        (Builtin::Log2, "yuz_rt_log2_f64"),
        (Builtin::Sinh, "yuz_rt_sinh_f64"),
        (Builtin::Cosh, "yuz_rt_cosh_f64"),
        (Builtin::Tanh, "yuz_rt_tanh_f64"),
    ];
    let binary = [
        (Builtin::Pow, "yuz_rt_pow_f64"),
        (Builtin::Atan2, "yuz_rt_atan2_f64"),
    ];
    let unary_start = functions.len() as u32;
    for (builtin, _) in unary {
        functions.push(function(
            vec![f64ty.clone()],
            vec![f64ty.clone(), f64ty.clone()],
            f64ty.clone(),
            vec![
                Op::Builtin {
                    dst: 1,
                    builtin,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        ));
    }
    let binary_start = functions.len() as u32;
    for (builtin, _) in binary {
        functions.push(function(
            vec![f64ty.clone(), f64ty.clone()],
            vec![f64ty.clone(), f64ty.clone(), f64ty.clone()],
            f64ty.clone(),
            vec![
                Op::Builtin {
                    dst: 2,
                    builtin,
                    args: vec![0, 1],
                },
                Op::Return { src: 2 },
            ],
        ));
    }
    let mixed_start = functions.len() as u32;
    functions.push(function(
        vec![int(8, true)],
        vec![int(8, true), f64ty.clone()],
        f64ty.clone(),
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Sin,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![f32ty.clone()],
        vec![f32ty.clone(), f64ty.clone()],
        f64ty.clone(),
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Cos,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![int(16, false), f32ty.clone()],
        vec![int(16, false), f32ty.clone(), f64ty.clone()],
        f64ty.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Pow,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    functions.push(function(
        vec![int(64, true), int(8, false)],
        vec![int(64, true), int(8, false), f64ty.clone()],
        f64ty.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Atan2,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    ));
    let rem_start = functions.len() as u32;
    for ty in [f32ty, f64ty] {
        functions.push(function(
            vec![ty.clone(), ty.clone()],
            vec![ty.clone(), ty.clone(), ty.clone()],
            ty,
            vec![
                Op::Binary {
                    dst: 2,
                    op: B::Rem,
                    left: 0,
                    right: 1,
                },
                Op::Return { src: 2 },
            ],
        ));
    }
    functions.push(function(
        vec![ValueType::String],
        vec![ValueType::String, ValueType::String],
        ValueType::String,
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::ToUpper,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    ));
    functions.push(function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Println,
                args: vec![0],
            },
            Op::Return { src: 0 },
        ],
    ));
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    let expected: Vec<FunctionId> = (0..23u32).collect();
    assert_eq!(emitter::eligible_functions(&m).unwrap(), expected);
    assert_eq!(emission.functions, expected);
    assert_eq!(emission.ir.matches("define i32 @yuz_kernel_").count(), 23);
    // 13 unary math wrappers + 2 binary math wrappers + 2 fmod wrappers +
    // string retain/release/to_upper helpers used by the now-native String
    // function at id 22.
    assert_eq!(emission.ir.matches("declare ").count(), 20);
    for (_, symbol) in unary {
        let declaration = format!("declare double @{symbol}(double)");
        assert_eq!(
            emission.ir.matches(&declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    for (_, symbol) in binary {
        let declaration = format!("declare double @{symbol}(double, double)");
        assert_eq!(
            emission.ir.matches(&declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    for declaration in [
        "declare float @yuz_rt_fmod_f32(float, float)",
        "declare double @yuz_rt_fmod_f64(double, double)",
        "declare ptr @yuz_rt_string_retain(ptr)",
        "declare void @yuz_rt_string_release(ptr)",
        "declare ptr @yuz_rt_string_to_upper(ptr)",
    ] {
        assert_eq!(
            emission.ir.matches(declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    for (offset, (_, symbol)) in unary.iter().enumerate() {
        let body = kernel(&emission.ir, unary_start as usize + offset);
        assert!(
            body.contains(&format!("call double @{symbol}(double ")),
            "unary builtin must call {symbol}"
        );
    }
    for (offset, (_, symbol)) in binary.iter().enumerate() {
        let body = kernel(&emission.ir, binary_start as usize + offset);
        assert!(
            body.contains(&format!("call double @{symbol}(double ")),
            "binary builtin must call {symbol}"
        );
    }
    let mixed = kernel(&emission.ir, mixed_start as usize);
    assert!(mixed.contains("sitofp i8 ") && mixed.contains(" to double"));
    assert!(mixed.contains("call double @yuz_rt_sin_f64(double "));
    let mixed32 = kernel(&emission.ir, mixed_start as usize + 1);
    assert!(mixed32.contains("fpext float ") && mixed32.contains(" to double"));
    assert!(mixed32.contains("call double @yuz_rt_cos_f64(double "));
    let mixed_pow = kernel(&emission.ir, mixed_start as usize + 2);
    assert!(mixed_pow.contains("uitofp i16 ") && mixed_pow.contains("fpext float "));
    assert!(mixed_pow.contains("call double @yuz_rt_pow_f64(double "));
    let mixed_atan2 = kernel(&emission.ir, mixed_start as usize + 3);
    assert!(mixed_atan2.contains("sitofp i64 ") && mixed_atan2.contains("uitofp i8 "));
    assert!(mixed_atan2.contains("call double @yuz_rt_atan2_f64(double "));

    let rem32 = kernel(&emission.ir, rem_start as usize);
    assert!(rem32.contains("fcmp oeq float "));
    assert!(rem32.contains(", 0.000000e+00"));
    assert!(rem32.contains("error0:\n  store i64 0, ptr %out, align 8\n  ret i32 2"));
    assert!(
        rem32.contains("call float @yuz_rt_fmod_f32(float "),
        "f32 remainder must call the f32 wrapper"
    );
    assert!(
        rem32.find("math0:").unwrap() < rem32.find("call float @yuz_rt_fmod_f32").unwrap(),
        "remainder call follows the zero-divisor branch"
    );
    assert!(
        !rem32.contains("double") && !rem32.contains("fpext") && !rem32.contains("frem "),
        "f32 remainder must not promote to f64 or use LLVM frem"
    );
    let rem64 = kernel(&emission.ir, rem_start as usize + 1);
    assert!(rem64.contains("fcmp oeq double "));
    assert!(rem64.contains(", 0.000000e+00"));
    assert!(rem64.contains("error0:\n  store i64 0, ptr %out, align 8\n  ret i32 2"));
    assert!(
        rem64.contains("call double @yuz_rt_fmod_f64(double "),
        "f64 remainder must call the f64 wrapper"
    );
    assert!(rem64.find("math0:").unwrap() < rem64.find("call double @yuz_rt_fmod_f64").unwrap());
    for forbidden in ["frem ", " fast ", "libm", "fmod("] {
        assert!(
            !emission.ir.contains(forbidden),
            "unexpected {forbidden} in math/remainder IR"
        );
    }
    let string_body = kernel(&emission.ir, 22);
    assert!(string_body.contains("call ptr @yuz_rt_string_retain(ptr "));
    assert!(string_body.contains("call ptr @yuz_rt_string_to_upper(ptr "));
    assert!(string_body.contains("call void @yuz_rt_string_release(ptr "));
    assert!(
        !emission.ir.contains("@yuz_kernel_23("),
        "print function 23 must stay VM-executed"
    );
}

#[test]
fn rounding_builtins_are_native_eligible_and_emit_pure_signed_zero_safe_ir() {
    let f32ty = ValueType::Float { bits: 32 };
    let f64ty = ValueType::float();
    let mut cases = Vec::new();
    for builtin in [
        Builtin::Floor,
        Builtin::Ceil,
        Builtin::Round,
        Builtin::Trunc,
    ] {
        for source in [f32ty.clone(), f64ty.clone()] {
            cases.push((builtin, source));
        }
        for bits in [8, 16, 32, 64] {
            for signed in [true, false] {
                cases.push((builtin, int(bits, signed)));
            }
        }
    }
    let mut functions = vec![unit_function()];
    for (builtin, source) in cases.iter().cloned() {
        functions.push(function(
            vec![source.clone()],
            vec![source, f64ty.clone()],
            f64ty.clone(),
            vec![
                Op::Builtin {
                    dst: 1,
                    builtin,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        ));
    }
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(
        emission.functions,
        (0..m.functions.len() as FunctionId).collect::<Vec<_>>()
    );
    assert_eq!(emission.ir.matches("declare ").count(), 2);
    assert!(
        emission
            .ir
            .contains("declare i64 @llvm.fptosi.sat.i64.f64(double)")
    );
    assert!(
        emission
            .ir
            .contains("declare double @llvm.copysign.f64(double, double)")
    );
    for (index, (builtin, source)) in cases.iter().enumerate() {
        let body = kernel(&emission.ir, index + 1);
        assert_eq!(
            body.lines()
                .filter(|line| line.contains("store double ") && line.contains("ptr %r1"))
                .count(),
            1
        );
        assert!(body.contains("store double %v"), "result is stored as f64");
        assert!(body.contains("@llvm.fptosi.sat.i64.f64(double"));
        assert!(body.contains("@llvm.copysign.f64(double"));
        assert!(body.contains("sitofp i64 ") && body.contains(" to double"));
        assert!(body.contains("fcmp ogt double ") && body.contains(", -4.503599627370496e+15"));
        assert!(body.contains("fcmp olt double ") && body.contains(", 4.503599627370496e+15"));
        assert!(body.contains("and i1 "));
        match source {
            ValueType::Float { bits: 32 } => {
                assert!(body.contains("fpext float "));
                assert!(body.contains(" to double"));
                assert!(!body.contains("sitofp i8 "));
                assert!(!body.contains("uitofp "));
                assert_eq!(body.matches("sitofp i64 ").count(), 1);
            }
            ValueType::Float { bits: 64 } => {
                assert!(!body.contains("fpext "));
                assert!(!body.contains("uitofp "));
                assert_eq!(body.matches("sitofp i64 ").count(), 1);
            }
            ValueType::Int { bits, signed: true } => {
                assert!(body.contains(&format!("sitofp i{bits} ")));
                assert!(!body.contains("uitofp "));
                assert_eq!(
                    body.matches("sitofp i64 ").count(),
                    if *bits == 64 { 2 } else { 1 }
                );
            }
            ValueType::Int {
                bits,
                signed: false,
            } => {
                assert!(body.contains(&format!("uitofp i{bits} ")));
                assert_eq!(body.matches("sitofp i64 ").count(), 1);
                if *bits != 64 {
                    assert!(!body.contains(&format!("sitofp i{bits} ")));
                }
            }
            _ => unreachable!(),
        }
        for line in body.lines().filter(|line| line.contains("call ")) {
            assert!(
                line.contains("@llvm.fptosi.sat.i64.f64") || line.contains("@llvm.copysign.f64"),
                "rounding builtin made unexpected call: {line}"
            );
        }
        let rounding_selects = body
            .lines()
            .filter(|line| line.contains("select i1 ") && !line.contains("%full_"))
            .count();
        match builtin {
            Builtin::Trunc => {
                assert_eq!(rounding_selects, 1);
                assert!(!body.contains("fadd double ") && !body.contains("fsub double "));
            }
            Builtin::Floor => {
                assert_eq!(rounding_selects, 2);
                assert!(body.contains("fsub double "));
                assert!(body.contains(", 1.000000e+00"));
                assert!(!body.contains("fadd double "));
            }
            Builtin::Ceil => {
                assert_eq!(rounding_selects, 2);
                assert!(body.contains("fadd double "));
                assert!(body.contains(", 1.000000e+00"));
                assert!(!body.contains("fsub double "));
            }
            Builtin::Round => {
                assert_eq!(rounding_selects, 3);
                assert!(body.contains("fadd double ") && body.contains("fsub double "));
                assert!(body.contains("fcmp oge double "));
                assert!(body.contains(", 5.000000e-01"));
                assert!(body.contains("fcmp ole double "));
                assert!(body.contains(", -5.000000e-01"));
            }
            _ => unreachable!(),
        }
    }
    for forbidden in [
        "libm",
        "floor",
        "ceil",
        "round",
        "@llvm.floor",
        "@llvm.ceil",
        "@llvm.round",
        "@llvm.trunc",
        "@llvm.rint",
        " fast ",
        " nsz ",
        " nnan ",
        " ninf ",
    ] {
        assert!(
            !emission.ir.contains(forbidden),
            "unexpected {forbidden} in rounding IR: {:?}",
            emission.ir.lines().find(|line| line.contains(forbidden))
        );
    }
}

#[test]
fn assert_and_assert_eq_emit_terminal_status_blocks_without_external_calls() {
    let bool_ty = ValueType::Bool;
    let unit = ValueType::Unit;
    let assert_eq_function = |t: ValueType| {
        function(
            vec![t.clone(), t.clone()],
            vec![t.clone(), t.clone(), unit.clone()],
            unit.clone(),
            vec![
                Op::Builtin {
                    dst: 2,
                    builtin: Builtin::AssertEq,
                    args: vec![0, 1],
                },
                Op::Return { src: 2 },
            ],
        )
    };
    let mut functions = vec![
        unit_function(),
        function(
            vec![bool_ty.clone()],
            vec![bool_ty.clone(), unit.clone()],
            unit.clone(),
            vec![
                Op::Builtin {
                    dst: 1,
                    builtin: Builtin::Assert,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        ),
    ];
    for value in [true, false] {
        functions.push(function(
            vec![],
            vec![bool_ty.clone(), unit.clone()],
            unit.clone(),
            vec![
                Op::Constant {
                    dst: 0,
                    value: Constant::Bool(value),
                },
                Op::Builtin {
                    dst: 1,
                    builtin: Builtin::Assert,
                    args: vec![0],
                },
                Op::Return { src: 1 },
            ],
        ));
    }
    functions.push(function(
        vec![bool_ty.clone(), bool_ty.clone()],
        vec![bool_ty.clone(), bool_ty.clone(), unit.clone(), unit.clone()],
        unit.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Assert,
                args: vec![0],
            },
            Op::Builtin {
                dst: 3,
                builtin: Builtin::Assert,
                args: vec![1],
            },
            Op::Return { src: 3 },
        ],
    ));
    let mut id = functions.len() as u32;
    let int_start = id;
    for bits in [8, 16, 32, 64] {
        for signed in [true, false] {
            functions.push(assert_eq_function(int(bits, signed)));
            id += 1;
        }
    }
    for t in [
        ValueType::Char,
        ValueType::Bool,
        ValueType::Unit,
        ValueType::Float { bits: 32 },
        ValueType::Float { bits: 64 },
    ] {
        functions.push(assert_eq_function(t));
        id += 1;
    }
    let m = module(functions);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(
        emission.functions,
        (0..m.functions.len() as FunctionId).collect::<Vec<_>>()
    );

    let param_assert = kernel(&emission.ir, 1);
    assert!(param_assert.contains("%r0 = alloca i1"));
    assert!(param_assert.contains("br i1 %v"));
    assert!(param_assert.contains("label %assert_ok0, label %assert_failed0"));
    assert!(
        param_assert.contains(
            "assert_failed0:\n  store i64 0, ptr %out, align 8\n  ret i32 4\nassert_ok0:"
        )
    );
    assert!(param_assert.contains("store i8 0, ptr %r1"));
    assert!(param_assert.contains("br label %bb1"));
    assert!(kernel(&emission.ir, 2).contains("store i1 true, ptr %r0"));
    assert!(kernel(&emission.ir, 3).contains("store i1 false, ptr %r0"));
    for constant_id in [2, 3] {
        let body = kernel(&emission.ir, constant_id);
        assert!(body.contains("label %assert_ok1, label %assert_failed1"));
        assert!(body.contains(
            "assert_failed1:\n  store i64 1, ptr %out, align 8\n  ret i32 4\nassert_ok1:"
        ));
        assert!(body.contains("store i8 0, ptr %r1"));
    }

    let repeated = kernel(&emission.ir, 4);
    assert!(repeated.contains("assert_ok0:\n  store i8 0, ptr %r2\n  br label %bb1\nbb1:"));
    assert!(repeated.contains("assert_ok1:\n  store i8 0, ptr %r3\n  br label %bb2\nbb2:"));
    for label in [
        "assert_ok0:",
        "assert_failed0:",
        "assert_ok1:",
        "assert_failed1:",
    ] {
        assert_eq!(repeated.matches(label).count(), 1, "duplicate {label}");
    }

    let mut current = int_start;
    for bits in [8, 16, 32, 64] {
        for _ in [true, false] {
            let body = kernel(&emission.ir, current as usize);
            assert!(body.contains(&format!("icmp eq i{bits} ")));
            assert!(!body.contains("fcmp "));
            assert!(body.contains("label %assert_eq_ok0, label %assert_eq_failed0"));
            assert!(body.contains(
                "assert_eq_failed0:\n  store i64 0, ptr %out, align 8\n  ret i32 5\nassert_eq_ok0:"
            ));
            assert!(body.contains("store i8 0, ptr %r2"));
            assert!(body.contains("br label %bb1"));
            current += 1;
        }
    }
    let char_body = kernel(&emission.ir, current as usize);
    assert!(char_body.contains("icmp eq i32 "));
    assert!(char_body.contains("ret i32 5"));
    current += 1;
    let bool_body = kernel(&emission.ir, current as usize);
    assert!(bool_body.contains("icmp eq i1 "));
    assert!(bool_body.contains("ret i32 5"));
    current += 1;
    let unit_body = kernel(&emission.ir, current as usize);
    assert!(unit_body.contains("br i1 true, label %assert_eq_ok0, label %assert_eq_failed0"));
    assert!(unit_body.contains("ret i32 5"));
    assert!(!unit_body.contains("fcmp oeq"));
    current += 1;
    for llvm_ty in ["float", "double"] {
        let body = kernel(&emission.ir, current as usize);
        assert!(body.contains(&format!("fcmp oeq {llvm_ty} ")));
        assert!(body.contains("ret i32 5"));
        assert!(body.contains("store i8 0, ptr %r2"));
        current += 1;
    }
    assert_eq!(current, id);

    assert!(!emission.ir.contains("declare "));
    assert!(!emission.ir.contains("@llvm."));
    assert!(!emission.ir.contains("call "));
}

#[test]
fn direct_calls_propagate_assert_and_assert_eq_statuses_without_remapping() {
    let unit = ValueType::Unit;
    let leaf_assert = function(
        vec![],
        vec![ValueType::Bool, unit.clone()],
        unit.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Bool(false),
            },
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Assert,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let caller_assert = function(
        vec![],
        vec![unit.clone()],
        unit.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 0,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let leaf_assert_eq = function(
        vec![],
        vec![int(64, true), int(64, true), unit.clone()],
        unit.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Int(2),
            },
            Op::Builtin {
                dst: 2,
                builtin: Builtin::AssertEq,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let caller_assert_eq = function(
        vec![],
        vec![unit.clone(), unit.clone()],
        unit.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Call {
                dst: 1,
                function: 2,
                args: vec![],
            },
            Op::Return { src: 1 },
        ],
    );
    let m = module(vec![
        leaf_assert,
        caller_assert,
        leaf_assert_eq,
        caller_assert_eq,
    ]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, vec![0, 1, 2, 3]);

    let leaf_assert_body = kernel(&emission.ir, 0);
    assert!(
        leaf_assert_body.contains(
            "assert_failed1:\n  store i64 1, ptr %out, align 8\n  ret i32 4\nassert_ok1:"
        )
    );
    let caller_assert_body = kernel(&emission.ir, 1);
    let status = caller_assert_body
        .lines()
        .find(|line| line.contains("call i32 @yuz_kernel_0("))
        .unwrap()
        .split(" = ")
        .next()
        .unwrap()
        .trim();
    assert!(caller_assert_body.contains(&format!(
        "call_failed0:\n  store i64 0, ptr %out, align 8\n  ret i32 {status}"
    )));
    assert!(!caller_assert_body.contains("call_error0:"));
    assert!(!caller_assert_body.contains("call_invalid0:"));
    assert!(!caller_assert_body.contains("ret i32 2"));
    assert!(!caller_assert_body.contains("ret i32 3"));
    assert!(!caller_assert_body.contains("ret i32 4"));

    let leaf_assert_eq_body = kernel(&emission.ir, 2);
    assert!(leaf_assert_eq_body.contains(
        "assert_eq_failed2:\n  store i64 2, ptr %out, align 8\n  ret i32 5\nassert_eq_ok2:"
    ));
    let caller_assert_eq_body = kernel(&emission.ir, 3);
    let status = caller_assert_eq_body
        .lines()
        .find(|line| line.contains("call i32 @yuz_kernel_2("))
        .unwrap()
        .split(" = ")
        .next()
        .unwrap()
        .trim();
    assert!(caller_assert_eq_body.contains(&format!(
        "call_failed1:\n  store i64 1, ptr %out, align 8\n  ret i32 {status}"
    )));
    assert!(!caller_assert_eq_body.contains("call_error1:"));
    assert!(!caller_assert_eq_body.contains("call_invalid1:"));
    assert!(!caller_assert_eq_body.contains("ret i32 2"));
    assert!(!caller_assert_eq_body.contains("ret i32 3"));
    assert!(!caller_assert_eq_body.contains("ret i32 5"));
}

#[test]
fn trap_instructions_are_eligible_and_emit_terminal_status_without_message_or_external_calls() {
    let trap_only = function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![Op::Trap {
            message: "hidden trap message".into(),
        }],
    );
    let trap_after_instruction = function(
        vec![ValueType::Unit],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Drop { src: 0 },
            Op::Trap {
                message: "second hidden message".into(),
            },
        ],
    );
    let m = module(vec![unit_function(), trap_only, trap_after_instruction]);
    let eligible = emitter::eligible_functions(&m).unwrap();
    assert_eq!(eligible, vec![0, 1, 2]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, eligible);

    let trap_only_body = kernel(&emission.ir, 1);
    assert!(trap_only_body.contains("store i64 0, ptr %out, align 8\n  ret i32 6"));
    assert_eq!(trap_only_body.matches("ret i32 ").count(), 1);
    assert!(
        !trap_only_body.contains("call ")
            && !trap_only_body.contains("@")
            && !trap_only_body.contains("declare ")
    );
    let trap_later_body = kernel(&emission.ir, 2);
    assert!(trap_later_body.contains("store i64 1, ptr %out, align 8\n  ret i32 6"));
    assert!(!trap_later_body.contains("call "));
    for message in ["hidden trap message", "second hidden message"] {
        assert!(!emission.ir.contains(message));
    }
    assert!(!emission.ir.contains("declare "));
}

#[test]
fn trap_callers_stay_vm_ineligible_while_trap_targets_may_call_plain_scalars() {
    let i64ty = int(64, true);
    let unit = ValueType::Unit;
    let trap_leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![Op::Trap {
            message: "leaf trap message".into(),
        }],
    );
    let calls_trap = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 1,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let calls_calls_trap = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 2,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let trap_inner = function(
        vec![],
        vec![unit.clone()],
        unit.clone(),
        vec![Op::Trap {
            message: "inner trap message".into(),
        }],
    );
    let trap_outer_calls_trap = function(
        vec![],
        vec![unit.clone()],
        unit.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 4,
                args: vec![],
            },
            Op::Trap {
                message: "outer trap message".into(),
            },
        ],
    );
    let plain_leaf = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Int(7),
            },
            Op::Return { src: 0 },
        ],
    );
    let trap_calls_plain = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 6,
                args: vec![],
            },
            Op::Trap {
                message: "after plain message".into(),
            },
        ],
    );
    let calls_trap_calls_plain = function(
        vec![],
        vec![i64ty.clone()],
        i64ty.clone(),
        vec![
            Op::Call {
                dst: 0,
                function: 7,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    let m = module(vec![
        unit_function(),
        trap_leaf,
        calls_trap,
        calls_calls_trap,
        trap_inner,
        trap_outer_calls_trap,
        plain_leaf,
        trap_calls_plain,
        calls_trap_calls_plain,
    ]);
    let eligible = emitter::eligible_functions(&m).unwrap();
    assert_eq!(eligible, vec![0, 1, 4, 6, 7]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, eligible);
    for ineligible in [2, 3, 5, 8] {
        assert!(
            !emission.ir.contains(&format!("@yuz_kernel_{ineligible}(")),
            "caller of a trap-containing function {ineligible} must stay VM-side"
        );
    }
    let trap_calls_plain_body = kernel(&emission.ir, 7);
    assert!(
        trap_calls_plain_body
            .contains("call i32 @yuz_kernel_6(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    assert!(trap_calls_plain_body.contains("store i64 1, ptr %out, align 8\n  ret i32 6"));
    for message in [
        "leaf trap message",
        "inner trap message",
        "outer trap message",
        "after plain message",
    ] {
        assert!(!emission.ir.contains(message));
    }
}

#[test]
fn string_abi_emits_pointer_registers_globals_retain_release_and_helper_calls() {
    let string = ValueType::String;
    let identity = function(
        vec![string.clone()],
        vec![string.clone()],
        string.clone(),
        vec![Op::Return { src: 0 }],
    );
    let copy = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let literals = function(
        vec![],
        vec![string.clone(), string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::String(String::new()),
            },
            Op::Drop { src: 0 },
            Op::Constant {
                dst: 1,
                value: Constant::String("a\"b\\c\n\0猫".into()),
            },
            Op::Drop { src: 1 },
            Op::Constant {
                dst: 2,
                value: Constant::String("z".into()),
            },
            Op::Return { src: 2 },
        ],
    );
    let div_error = function(
        vec![string.clone(), int(64, true)],
        vec![string.clone(), int(64, true), int(64, true), int(64, true)],
        int(64, true),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(0),
            },
            Op::Binary {
                dst: 3,
                op: B::Div,
                left: 1,
                right: 2,
            },
            Op::Return { src: 3 },
        ],
    );
    let builtins = function(
        vec![string.clone(), string.clone(), string.clone()],
        vec![
            string.clone(),
            string.clone(),
            string.clone(),
            string.clone(),
            ValueType::Bool,
            ValueType::Bool,
            int(64, true),
            ValueType::Unit,
            ValueType::Bool,
            ValueType::Bool,
            ValueType::Bool,
            int(64, true),
            int(64, true),
            string.clone(),
            string.clone(),
            string.clone(),
            string.clone(),
            string.clone(),
            string.clone(),
        ],
        string.clone(),
        vec![
            Op::Binary {
                dst: 3,
                op: B::Add,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 4,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Binary {
                dst: 5,
                op: B::Lt,
                left: 0,
                right: 1,
            },
            Op::Len { dst: 6, base: 0 },
            Op::Builtin {
                dst: 7,
                builtin: Builtin::AssertEq,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 8,
                builtin: Builtin::Contains,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 9,
                builtin: Builtin::StartsWith,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 10,
                builtin: Builtin::EndsWith,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 11,
                builtin: Builtin::IndexOf,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 12,
                builtin: Builtin::LastIndexOf,
                args: vec![0, 1],
            },
            Op::Builtin {
                dst: 13,
                builtin: Builtin::Trim,
                args: vec![0],
            },
            Op::Builtin {
                dst: 14,
                builtin: Builtin::TrimStart,
                args: vec![0],
            },
            Op::Builtin {
                dst: 15,
                builtin: Builtin::TrimEnd,
                args: vec![0],
            },
            Op::Builtin {
                dst: 16,
                builtin: Builtin::ToLower,
                args: vec![0],
            },
            Op::Builtin {
                dst: 17,
                builtin: Builtin::ToUpper,
                args: vec![0],
            },
            Op::Builtin {
                dst: 18,
                builtin: Builtin::Replace,
                args: vec![0, 1, 2],
            },
            Op::Return { src: 3 },
        ],
    );
    let caller = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Call {
                dst: 1,
                function: 0,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let mut m = module(vec![identity, copy, literals, div_error, builtins, caller]);
    m.entry = 2;
    assert_eq!(
        emitter::eligible_functions(&m).unwrap(),
        vec![0, 1, 2, 3, 4, 5]
    );
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, vec![0, 1, 2, 3, 4, 5]);

    let identity_body = kernel(&emission.ir, 0);
    assert!(identity_body.contains("%r0 = alloca ptr"));
    assert!(identity_body.contains("store ptr null, ptr %r0"));
    assert!(identity_body.contains("call ptr @yuz_rt_string_retain(ptr "));
    assert!(identity_body.contains("ptrtoint ptr "));
    assert!(identity_body.contains("store i64 "));
    assert!(identity_body.contains("ret i32 0"));

    let copy_body = kernel(&emission.ir, 1);
    assert_eq!(
        copy_body
            .matches("call ptr @yuz_rt_string_retain(ptr ")
            .count(),
        1,
        "entry retains the parameter; dead-source Copy moves ownership without another retain"
    );
    let copy_bb0 = copy_body
        .split("bb0:")
        .nth(1)
        .unwrap()
        .split("bb1:")
        .next()
        .unwrap();
    assert!(!copy_bb0.contains("call ptr @yuz_rt_string_retain(ptr "));
    assert!(copy_bb0.contains("store ptr null, ptr %r0"));
    assert!(copy_body.contains("call void @yuz_rt_string_release(ptr "));

    let literal_body = kernel(&emission.ir, 2);
    assert!(literal_body.contains("call ptr @yuz_rt_string_new(ptr @yuz_string_0, i64 0)"));
    assert!(literal_body.contains("call ptr @yuz_rt_string_new(ptr @yuz_string_1, i64 10)"));
    assert!(literal_body.contains("call ptr @yuz_rt_string_new(ptr @yuz_string_2, i64 1)"));
    assert!(literal_body.contains("call void @yuz_rt_string_release(ptr "));
    assert!(
        emission
            .ir
            .contains("@yuz_string_0 = private unnamed_addr constant [1 x i8] c\"\\00\", align 1")
    );
    assert!(emission.ir.contains(
        "@yuz_string_1 = private unnamed_addr constant [10 x i8] c\"a\\22b\\5cc\\0a\\00\\e7\\8c\\ab\", align 1"
    ));
    assert!(
        emission.ir.find("@yuz_string_0 =").unwrap() > emission.ir.rfind("}\n").unwrap(),
        "string globals must be rendered at module scope after kernels"
    );
    assert!(
        emission.ir.find("@yuz_string_0 =").unwrap() < emission.ir.find("declare ").unwrap(),
        "string globals precede helper declarations"
    );

    let div_body = kernel(&emission.ir, 3);
    let error = div_body
        .split("error1:")
        .nth(1)
        .unwrap()
        .split("math1:")
        .next()
        .unwrap();
    assert!(
        error.contains("call void @yuz_rt_string_release(ptr "),
        "division-by-zero failure must release live String registers"
    );
    assert!(error.contains("store i64 1, ptr %out, align 8"));
    assert!(error.contains("ret i32 2"));

    let builtins_body = kernel(&emission.ir, 4);
    for call in [
        "call ptr @yuz_rt_string_concat(ptr ",
        "call i32 @yuz_rt_string_eq(ptr ",
        "call i32 @yuz_rt_string_cmp(ptr ",
        "call i64 @yuz_rt_string_char_len(ptr ",
        "call i32 @yuz_rt_string_contains(ptr ",
        "call i32 @yuz_rt_string_starts_with(ptr ",
        "call i32 @yuz_rt_string_ends_with(ptr ",
        "call i64 @yuz_rt_string_index_of(ptr ",
        "call i64 @yuz_rt_string_last_index_of(ptr ",
        "call ptr @yuz_rt_string_trim(ptr ",
        "call ptr @yuz_rt_string_trim_start(ptr ",
        "call ptr @yuz_rt_string_trim_end(ptr ",
        "call ptr @yuz_rt_string_to_lower(ptr ",
        "call ptr @yuz_rt_string_to_upper(ptr ",
        "call ptr @yuz_rt_string_replace(ptr ",
    ] {
        assert!(builtins_body.contains(call), "missing {call}");
    }
    for declaration in [
        "declare ptr @yuz_rt_string_retain(ptr)",
        "declare void @yuz_rt_string_release(ptr)",
        "declare ptr @yuz_rt_string_concat(ptr, ptr)",
        "declare i32 @yuz_rt_string_eq(ptr, ptr)",
        "declare i32 @yuz_rt_string_cmp(ptr, ptr)",
        "declare i64 @yuz_rt_string_char_len(ptr)",
        "declare i32 @yuz_rt_string_contains(ptr, ptr)",
        "declare i32 @yuz_rt_string_starts_with(ptr, ptr)",
        "declare i32 @yuz_rt_string_ends_with(ptr, ptr)",
        "declare i64 @yuz_rt_string_index_of(ptr, ptr)",
        "declare i64 @yuz_rt_string_last_index_of(ptr, ptr)",
        "declare ptr @yuz_rt_string_trim(ptr)",
        "declare ptr @yuz_rt_string_trim_start(ptr)",
        "declare ptr @yuz_rt_string_trim_end(ptr)",
        "declare ptr @yuz_rt_string_to_lower(ptr)",
        "declare ptr @yuz_rt_string_to_upper(ptr)",
        "declare ptr @yuz_rt_string_replace(ptr, ptr, ptr)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1, "{declaration}");
    }

    let caller_body = kernel(&emission.ir, 5);
    assert!(
        caller_body
            .contains("call i32 @yuz_kernel_0(ptr %call_args_0, ptr %call_out_0, ptr %steps)")
    );
    assert!(caller_body.contains("ptrtoint ptr "));
    assert!(caller_body.contains("inttoptr i64 "));
    let failed = caller_body
        .split("call_failed0:")
        .nth(1)
        .unwrap()
        .split("call_ok0:")
        .next()
        .unwrap();
    assert!(
        failed.contains("call void @yuz_rt_string_release(ptr "),
        "call failure must release caller String registers"
    );
    assert!(failed.contains("ret i32 "));
}

#[test]
fn osr_string_kernel_retains_register_slots_and_targets_backward_loop() {
    let string = ValueType::String;
    let loop_fn = function(
        vec![],
        vec![
            int(64, true),
            int(64, true),
            int(64, true),
            ValueType::Bool,
            string.clone(),
            string.clone(),
        ],
        string.clone(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 0,
                value: Constant::Int(3),
            },
            Op::Constant {
                dst: 4,
                value: Constant::String("x".into()),
            },
            Op::Constant {
                dst: 5,
                value: Constant::String(String::new()),
            },
            Op::Binary {
                dst: 3,
                op: B::Lt,
                left: 1,
                right: 0,
            },
            Op::Branch {
                condition: 3,
                if_true: 7,
                if_false: 10,
            },
            Op::Copy { dst: 5, src: 4 },
            Op::Binary {
                dst: 1,
                op: B::Add,
                left: 1,
                right: 2,
            },
            Op::Jump { target: 5 },
            Op::Return { src: 5 },
        ],
    );
    let m = module(vec![loop_fn]);
    let emission = emitter::emit_function_with_osr(&m, 0).unwrap();
    assert_eq!(emission.functions, vec![0]);
    assert_eq!(emission.osr, vec![(0, 5)]);
    assert!(emission.ir.contains(
        "define i32 @yuz_osr_0_5(ptr noalias readonly %args, ptr noalias %out, ptr noalias %steps) {"
    ));
    let osr_body = emission
        .ir
        .split("define i32 @yuz_osr_0_5(")
        .nth(1)
        .unwrap()
        .split("}\n")
        .next()
        .unwrap();
    assert!(osr_body.contains("%r4 = alloca ptr"));
    assert!(osr_body.contains("%r5 = alloca ptr"));
    assert!(osr_body.contains("store ptr null, ptr %r4"));
    assert!(osr_body.contains("store ptr null, ptr %r5"));
    assert_eq!(
        osr_body
            .matches("getelementptr i64, ptr %args, i64 ")
            .count(),
        6,
        "every scalar/String register slot is decoded at OSR entry"
    );
    let prologue = osr_body.split("  br label %bb5").next().unwrap();
    assert_eq!(prologue.matches("inttoptr i64 ").count(), 2);
    assert_eq!(
        prologue
            .matches("call ptr @yuz_rt_string_retain(ptr ")
            .count(),
        2,
        "each String OSR slot is retained on entry"
    );
    assert!(osr_body.contains("  br label %bb5\n"));
    let kernel_body = emission
        .ir
        .split("define i32 @yuz_kernel_0(")
        .nth(1)
        .unwrap()
        .split("}\n")
        .next()
        .unwrap();
    assert!(kernel_body.contains("call ptr @yuz_rt_string_retain(ptr "));
    assert!(kernel_body.contains("call void @yuz_rt_string_release(ptr "));
}

#[test]
fn print_list_view_alias_and_list_string_functions_stay_vm_ineligible() {
    let string = ValueType::String;
    let integer_list = ValueType::List {
        element: Box::new(ValueType::int()),
    };
    let string_list = ValueType::List {
        element: Box::new(string.clone()),
    };
    let string_slice = ValueType::Slice {
        element: Box::new(string.clone()),
    };
    let println = function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Println,
                args: vec![0],
            },
            Op::Return { src: 0 },
        ],
    );
    let print = function(
        vec![],
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Builtin {
                dst: 0,
                builtin: Builtin::Print,
                args: vec![0],
            },
            Op::Return { src: 0 },
        ],
    );
    let alias = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![Op::Alias { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let split = function(
        vec![string.clone(), string.clone()],
        vec![string.clone(), string.clone(), string_list.clone()],
        string_list.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Split,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let chars = function(
        vec![string.clone()],
        vec![
            string.clone(),
            ValueType::List {
                element: Box::new(ValueType::Char),
            },
        ],
        ValueType::List {
            element: Box::new(ValueType::Char),
        },
        vec![
            Op::Builtin {
                dst: 1,
                builtin: Builtin::Chars,
                args: vec![0],
            },
            Op::Return { src: 1 },
        ],
    );
    let join = function(
        vec![string_slice.clone(), string.clone()],
        vec![string_slice.clone(), string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Join,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let list_alias = function(
        vec![],
        vec![integer_list.clone(), integer_list.clone()],
        integer_list.clone(),
        vec![
            Op::List {
                dst: 0,
                values: vec![],
            },
            Op::Alias { dst: 1, src: 0 },
            Op::Return { src: 1 },
        ],
    );
    let m = module(vec![
        println, print, alias, split, chars, join, list_alias,
    ]);
    assert_eq!(emitter::eligible_functions(&m).unwrap(), vec![3, 4, 5]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, vec![3, 4, 5]);
    assert!(!emission.ir.contains("@yuz_kernel_0("));
    assert!(!emission.ir.contains("@yuz_kernel_1("));
    assert!(!emission.ir.contains("@yuz_kernel_2("));
    assert!(!emission.ir.contains("@yuz_kernel_6("));
    assert!(kernel(&emission.ir, 3).contains("call ptr @yuz_rt_string_split(ptr "));
    assert!(kernel(&emission.ir, 4).contains("call ptr @yuz_rt_string_chars(ptr "));
    assert!(kernel(&emission.ir, 5).contains("call ptr @yuz_rt_slice_join(ptr "));
}

#[test]
fn string_index_and_slice_emit_pointer_helpers_and_status_paths() {
    let string = ValueType::String;
    let index_signed = function(
        vec![string.clone(), int(8, true)],
        vec![string.clone(), int(8, true), ValueType::Char],
        ValueType::Char,
        vec![
            Op::Index {
                dst: 2,
                base: 0,
                index: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let index_unsigned = function(
        vec![string.clone(), int(16, false)],
        vec![string.clone(), int(16, false), ValueType::Char],
        ValueType::Char,
        vec![
            Op::Index {
                dst: 2,
                base: 0,
                index: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let slice_all = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Slice {
                dst: 1,
                base: 0,
                start: None,
                end: None,
                inclusive: false,
            },
            Op::Return { src: 1 },
        ],
    );
    let slice_half_open = function(
        vec![string.clone(), int(64, true), int(32, false)],
        vec![
            string.clone(),
            int(64, true),
            int(32, false),
            string.clone(),
        ],
        string.clone(),
        vec![
            Op::Slice {
                dst: 3,
                base: 0,
                start: Some(1),
                end: Some(2),
                inclusive: false,
            },
            Op::Return { src: 3 },
        ],
    );
    let slice_tail = function(
        vec![string.clone(), int(64, true)],
        vec![string.clone(), int(64, true), string.clone()],
        string.clone(),
        vec![
            Op::Slice {
                dst: 2,
                base: 0,
                start: Some(1),
                end: None,
                inclusive: false,
            },
            Op::Return { src: 2 },
        ],
    );
    let slice_inclusive = function(
        vec![string.clone(), int(64, true)],
        vec![string.clone(), int(64, true), string.clone()],
        string.clone(),
        vec![
            Op::Slice {
                dst: 2,
                base: 0,
                start: None,
                end: Some(1),
                inclusive: true,
            },
            Op::Return { src: 2 },
        ],
    );
    let slice_alias = function(
        vec![string.clone()],
        vec![string.clone()],
        string.clone(),
        vec![
            Op::Slice {
                dst: 0,
                base: 0,
                start: None,
                end: None,
                inclusive: false,
            },
            Op::Return { src: 0 },
        ],
    );
    let mut m = module(vec![
        index_signed,
        index_unsigned,
        slice_all,
        slice_half_open,
        slice_tail,
        slice_inclusive,
        slice_alias,
        unit_function(),
    ]);
    m.entry = 7;
    let ids = emitter::eligible_functions(&m).unwrap();
    assert_eq!(ids, vec![0, 1, 2, 3, 4, 5, 6, 7]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, ids);
    for declaration in [
        "declare i64 @yuz_rt_string_char_at(ptr, i64)",
        "declare ptr @yuz_rt_string_slice(ptr, i64, i64, i32)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1, "{declaration}");
    }

    let signed_body = kernel(&emission.ir, 0);
    assert!(signed_body.contains("%r0 = alloca ptr"));
    assert!(signed_body.contains("store ptr null, ptr %r0"));
    assert!(signed_body.contains("%r1 = alloca i8"));
    assert!(signed_body.contains("%r2 = alloca i32"));
    assert!(signed_body.contains("sext i8 "));
    assert!(signed_body.contains("call i64 @yuz_rt_string_char_at(ptr "));
    assert!(signed_body.contains("icmp slt i64 "));
    assert!(signed_body.contains("label %string_index_failed0, label %string_index_ok0"));
    let failed = signed_body
        .split("string_index_failed0:")
        .nth(1)
        .unwrap()
        .split("string_index_ok0:")
        .next()
        .unwrap();
    assert_eq!(
        failed
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        1
    );
    assert!(failed.contains("store i64 0, ptr %out, align 8\n  ret i32 7\n"));
    assert!(
        failed.find("call void @yuz_rt_string_release").unwrap()
            < failed.find("store i64 0, ptr %out").unwrap(),
        "String index status 7 must release owned String registers before reporting out"
    );
    let ok = signed_body.split("string_index_ok0:").nth(1).unwrap();
    assert!(ok.contains("trunc i64 "));
    assert!(ok.contains("to i32"));
    assert!(ok.contains("store i32 "));

    let unsigned_body = kernel(&emission.ir, 1);
    assert!(unsigned_body.contains("zext i16 "));
    assert!(!unsigned_body.contains("sext i16 "));
    assert!(unsigned_body.contains("call i64 @yuz_rt_string_char_at(ptr "));
    assert!(unsigned_body.contains("ret i32 7"));

    let all_body = kernel(&emission.ir, 2);
    assert!(all_body.contains("%r0 = alloca ptr"));
    assert!(all_body.contains("%r1 = alloca ptr"));
    assert!(all_body.contains("store ptr null, ptr %r0"));
    assert!(all_body.contains("store ptr null, ptr %r1"));
    assert!(all_body.contains("call ptr @yuz_rt_string_slice(ptr "));
    assert!(all_body.contains("i64 0, i64 0, i32 0)"));
    assert!(all_body.contains("icmp eq ptr "));
    assert!(all_body.contains("label %string_slice_failed0, label %string_slice_ok0"));
    let failed = all_body
        .split("string_slice_failed0:")
        .nth(1)
        .unwrap()
        .split("string_slice_ok0:")
        .next()
        .unwrap();
    assert_eq!(
        failed
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        2
    );
    assert!(failed.contains("store i64 0, ptr %out, align 8\n  ret i32 8\n"));
    assert!(
        failed.rfind("call void @yuz_rt_string_release").unwrap()
            < failed.find("store i64 0, ptr %out").unwrap(),
        "String slice status 8 must release owned String registers before reporting out"
    );
    let ok = all_body.split("string_slice_ok0:").nth(1).unwrap();
    let release = ok.find("call void @yuz_rt_string_release(ptr ").unwrap();
    let store = ok.find("store ptr ").unwrap();
    assert!(
        release < store && ok[store..].contains("ptr %r1"),
        "slice destination assignment releases its previous String before storing the new slice"
    );

    let half_body = kernel(&emission.ir, 3);
    assert!(half_body.contains("call ptr @yuz_rt_string_slice(ptr "));
    assert!(half_body.contains("i32 3)"));
    assert!(half_body.contains("zext i32 "));
    assert!(half_body.contains("ret i32 8"));

    let tail_body = kernel(&emission.ir, 4);
    assert!(tail_body.contains("call ptr @yuz_rt_string_slice(ptr "));
    assert!(tail_body.contains(", i64 0, i32 1)"));

    let inclusive_body = kernel(&emission.ir, 5);
    let inclusive_call = inclusive_body
        .lines()
        .find(|line| line.contains("call ptr @yuz_rt_string_slice"))
        .unwrap();
    assert!(inclusive_call.contains("i64 0, i64 "));
    assert!(inclusive_call.contains("i32 6)"));

    let alias_body = kernel(&emission.ir, 6);
    let alias_call = alias_body
        .lines()
        .find(|line| line.contains("call ptr @yuz_rt_string_slice"))
        .unwrap();
    assert!(alias_call.contains("i32 0)"));
    let alias_ok = alias_body.split("string_slice_ok0:").nth(1).unwrap();
    let release = alias_ok
        .find("call void @yuz_rt_string_release(ptr ")
        .unwrap();
    let store = alias_ok.find("store ptr ").unwrap();
    assert!(
        release < store && alias_ok[store..].contains("ptr %r0"),
        "in-place slice assignment releases the old base pointer only after the helper returns"
    );
}

#[test]
fn list_kind_codes_and_empty_literal_emit_managed_pointer_abi() {
    let kinds = vec![
        (ValueType::Unit, 0),
        (ValueType::Bool, 1),
        (ValueType::Char, 2),
        (int(8, true), 3),
        (int(8, false), 4),
        (int(16, true), 5),
        (int(16, false), 6),
        (int(32, true), 7),
        (int(32, false), 8),
        (int(64, true), 9),
        (int(64, false), 10),
        (ValueType::Float { bits: 32 }, 11),
        (ValueType::Float { bits: 64 }, 12),
        (ValueType::String, 13),
    ];
    let mut functions = vec![unit_function()];
    let first = functions.len() as FunctionId;
    for (element, _) in &kinds {
        let list = ValueType::List {
            element: Box::new(element.clone()),
        };
        functions.push(function(
            vec![],
            vec![list.clone()],
            list,
            vec![
                Op::List {
                    dst: 0,
                    values: vec![],
                },
                Op::Return { src: 0 },
            ],
        ));
    }
    let m = module(functions);
    let mut expected = vec![0];
    expected.extend(first..first + kinds.len() as FunctionId);
    assert_eq!(emitter::eligible_functions(&m).unwrap(), expected);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, expected);
    for declaration in [
        "declare ptr @yuz_rt_list_new(ptr, i64, i32)",
        "declare void @yuz_rt_list_release(ptr)",
    ] {
        assert_eq!(
            emission.ir.matches(declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    for (offset, (_, code)) in kinds.iter().enumerate() {
        let body = kernel(&emission.ir, first as usize + offset);
        assert!(body.contains("%r0 = alloca ptr"));
        assert!(body.contains("store ptr null, ptr %r0"));
        assert!(body.contains("%scratch = alloca i64, i64 1, align 8"));
        assert!(body.contains("%list_values_0 = getelementptr i64, ptr %scratch, i64 0"));
        assert!(body.contains(&format!(
            "call ptr @yuz_rt_list_new(ptr %list_values_0, i64 0, i32 {code})"
        )));
        let failed = body
            .split("list_new_failed0:")
            .nth(1)
            .unwrap()
            .split("list_new_ok0:")
            .next()
            .unwrap();
        assert!(failed.contains("call void @yuz_rt_list_release(ptr "));
        assert!(failed.contains("store i64 0, ptr %out, align 8\n  ret i32 9"));
        let ok = body.split("list_new_ok0:").nth(1).unwrap();
        let release = ok.find("call void @yuz_rt_list_release(ptr ").unwrap();
        let store = ok.find("store ptr ").unwrap();
        assert!(
            release < store && ok[store..].contains("ptr %r0"),
            "List literal assignment releases the previous pointer before storing the new owned handle"
        );
        assert!(body.contains("store ptr null, ptr %r0"));
        assert!(body.contains("ret i32 0"));
    }
}

#[test]
fn list_operations_emit_slots_helpers_kinds_and_combined_ownership_exits() {
    let int_ty = int(64, true);
    let int_list = ValueType::List {
        element: Box::new(int_ty.clone()),
    };
    let string = ValueType::String;
    let unit = ValueType::Unit;
    let list_ops = function(
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            string.clone(),
        ],
        vec![
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            string.clone(),
            int_list.clone(),
            int_ty.clone(),
            int_ty.clone(),
            unit.clone(),
            string.clone(),
            int_list.clone(),
        ],
        int_list.clone(),
        vec![
            Op::List {
                dst: 4,
                values: vec![1, 2],
            },
            Op::Len { dst: 5, base: 4 },
            Op::Index {
                dst: 6,
                base: 4,
                index: 1,
            },
            Op::StoreIndex {
                base: 4,
                index: 1,
                value: 2,
            },
            Op::Push {
                dst: 7,
                base: 4,
                value: 2,
            },
            Op::Builtin {
                dst: 8,
                builtin: Builtin::ToUpper,
                args: vec![3],
            },
            Op::Cast { dst: 9, src: 4 },
            Op::Drop { src: 9 },
            Op::Return { src: 4 },
        ],
    );
    let list_copy = function(
        vec![int_list.clone()],
        vec![int_list.clone(), int_list.clone()],
        int_list.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let mut m = module(vec![list_ops, list_copy, unit_function()]);
    m.entry = 2;
    assert_eq!(emitter::eligible_functions(&m).unwrap(), vec![0, 1, 2]);
    let emission = emitter::emit(&m).unwrap();
    for declaration in [
        "declare ptr @yuz_rt_list_retain(ptr)",
        "declare void @yuz_rt_list_release(ptr)",
        "declare ptr @yuz_rt_list_new(ptr, i64, i32)",
        "declare i64 @yuz_rt_list_len(ptr)",
        "declare i32 @yuz_rt_list_get(ptr, i64, ptr, i32)",
        "declare i32 @yuz_rt_list_set(ptr, i64, i64, i32)",
        "declare i32 @yuz_rt_list_push(ptr, i64, i32)",
        "declare ptr @yuz_rt_string_retain(ptr)",
        "declare void @yuz_rt_string_release(ptr)",
        "declare ptr @yuz_rt_string_to_upper(ptr)",
    ] {
        assert_eq!(
            emission.ir.matches(declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    let body = kernel(&emission.ir, 0);
    for r in [0, 3, 4, 8, 9] {
        assert!(body.contains(&format!("%r{r} = alloca ptr")));
        assert!(body.contains(&format!("store ptr null, ptr %r{r}")));
    }
    assert_eq!(
        body.matches("call ptr @yuz_rt_list_retain(ptr ").count(),
        2,
        "entry retains the List parameter and same-type Cast retains for the alias"
    );
    assert_eq!(
        body.matches("call ptr @yuz_rt_string_retain(ptr ").count(),
        1,
        "entry retains the String parameter"
    );
    assert!(body.contains("%scratch = alloca i64, i64 2, align 8"));
    assert!(body.contains("%list_values_0 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(body.contains("%list_index_out_2 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(
        body.find("%list_index_out_2 = getelementptr").unwrap()
            < body.find("br label %bb0").unwrap(),
        "shared List scratch aliases are defined in the entry prologue"
    );
    assert!(body.contains("call ptr @yuz_rt_list_new(ptr %list_values_0, i64 2, i32 9)"));
    assert!(body.contains("getelementptr i64, ptr %list_values_0, i64 0"));
    assert!(body.contains("getelementptr i64, ptr %list_values_0, i64 1"));
    assert!(body.contains("call i64 @yuz_rt_list_len(ptr "));
    assert!(body.contains("call i32 @yuz_rt_list_get(ptr "));
    assert!(body.contains("ptr %list_index_out_2, i32 9)"));
    assert!(body.contains("load i64, ptr %list_index_out_2, align 8"));
    assert!(body.contains("call i32 @yuz_rt_list_set(ptr "));
    assert!(body.contains("call i32 @yuz_rt_list_push(ptr "));

    let failed_new = body
        .split("list_new_failed0:")
        .nth(1)
        .unwrap()
        .split("list_new_ok0:")
        .next()
        .unwrap();
    assert_eq!(
        failed_new
            .matches("call void @yuz_rt_list_release(ptr ")
            .count(),
        3
    );
    assert_eq!(
        failed_new
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        2
    );
    assert!(failed_new.contains("store i64 0, ptr %out, align 8\n  ret i32 9"));
    let failed_index = body
        .split("list_index_failed2:")
        .nth(1)
        .unwrap()
        .split("list_index_ok2:")
        .next()
        .unwrap();
    assert_eq!(
        failed_index
            .matches("call void @yuz_rt_list_release(ptr ")
            .count(),
        3
    );
    assert_eq!(
        failed_index
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        2
    );
    assert!(
        failed_index.rfind("call void @yuz_rt_").unwrap()
            < failed_index.find("store i64 2, ptr %out").unwrap()
    );
    assert!(failed_index.contains("ret i32 7"));
    let failed_store = body
        .split("list_store_failed3:")
        .nth(1)
        .unwrap()
        .split("list_store_ok3:")
        .next()
        .unwrap();
    assert_eq!(
        failed_store
            .matches("call void @yuz_rt_list_release(ptr ")
            .count(),
        3
    );
    assert_eq!(
        failed_store
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        2
    );
    assert!(failed_store.contains("store i64 3, ptr %out, align 8\n  ret i32 7"));
    let failed_push = body
        .split("list_push_failed4:")
        .nth(1)
        .unwrap()
        .split("list_push_ok4:")
        .next()
        .unwrap();
    assert_eq!(
        failed_push
            .matches("call void @yuz_rt_list_release(ptr ")
            .count(),
        3
    );
    assert_eq!(
        failed_push
            .matches("call void @yuz_rt_string_release(ptr ")
            .count(),
        2
    );
    assert!(failed_push.contains("store i64 4, ptr %out, align 8\n  ret i32 9"));
    let ok_push = body.split("list_push_ok4:").nth(1).unwrap();
    assert!(ok_push.contains("store i8 0, ptr %r7"));

    let drop = body
        .split("bb7:")
        .nth(1)
        .unwrap()
        .split("bb8:")
        .next()
        .unwrap();
    assert!(drop.contains("call void @yuz_rt_list_release(ptr "));
    assert!(drop.contains("store ptr null, ptr %r9"));
    let ret = body.split("bb8:").nth(1).unwrap();
    assert!(ret.contains("store ptr null, ptr %r4"));
    assert_eq!(
        ret.matches("call void @yuz_rt_list_release(ptr ").count(),
        2,
        "Return releases all other List registers"
    );
    assert_eq!(
        ret.matches("call void @yuz_rt_string_release(ptr ").count(),
        2,
        "Return releases all String registers"
    );
    assert!(
        ret.rfind("call void @yuz_rt_").unwrap() < ret.find("ret i32 0").unwrap(),
        "Return releases every other live managed handle before returning"
    );
    let copy_body = kernel(&emission.ir, 1);
    assert_eq!(
        copy_body
            .matches("call ptr @yuz_rt_list_retain(ptr ")
            .count(),
        1,
        "entry retains the List parameter; dead-source Copy moves ownership without another retain"
    );
    let copy_bb0 = copy_body
        .split("bb0:")
        .nth(1)
        .unwrap()
        .split("bb1:")
        .next()
        .unwrap();
    assert!(!copy_bb0.contains("call ptr @yuz_rt_list_retain(ptr "));
    assert!(copy_bb0.contains("store ptr null, ptr %r0"));
    assert!(copy_body.contains("call void @yuz_rt_list_release(ptr "));
}

#[test]
fn list_osr_entry_retains_list_and_string_register_slots() {
    let int_ty = int(64, true);
    let int_list = ValueType::List {
        element: Box::new(int_ty.clone()),
    };
    let string = ValueType::String;
    let loop_function = function(
        vec![int_list.clone(), string.clone(), int_ty.clone()],
        vec![
            int_list.clone(),
            string.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
            ValueType::Bool,
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::Constant {
                dst: 3,
                value: Constant::Int(0),
            },
            Op::Constant {
                dst: 4,
                value: Constant::Int(1),
            },
            Op::Binary {
                dst: 5,
                op: B::Lt,
                left: 3,
                right: 2,
            },
            Op::Branch {
                condition: 5,
                if_true: 4,
                if_false: 7,
            },
            Op::Binary {
                dst: 3,
                op: B::Add,
                left: 3,
                right: 4,
            },
            Op::Len { dst: 6, base: 0 },
            Op::Jump { target: 2 },
            Op::Return { src: 3 },
        ],
    );
    let mut m = module(vec![loop_function, unit_function()]);
    m.entry = 1;
    let emission = emitter::emit_function_with_osr(&m, 0).unwrap();
    assert_eq!(emission.functions, vec![0]);
    assert_eq!(emission.osr, vec![(0, 2)]);
    for declaration in [
        "declare ptr @yuz_rt_list_retain(ptr)",
        "declare void @yuz_rt_list_release(ptr)",
        "declare ptr @yuz_rt_string_retain(ptr)",
        "declare void @yuz_rt_string_release(ptr)",
        "declare i64 @yuz_rt_list_len(ptr)",
    ] {
        assert_eq!(
            emission.ir.matches(declaration).count(),
            1,
            "missing or duplicate {declaration}"
        );
    }
    let body = kernel(&emission.ir, 0);
    assert!(body.contains("call ptr @yuz_rt_list_retain(ptr "));
    assert!(body.contains("call ptr @yuz_rt_string_retain(ptr "));
    assert!(body.contains("call i64 @yuz_rt_list_len(ptr "));
    let osr_body = emission
        .ir
        .split("define i32 @yuz_osr_0_2(")
        .nth(1)
        .unwrap()
        .split("}\n")
        .next()
        .unwrap();
    assert_eq!(
        osr_body
            .matches("getelementptr i64, ptr %args, i64 ")
            .count(),
        7,
        "every register slot is decoded at OSR entry"
    );
    assert_eq!(
        osr_body.matches("inttoptr i64 ").count(),
        2,
        "List and String OSR slots both decode borrowed handles"
    );
    assert_eq!(
        osr_body
            .matches("call ptr @yuz_rt_list_retain(ptr ")
            .count(),
        1
    );
    assert_eq!(
        osr_body
            .matches("call ptr @yuz_rt_string_retain(ptr ")
            .count(),
        1
    );
    assert!(osr_body.contains("%r0 = alloca ptr"));
    assert!(osr_body.contains("store ptr null, ptr %r0"));
    assert!(osr_body.contains("store ptr null, ptr %r1"));
    assert!(osr_body.contains("  br label %bb2\n"));
}

#[test]
fn unsupported_list_ops_element_types_and_assert_eq_stay_vm_ineligible() {
    let int_ty = int(64, true);
    let int_list = ValueType::List {
        element: Box::new(int_ty.clone()),
    };
    let nullable_int = ValueType::Nullable(Box::new(int_ty.clone()));
    let int_slice = ValueType::Slice {
        element: Box::new(int_ty.clone()),
    };
    let weak_list = ValueType::Weak {
        target: Box::new(int_list.clone()),
    };
    let nested_list = ValueType::List {
        element: Box::new(int_list.clone()),
    };
    let nullable_element_list = ValueType::List {
        element: Box::new(nullable_int.clone()),
    };
    let array_element_list = ValueType::List {
        element: Box::new(ValueType::Array {
            element: Box::new(int_ty.clone()),
            len: 1,
        }),
    };
    let unit = ValueType::Unit;
    let list_pop = function(
        vec![int_list.clone()],
        vec![int_list.clone(), nullable_int.clone()],
        nullable_int.clone(),
        vec![Op::Pop { dst: 1, base: 0 }, Op::Return { src: 1 }],
    );
    let list_get = function(
        vec![int_list.clone(), int_ty.clone()],
        vec![int_list.clone(), int_ty.clone(), nullable_int.clone()],
        nullable_int,
        vec![
            Op::Get {
                dst: 2,
                base: 0,
                index: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let list_snapshot = function(
        vec![int_list.clone()],
        vec![int_list.clone(), int_slice.clone()],
        int_slice,
        vec![Op::Snapshot { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let list_weak = function(
        vec![int_list.clone()],
        vec![int_list.clone(), weak_list.clone()],
        weak_list,
        vec![Op::WeakNew { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let list_assert_eq = function(
        vec![int_list.clone(), int_list.clone()],
        vec![int_list.clone(), int_list.clone(), unit.clone()],
        unit,
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::AssertEq,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let list_eq = function(
        vec![int_list.clone(), int_list.clone()],
        vec![int_list.clone(), int_list.clone(), ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Binary {
                dst: 2,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let nested_list_copy = function(
        vec![nested_list.clone()],
        vec![nested_list.clone(), nested_list.clone()],
        nested_list,
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let nullable_element_copy = function(
        vec![nullable_element_list.clone()],
        vec![nullable_element_list.clone(), nullable_element_list.clone()],
        nullable_element_list,
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let array_element_copy = function(
        vec![array_element_list.clone()],
        vec![array_element_list.clone(), array_element_list.clone()],
        array_element_list,
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let m = module(vec![
        unit_function(),
        list_pop,
        list_get,
        list_snapshot,
        list_weak,
        list_assert_eq,
        list_eq,
        nested_list_copy,
        nullable_element_copy,
        array_element_copy,
    ]);
    assert_eq!(emitter::eligible_functions(&m).unwrap(), vec![0]);
    let emission = emitter::emit(&m).unwrap();
    assert_eq!(emission.functions, vec![0]);
    assert_eq!(emission.ir.matches("define i32 @yuz_kernel_").count(), 1);
}

#[test]
fn managed_copy_elides_retain_for_dead_sources_and_self_copies() {
    let string = ValueType::String;
    let dead_copy = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let live_copy = function(
        vec![string.clone()],
        vec![string.clone(), string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Copy { dst: 1, src: 0 },
            Op::Copy { dst: 2, src: 1 },
            Op::Return { src: 0 },
        ],
    );
    let self_copy = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Copy { dst: 0, src: 0 },
            Op::Cast { dst: 0, src: 0 },
            Op::Return { src: 0 },
        ],
    );
    let int_list = ValueType::List {
        element: Box::new(ValueType::int()),
    };
    let list_dead_copy = function(
        vec![int_list.clone()],
        vec![int_list.clone(), int_list.clone()],
        int_list.clone(),
        vec![Op::Copy { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let live_source = function(
        vec![string.clone()],
        vec![string.clone(), string.clone()],
        string.clone(),
        vec![
            Op::Copy { dst: 1, src: 0 },
            Op::Drop { src: 1 },
            Op::Copy { dst: 1, src: 0 },
            Op::Return { src: 0 },
        ],
    );
    let mut m = module(vec![
        dead_copy,
        live_copy,
        self_copy,
        list_dead_copy,
        live_source,
        unit_function(),
    ]);
    m.entry = 5;
    let emission = emitter::emit(&m).unwrap();
    let dead = kernel(&emission.ir, 0);
    assert_eq!(dead.matches("call ptr @yuz_rt_string_retain(ptr ").count(), 1);
    let dead_bb0 = dead.split("bb0:").nth(1).unwrap().split("bb1:").next().unwrap();
    assert!(!dead_bb0.contains("call ptr @yuz_rt_string_retain"));
    assert!(dead_bb0.contains("store ptr null, ptr %r0"));
    assert!(dead_bb0.contains("store ptr "));
    let live = kernel(&emission.ir, 1);
    assert_eq!(
        live.matches("call ptr @yuz_rt_string_retain(ptr ").count(),
        2,
        "entry retains plus the first Copy whose source is still live; second Copy moves"
    );
    let live_bb0 = live.split("bb0:").nth(1).unwrap().split("bb1:").next().unwrap();
    assert!(live_bb0.contains("call ptr @yuz_rt_string_retain(ptr "));
    let live_bb1 = live.split("bb1:").nth(1).unwrap().split("bb2:").next().unwrap();
    assert!(!live_bb1.contains("call ptr @yuz_rt_string_retain"));
    assert!(live_bb1.contains("store ptr null, ptr %r1"));
    let self_copy = kernel(&emission.ir, 2);
    assert_eq!(self_copy.matches("call ptr @yuz_rt_string_retain(ptr ").count(), 1);
    let self_bb0 = self_copy.split("bb0:").nth(1).unwrap().split("bb1:").next().unwrap();
    assert!(!self_bb0.contains("call ptr @yuz_rt_string_retain"));
    assert!(!self_bb0.contains("call void @yuz_rt_string_release"));
    let list = kernel(&emission.ir, 3);
    assert_eq!(list.matches("call ptr @yuz_rt_list_retain(ptr ").count(), 1);
    let list_bb0 = list.split("bb0:").nth(1).unwrap().split("bb1:").next().unwrap();
    assert!(!list_bb0.contains("call ptr @yuz_rt_list_retain"));
    assert!(list_bb0.contains("store ptr null, ptr %r0"));
    let source = kernel(&emission.ir, 4);
    assert_eq!(
        source.matches("call ptr @yuz_rt_string_retain(ptr ").count(),
        3,
        "source remains live for the later Copy/Return, so both Copies retain"
    );
}

#[test]
fn view_abi_emits_managed_slice_helpers_and_declines_unsupported_view_ops() {
    let ty = int(64, true);
    let list = ValueType::List {
        element: Box::new(ty.clone()),
    };
    let view = ValueType::Slice {
        element: Box::new(ty.clone()),
    };
    let string = ValueType::String;
    let string_view = ValueType::Slice {
        element: Box::new(string.clone()),
    };
    let unit = ValueType::Unit;
    let slice_from_list = function(
        vec![list.clone()],
        vec![list.clone(), view.clone()],
        view.clone(),
        vec![
            Op::Slice {
                dst: 1,
                base: 0,
                start: None,
                end: None,
                inclusive: false,
            },
            Op::Return { src: 1 },
        ],
    );
    let cast_from_list = function(
        vec![list.clone()],
        vec![list.clone(), view.clone()],
        view.clone(),
        vec![Op::Cast { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let ops = function(
        vec![view.clone(), ty.clone(), ty.clone()],
        vec![view.clone(), ty.clone(), ty.clone(), ty.clone(), ty.clone()],
        ty.clone(),
        vec![
            Op::StoreIndex {
                base: 0,
                index: 1,
                value: 2,
            },
            Op::Index {
                dst: 3,
                base: 0,
                index: 1,
            },
            Op::Len { dst: 4, base: 0 },
            Op::Return { src: 3 },
        ],
    );
    let slice_of_view = function(
        vec![view.clone(), ty.clone(), ty.clone()],
        vec![view.clone(), ty.clone(), ty.clone(), view.clone()],
        view.clone(),
        vec![
            Op::Slice {
                dst: 3,
                base: 0,
                start: Some(1),
                end: Some(2),
                inclusive: false,
            },
            Op::Return { src: 3 },
        ],
    );
    let view_equal = function(
        vec![view.clone(), view.clone()],
        vec![view.clone(), view.clone(), ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Binary {
                dst: 2,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let view_assert_eq = function(
        vec![view.clone(), view.clone()],
        vec![view.clone(), view.clone(), unit.clone()],
        unit.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::AssertEq,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let view_join = function(
        vec![string_view, string.clone()],
        vec![
            ValueType::Slice {
                element: Box::new(string.clone()),
            },
            string.clone(),
            string.clone(),
        ],
        string.clone(),
        vec![
            Op::Builtin {
                dst: 2,
                builtin: Builtin::Join,
                args: vec![0, 1],
            },
            Op::Return { src: 2 },
        ],
    );
    let view_clone = function(
        vec![view.clone()],
        vec![view.clone(), view.clone()],
        view.clone(),
        vec![Op::Clone { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let mut m = module(vec![
        slice_from_list,
        cast_from_list,
        ops,
        slice_of_view,
        view_equal,
        view_assert_eq,
        view_join,
        view_clone,
        unit_function(),
    ]);
    m.entry = 8;
    assert_eq!(
        emitter::eligible_functions(&m).unwrap(),
        vec![0, 1, 2, 3, 6, 8]
    );
    let emission = emitter::emit(&m).unwrap();
    assert!(kernel(&emission.ir, 6).contains("call ptr @yuz_rt_slice_join(ptr "));
    for declaration in [
        "declare ptr @yuz_rt_slice_retain(ptr)",
        "declare void @yuz_rt_slice_release(ptr)",
        "declare ptr @yuz_rt_slice_from_list(ptr, i64, i64, i32)",
        "declare ptr @yuz_rt_slice_from_slice(ptr, i64, i64, i32)",
        "declare ptr @yuz_rt_slice_from_list_whole(ptr)",
        "declare i64 @yuz_rt_slice_len(ptr)",
        "declare i32 @yuz_rt_slice_get(ptr, i64, ptr, i32)",
        "declare i32 @yuz_rt_slice_set(ptr, i64, i64, i32)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1, "{declaration}");
    }
    let from_list_body = kernel(&emission.ir, 0);
    assert!(from_list_body.contains("call ptr @yuz_rt_slice_from_list(ptr "));
    assert!(from_list_body.contains("slice_bounds_failed0:"));
    assert!(from_list_body.contains("ret i32 8"));
    let cast_body = kernel(&emission.ir, 1);
    assert!(cast_body.contains("call ptr @yuz_rt_slice_from_list_whole(ptr "));
    assert!(cast_body.contains("string_alloc_failed0:"));
    assert!(cast_body.contains("ret i32 12"));
    let ops_body = kernel(&emission.ir, 2);
    assert!(ops_body.contains("call i32 @yuz_rt_slice_set(ptr "));
    assert!(ops_body.contains("call i32 @yuz_rt_slice_get(ptr "));
    assert!(ops_body.contains("call i64 @yuz_rt_slice_len(ptr "));
    assert!(ops_body.contains("%slice_index_out_1 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(ops_body.contains("slice_store_failed0:"));
    assert!(ops_body.contains("slice_index_failed1:"));
    let nested_body = kernel(&emission.ir, 3);
    assert!(nested_body.contains("call ptr @yuz_rt_slice_from_slice(ptr "));
}

#[test]
fn array_abi_emits_managed_value_copy_clone_and_slice_helpers() {
    let int_ty = int(64, true);
    let array = ValueType::Array {
        element: Box::new(int_ty.clone()),
        len: 3,
    };
    let view = ValueType::Slice {
        element: Box::new(int_ty.clone()),
    };
    let make_array = function(
        vec![],
        vec![array.clone(), int_ty.clone(), int_ty.clone(), int_ty.clone()],
        array.clone(),
        vec![
            Op::Constant {
                dst: 1,
                value: Constant::Int(1),
            },
            Op::Constant {
                dst: 2,
                value: Constant::Int(2),
            },
            Op::Constant {
                dst: 3,
                value: Constant::Int(3),
            },
            Op::Array {
                dst: 0,
                values: vec![1, 2, 3],
            },
            Op::Return { src: 0 },
        ],
    );
    let array_param = function(
        vec![array.clone()],
        vec![array.clone(), int_ty.clone()],
        int_ty.clone(),
        vec![
            Op::Len { dst: 1, base: 0 },
            Op::Return { src: 1 },
        ],
    );
    let array_copy = function(
        vec![array.clone()],
        vec![array.clone(), array.clone(), int_ty.clone()],
        array.clone(),
        vec![
            Op::Copy { dst: 1, src: 0 },
            Op::Len { dst: 2, base: 0 },
            Op::Return { src: 1 },
        ],
    );
    let array_clone = function(
        vec![array.clone()],
        vec![array.clone(), array.clone()],
        array.clone(),
        vec![Op::Clone { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let array_store = function(
        vec![array.clone(), int_ty.clone(), int_ty.clone()],
        vec![
            array.clone(),
            int_ty.clone(),
            int_ty.clone(),
            int_ty.clone(),
        ],
        int_ty.clone(),
        vec![
            Op::StoreIndex {
                base: 0,
                index: 1,
                value: 2,
            },
            Op::Index {
                dst: 3,
                base: 0,
                index: 1,
            },
            Op::Return { src: 3 },
        ],
    );
    let cast_view = function(
        vec![array.clone()],
        vec![array.clone(), view.clone()],
        view.clone(),
        vec![Op::Cast { dst: 1, src: 0 }, Op::Return { src: 1 }],
    );
    let slice_view = function(
        vec![array.clone()],
        vec![array.clone(), view.clone()],
        view.clone(),
        vec![
            Op::Slice {
                dst: 1,
                base: 0,
                start: None,
                end: None,
                inclusive: false,
            },
            Op::Return { src: 1 },
        ],
    );
    let array_eq = function(
        vec![array.clone(), array.clone()],
        vec![array.clone(), array.clone(), ValueType::Bool],
        ValueType::Bool,
        vec![
            Op::Binary {
                dst: 2,
                op: B::Eq,
                left: 0,
                right: 1,
            },
            Op::Return { src: 2 },
        ],
    );
    let mut m = module(vec![
        make_array,
        array_param,
        array_copy,
        array_clone,
        array_store,
        cast_view,
        slice_view,
        array_eq,
        unit_function(),
    ]);
    m.entry = 8;
    assert_eq!(
        emitter::eligible_functions(&m).unwrap(),
        vec![0, 1, 2, 3, 4, 5, 6, 8]
    );
    let emission = emitter::emit(&m).unwrap();
    for declaration in [
        "declare void @yuz_rt_array_release(ptr)",
        "declare ptr @yuz_rt_array_new(ptr, i64, i32)",
        "declare i64 @yuz_rt_array_len(ptr)",
        "declare ptr @yuz_rt_array_clone(ptr)",
        "declare i32 @yuz_rt_array_get(ptr, i64, ptr, i32)",
        "declare i32 @yuz_rt_array_set(ptr, i64, i64, i32)",
        "declare ptr @yuz_rt_slice_from_array(ptr, i64, i64, i32)",
        "declare ptr @yuz_rt_slice_from_array_whole(ptr)",
    ] {
        assert_eq!(emission.ir.matches(declaration).count(), 1, "{declaration}");
    }
    let make_body = kernel(&emission.ir, 0);
    assert!(make_body.contains("%array_values_3 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(make_body.contains("call ptr @yuz_rt_array_new(ptr %array_values_3, i64 3, i32 9)"));
    assert!(make_body.contains("ret i32 12"));
    let param_body = kernel(&emission.ir, 1);
    assert!(param_body.contains("call ptr @yuz_rt_array_clone(ptr "));
    assert!(param_body.contains("entry_clone_failed0:"));
    assert!(param_body.contains("call i64 @yuz_rt_array_len(ptr "));
    let copy_body = kernel(&emission.ir, 2);
    assert!(copy_body.contains("array_clone_failed0:"));
    assert!(copy_body.contains("ret i32 12"));
    let clone_body = kernel(&emission.ir, 3);
    assert!(clone_body.contains("array_clone_failed0:"));
    assert!(clone_body.contains("call ptr @yuz_rt_array_clone(ptr "));
    let store_body = kernel(&emission.ir, 4);
    assert!(store_body.contains("call i32 @yuz_rt_array_set(ptr "));
    assert!(store_body.contains("call i32 @yuz_rt_array_get(ptr "));
    assert!(store_body.contains("%array_index_out_1 = getelementptr i64, ptr %scratch, i64 0"));
    assert!(store_body.contains("array_store_failed0:"));
    assert!(store_body.contains("array_index_failed1:"));
    let cast_body = kernel(&emission.ir, 5);
    assert!(cast_body.contains("call ptr @yuz_rt_slice_from_array_whole(ptr "));
    let slice_body = kernel(&emission.ir, 6);
    assert!(slice_body.contains("call ptr @yuz_rt_slice_from_array(ptr "));
    assert!(slice_body.contains("slice_bounds_failed0:"));
}
