#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{
        execute::{self, NativeDispatcher, Value},
        ir::Op,
        lower,
    },
};
fn module(source: &str) -> yuz::vm::ir::Module {
    lower::lower(&yuz::compile(source).unwrap(), "main").unwrap()
}
fn int(value: u64, bits: u8, signed: bool) -> Value {
    Value::Int {
        value,
        bits,
        signed,
    }
}
fn direct_call(
    dispatcher: &mut native::Dispatcher<'_>,
    module: &yuz::vm::ir::Module,
    name: &str,
    args: &[Value],
) -> Value {
    let id = module
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("missing function {name}"));
    let mut steps = 0;
    dispatcher
        .call(module, id as u32, args, &mut steps)
        .unwrap()
        .unwrap_or_else(|| panic!("function {name} was not native"))
}
fn eligible_names(module: &yuz::vm::ir::Module) -> Vec<&str> {
    yuz::jit::emit::eligible_functions(module)
        .unwrap()
        .into_iter()
        .map(|id| module.functions[id as usize].name.as_str())
        .collect()
}
fn expect_f64(value: Value, expected: f64, context: &str) {
    match value {
        Value::Float64(actual) if expected.is_nan() => {
            assert!(
                actual.is_nan(),
                "{context}: expected NaN, got {actual} bits {:#x}",
                actual.to_bits()
            );
        }
        Value::Float64(actual) => {
            assert_eq!(
                actual.to_bits(),
                expected.to_bits(),
                "{context}: native {actual} bits {:#x}, expected {expected} bits {:#x}",
                actual.to_bits(),
                expected.to_bits()
            );
        }
        other => panic!("{context}: expected float64, got {other}"),
    }
}
fn expect_f32(value: Value, expected: f32, context: &str) {
    match value {
        Value::Float32(actual) if expected.is_nan() => {
            assert!(
                actual.is_nan(),
                "{context}: expected NaN, got {actual} bits {:#x}",
                actual.to_bits()
            );
        }
        Value::Float32(actual) => {
            assert_eq!(
                actual.to_bits(),
                expected.to_bits(),
                "{context}: native {actual} bits {:#x}, expected {expected} bits {:#x}",
                actual.to_bits(),
                expected.to_bits()
            );
        }
        other => panic!("{context}: expected float32, got {other}"),
    }
}
fn numeric_f64(value: &Value) -> f64 {
    match value {
        Value::Int { signed: true, .. } => value.as_int().unwrap() as f64,
        Value::Int { value, .. } => *value as f64,
        Value::Float32(x) => *x as f64,
        Value::Float64(x) => *x,
        other => panic!("expected numeric value, got {other}"),
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_transcendental_builtins_match_vm_for_float64_cases() {
    let m = module(
        r#"
        use std.math as m;
        func pow64(a float64,b float64) float64{return m.pow(a,b);}
        func sin64(x float64) float64{return m.sin(x);}
        func cos64(x float64) float64{return m.cos(x);}
        func tan64(x float64) float64{return m.tan(x);}
        func asin64(x float64) float64{return m.asin(x);}
        func acos64(x float64) float64{return m.acos(x);}
        func atan64(x float64) float64{return m.atan(x);}
        func atan2_64(y float64,x float64) float64{return m.atan2(y,x);}
        func exp64(x float64) float64{return m.exp(x);}
        func log64(x float64) float64{return m.log(x);}
        func log10_64(x float64) float64{return m.log10(x);}
        func log2_64(x float64) float64{return m.log2(x);}
        func sinh64(x float64) float64{return m.sinh(x);}
        func cosh64(x float64) float64{return m.cosh(x);}
        func tanh64(x float64) float64{return m.tanh(x);}
        func main() float64{
            assert_eq(sin64(0.0),0.0);
            assert_eq(cos64(0.0),1.0);
            assert_eq(tan64(0.0),0.0);
            assert_eq(asin64(0.0),0.0);
            assert_eq(acos64(1.0),0.0);
            assert_eq(atan64(0.0),0.0);
            assert_eq(atan2_64(0.0,1.0),0.0);
            assert_eq(exp64(0.0),1.0);
            assert_eq(log64(1.0),0.0);
            assert_eq(log10_64(1.0),0.0);
            assert_eq(log2_64(1.0),0.0);
            assert_eq(sinh64(0.0),0.0);
            assert_eq(cosh64(0.0),1.0);
            assert_eq(tanh64(0.0),0.0);
            assert_eq(pow64(2.0,3.0),8.0);
            assert_eq(pow64(2.0,-1.0),0.5);
            assert(m.isNaN(asin64(2.0)));
            assert(m.isNaN(acos64(-2.0)));
            assert(m.isNaN(log64(-1.0)));
            assert(m.isNaN(log10_64(-1.0)));
            assert(m.isNaN(log2_64(-1.0)));
            const inf=m.exp(1000);
            const negInf=m.log(0);
            assert(m.isNaN(sin64(inf)));
            assert(m.isNaN(cos64(inf)));
            assert(m.isNaN(tan64(inf)));
            assert(m.isFinite(atan64(inf)));
            assert(!m.isFinite(sinh64(inf)));
            assert(!m.isFinite(cosh64(negInf)));
            assert(m.isFinite(tanh64(inf)));
            assert_eq(tanh64(negInf),-1.0);
            assert_eq(exp64(negInf),0.0);
            assert(m.isNaN(pow64(-1.0,0.5)));
            assert(m.isFinite(atan2_64(-0.0,-0.0)));
            return sin64(1.0)+pow64(2.0,3.0)+atan2_64(1.0,1.0);
        }
    "#,
    );
    let eligible = eligible_names(&m);
    for expected in [
        "pow64", "sin64", "cos64", "tan64", "asin64", "acos64", "atan64", "atan2_64", "exp64",
        "log64", "log10_64", "log2_64", "sinh64", "cosh64", "tanh64", "main",
    ] {
        assert!(
            eligible.contains(&expected),
            "math helper {expected} should be native eligible"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let unary: [(&str, fn(f64) -> f64); 13] = [
        ("sin64", f64::sin),
        ("cos64", f64::cos),
        ("tan64", f64::tan),
        ("asin64", f64::asin),
        ("acos64", f64::acos),
        ("atan64", f64::atan),
        ("exp64", f64::exp),
        ("log64", f64::ln),
        ("log10_64", f64::log10),
        ("log2_64", f64::log2),
        ("sinh64", f64::sinh),
        ("cosh64", f64::cosh),
        ("tanh64", f64::tanh),
    ];
    let values = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        0.5,
        -0.5,
        2.0,
        -2.0,
        10.0,
        -10.0,
        0.1,
        1000.0,
        -1000.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0x7ff8_0000_0000_1234),
        f64::MIN_POSITIVE,
        f64::MAX,
        f32::MAX as f64,
    ];
    for (name, operation) in unary {
        for value in values {
            let actual = direct_call(&mut dispatcher, &m, name, &[Value::Float64(value)]);
            expect_f64(actual, operation(value), &format!("{name}({value})"));
        }
    }
    for (a, b) in [
        (2.0, 3.0),
        (-2.0, 3.0),
        (-2.0, 0.5),
        (0.0, 0.0),
        (0.0, -1.0),
        (f64::INFINITY, 0.0),
        (f64::INFINITY, 2.0),
        (f64::NAN, 0.0),
        (2.0, f64::NAN),
        (1.0, f64::INFINITY),
        (-1.0, f64::INFINITY),
        (f64::NEG_INFINITY, 3.0),
    ] {
        let actual = direct_call(
            &mut dispatcher,
            &m,
            "pow64",
            &[Value::Float64(a), Value::Float64(b)],
        );
        expect_f64(actual, a.powf(b), &format!("pow64({a},{b})"));
    }
    for (y, x) in [
        (0.0, 0.0),
        (0.0, -0.0),
        (-0.0, 0.0),
        (-0.0, -0.0),
        (1.0, 1.0),
        (-1.0, 1.0),
        (1.0, -1.0),
        (-1.0, -1.0),
        (f64::INFINITY, 1.0),
        (f64::NEG_INFINITY, -1.0),
        (f64::NAN, 1.0),
        (1.0, f64::NAN),
    ] {
        let actual = direct_call(
            &mut dispatcher,
            &m,
            "atan2_64",
            &[Value::Float64(y), Value::Float64(x)],
        );
        expect_f64(actual, y.atan2(x), &format!("atan2_64({y},{x})"));
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_transcendental_promotions_and_float_remainder_match_vm_semantics() {
    let m = module(
        r#"
        use std.math as m;
        func sin_i8(x int8) float64{return m.sin(x);}
        func cos_u16(x uint16) float64{return m.cos(x);}
        func tan_i64(x int64) float64{return m.tan(x);}
        func asin_f32(x float32) float64{return m.asin(x);}
        func acos_f32(x float32) float64{return m.acos(x);}
        func atan_f32(x float32) float64{return m.atan(x);}
        func exp_u64(x uint64) float64{return m.exp(x);}
        func log_i32(x int32) float64{return m.log(x);}
        func log10_f32(x float32) float64{return m.log10(x);}
        func log2_u8(x uint8) float64{return m.log2(x);}
        func sinh_f32(x float32) float64{return m.sinh(x);}
        func cosh_i16(x int16) float64{return m.cosh(x);}
        func tanh_f32(x float32) float64{return m.tanh(x);}
        func pow_mixed(a int8,b float32) float64{return m.pow(a,b);}
        func atan2_mixed(a uint64,b float32) float64{return m.atan2(a,b);}
        func rem32(a float32,b float32) float32{return a%b;}
        func rem64(a float64,b float64) float64{return a%b;}
        func main() float64{
            assert_eq(sin_i8(int8(0)),0.0);
            assert_eq(cos_u16(uint16(0)),1.0);
            assert_eq(tan_i64(int64(0)),0.0);
            assert_eq(asin_f32(float32(0)),0.0);
            assert_eq(acos_f32(float32(1)),0.0);
            assert_eq(atan_f32(float32(0)),0.0);
            assert_eq(exp_u64(uint64(0)),1.0);
            assert_eq(log_i32(int32(1)),0.0);
            assert_eq(log10_f32(float32(1)),0.0);
            assert_eq(log2_u8(uint8(1)),0.0);
            assert_eq(sinh_f32(float32(0)),0.0);
            assert_eq(cosh_i16(int16(0)),1.0);
            assert_eq(tanh_f32(float32(0)),0.0);
            assert_eq(pow_mixed(int8(2),float32(3)),8.0);
            assert_eq(atan2_mixed(uint64(0),float32(1)),0.0);
            assert_eq(rem32(float32(7.5),float32(3.0)),float32(1.5));
            assert_eq(rem64(7.5,3.0),1.5);
            assert_eq(rem64(-7.5,3.0),-1.5);
            const nan=m.log(-1);
            const inf=m.exp(1000);
            assert(m.isNaN(asin_f32(float32(2))));
            assert(m.isNaN(rem64(nan,3.0)));
            assert(m.isNaN(rem32(float32(nan),float32(3.0))));
            assert_eq(rem64(7.5,inf),7.5);
            assert(m.isNaN(rem64(inf,3.0)));
            return rem64(-7.5,3.0);
        }
    "#,
    );
    let eligible = eligible_names(&m);
    for expected in [
        "sin_i8",
        "cos_u16",
        "tan_i64",
        "asin_f32",
        "acos_f32",
        "atan_f32",
        "exp_u64",
        "log_i32",
        "log10_f32",
        "log2_u8",
        "sinh_f32",
        "cosh_i16",
        "tanh_f32",
        "pow_mixed",
        "atan2_mixed",
        "rem32",
        "rem64",
        "main",
    ] {
        assert!(
            eligible.contains(&expected),
            "scalar helper {expected} should be native eligible"
        );
    }
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let unary_cases: [(&str, Value, fn(f64) -> f64); 13] = [
        ("sin_i8", int(0xfb, 8, true), f64::sin),
        ("cos_u16", int(10, 16, false), f64::cos),
        ("tan_i64", int((-3i64) as u64, 64, true), f64::tan),
        ("asin_f32", Value::Float32(0.5), f64::asin),
        ("acos_f32", Value::Float32(0.5), f64::acos),
        ("atan_f32", Value::Float32(-1.0), f64::atan),
        ("exp_u64", int(3, 64, false), f64::exp),
        ("log_i32", int(10, 32, true), f64::ln),
        ("log10_f32", Value::Float32(100.0), f64::log10),
        ("log2_u8", int(8, 8, false), f64::log2),
        ("sinh_f32", Value::Float32(1.5), f64::sinh),
        ("cosh_i16", int(0xfffe, 16, true), f64::cosh),
        ("tanh_f32", Value::Float32(0.5), f64::tanh),
    ];
    for (name, arg, operation) in unary_cases {
        let expected = operation(numeric_f64(&arg));
        let actual = direct_call(&mut dispatcher, &m, name, std::slice::from_ref(&arg));
        expect_f64(actual, expected, name);
    }
    let pow_args = [int(0xfe, 8, true), Value::Float32(3.0)];
    let pow_expected = numeric_f64(&pow_args[0]).powf(numeric_f64(&pow_args[1]));
    expect_f64(
        direct_call(&mut dispatcher, &m, "pow_mixed", &pow_args),
        pow_expected,
        "pow_mixed",
    );
    let atan2_args = [int(1, 64, false), Value::Float32(0.5)];
    let atan2_expected = numeric_f64(&atan2_args[0]).atan2(numeric_f64(&atan2_args[1]));
    expect_f64(
        direct_call(&mut dispatcher, &m, "atan2_mixed", &atan2_args),
        atan2_expected,
        "atan2_mixed",
    );

    for (a, b) in [
        (7.5, 3.0),
        (-7.5, 3.0),
        (7.5, -3.0),
        (-7.5, -3.0),
        (0.0, 3.0),
        (-0.0, 3.0),
        (7.5, f64::INFINITY),
        (f64::INFINITY, 3.0),
        (f64::NAN, 3.0),
        (7.5, f64::NAN),
        (1e300, 3.0),
        (-1e-300, 7.0),
    ] {
        let actual = direct_call(
            &mut dispatcher,
            &m,
            "rem64",
            &[Value::Float64(a), Value::Float64(b)],
        );
        expect_f64(actual, a % b, &format!("rem64({a},{b})"));
    }
    for (a, b) in [
        (7.5f32, 3.0f32),
        (-7.5, 3.0),
        (7.5, -3.0),
        (-7.5, -3.0),
        (0.0, 3.0),
        (-0.0, 3.0),
        (f32::from_bits(0x3f80_0001), 0.5),
        (f32::MAX, 1.000_000_1),
        (7.5, f32::INFINITY),
        (f32::INFINITY, 3.0),
        (f32::NAN, 3.0),
        (7.5, f32::NAN),
        (1e-30, 3e-30),
    ] {
        let actual = direct_call(
            &mut dispatcher,
            &m,
            "rem32",
            &[Value::Float32(a), Value::Float32(b)],
        );
        expect_f32(actual, a % b, &format!("rem32({a},{b})"));
    }

    for (name, ty) in [("rem64", "float64"), ("rem32", "float32")] {
        let id = m.functions.iter().position(|f| f.name == name).unwrap() as u32;
        let rem_span = m.functions[id as usize]
            .code
            .iter()
            .find_map(|instruction| {
                matches!(
                    instruction.op,
                    Op::Binary {
                        op: yuz::ast::BinaryOp::Rem,
                        ..
                    }
                )
                .then_some(instruction.span)
            })
            .unwrap();
        for divisor in [0.0f64, -0.0f64] {
            let (a, b) = if ty == "float64" {
                (Value::Float64(7.5), Value::Float64(divisor))
            } else {
                (Value::Float32(7.5), Value::Float32(divisor as f32))
            };
            let mut steps = 0;
            let error = dispatcher.call(&m, id, &[a, b], &mut steps).unwrap_err();
            assert!(
                error.message.contains("LLVM: division by zero"),
                "{name}/{divisor}: {error}"
            );
            assert_eq!(error.span, rem_span);
            assert!(steps > 0);
        }
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_float_remainder_zero_divisor_is_terminal() {
    for source in [
        "func main() float{return 7.5%0.0;}",
        "func main() float{return 7.5%-0.0;}",
        "func main() float{return 0.0%0.0;}",
        "func main() float32{return float32(7.5)%float32(0.0);}",
        "func main() float32{return float32(7.5)%float32(-0.0);}",
        "func main() float32{return float32(0.0)%float32(0.0);}",
    ] {
        let m = module(source);
        let vm = execute::execute(&m).unwrap_err();
        assert!(vm.message.contains("division by zero"), "{source}: {vm}");
        let native = native::execute(&m).unwrap_err();
        assert!(
            native.message.contains("LLVM: division by zero"),
            "{source}: {native}"
        );
    }
}
