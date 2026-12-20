#![cfg(feature = "llvm-jit")]
use yuz::{
    jit::native,
    vm::{
        execute::{self, NativeDispatcher, Value},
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
fn expected(builtin: &str, arg: &Value) -> f64 {
    let x = match arg {
        Value::Int { signed: true, .. } => arg.as_int().unwrap() as f64,
        Value::Int {
            value,
            signed: false,
            ..
        } => *value as f64,
        Value::Float32(v) => *v as f64,
        Value::Float64(v) => *v,
        _ => panic!("unexpected rounding argument {arg}"),
    };
    match builtin {
        "floor" => x.floor(),
        "ceil" => x.ceil(),
        "round" => x.round(),
        "trunc" => x.trunc(),
        _ => unreachable!(),
    }
}
fn check_call(
    dispatcher: &mut native::Dispatcher<'_>,
    module: &yuz::vm::ir::Module,
    builtin: &str,
    name: &str,
    arg: &Value,
) {
    let actual = direct_call(dispatcher, module, name, std::slice::from_ref(arg));
    let expected = expected(builtin, arg);
    match actual {
        Value::Float64(actual) if expected.is_nan() => {
            assert!(
                actual.is_nan(),
                "{name}({arg}) should be NaN, got bits {:#x}",
                actual.to_bits()
            );
        }
        Value::Float64(actual) => {
            assert_eq!(
                actual.to_bits(),
                expected.to_bits(),
                "{name}({arg}) native {actual} bits {:#x}, expected {expected} bits {:#x}",
                actual.to_bits(),
                expected.to_bits()
            );
        }
        other => panic!("{name} returned non-float64 {other}"),
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_rounding_builtins_match_vm_for_float64_cases() {
    let m = module(
        r#"
        use std.math as m;
        func floor64(v float64) float64{return m.floor(v);}
        func ceil64(v float64) float64{return m.ceil(v);}
        func round64(v float64) float64{return m.round(v);}
        func trunc64(v float64) float64{return m.trunc(v);}
        func main() float64{
            assert_eq(floor64(2.7),2.0);
            assert_eq(floor64(-2.7),-3.0);
            assert_eq(floor64(-0.5),-1.0);
            assert_eq(ceil64(2.3),3.0);
            assert_eq(ceil64(-2.3),-2.0);
            assert_eq(ceil64(0.5),1.0);
            assert_eq(ceil64(-0.5),-0.0);
            assert_eq(round64(2.5),3.0);
            assert_eq(round64(-2.5),-3.0);
            assert_eq(round64(0.5),1.0);
            assert_eq(round64(-0.5),-1.0);
            assert_eq(round64(2.49),2.0);
            assert_eq(round64(-2.49),-2.0);
            assert_eq(trunc64(2.9),2.0);
            assert_eq(trunc64(-2.9),-2.0);
            assert_eq(trunc64(-0.5),-0.0);
            assert_eq(trunc64(-0.0),-0.0);
            const large = 4503599627370496.0;
            const halfLarge = 4503599627370495.5;
            assert_eq(floor64(large),large);
            assert_eq(ceil64(large),large);
            assert_eq(round64(large),large);
            assert_eq(trunc64(large),large);
            assert_eq(floor64(halfLarge),4503599627370495.0);
            assert_eq(ceil64(halfLarge),large);
            assert_eq(round64(halfLarge),large);
            assert_eq(trunc64(halfLarge),4503599627370495.0);
            assert_eq(floor64(-halfLarge),-large);
            assert_eq(ceil64(-halfLarge),-4503599627370495.0);
            assert_eq(round64(-halfLarge),-large);
            assert_eq(trunc64(-halfLarge),-4503599627370495.0);
            const inf = m.exp(1000);
            const negInf = m.log(0);
            assert_eq(floor64(inf),inf);
            assert_eq(ceil64(negInf),negInf);
            assert_eq(round64(inf),inf);
            assert_eq(trunc64(negInf),negInf);
            const nan = m.log(-1);
            assert(m.isNaN(floor64(nan)));
            assert(m.isNaN(ceil64(nan)));
            assert(m.isNaN(round64(nan)));
            assert(m.isNaN(trunc64(nan)));
            return round64(-2.5);
        }
    "#,
    );
    let eligible = eligible_names(&m);
    let names = ["floor64", "ceil64", "round64", "trunc64"];
    for expected in names {
        assert!(
            eligible.contains(&expected),
            "rounding helper {expected} should be native eligible"
        );
    }
    assert!(
        eligible.contains(&"main"),
        "main uses only scalar math and assertions, which are now native eligible"
    );
    let expected_execution = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected_execution);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let values = [
        0.0,
        -0.0,
        0.1,
        -0.1,
        0.4,
        -0.4,
        0.5,
        -0.5,
        0.49999999999999994,
        -0.49999999999999994,
        1.5,
        -1.5,
        2.3,
        -2.3,
        2.5,
        -2.5,
        2.7,
        -2.7,
        3.5,
        -3.5,
        4503599627370495.5,
        -4503599627370495.5,
        4503599627370496.0,
        -4503599627370496.0,
        9007199254740992.0,
        -9007199254740992.0,
        f64::MIN_POSITIVE,
        -f64::MIN_POSITIVE,
        f64::MAX,
        f64::MIN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0x7ff8_0000_0000_1234),
    ];
    for (builtin, name) in [
        ("floor", "floor64"),
        ("ceil", "ceil64"),
        ("round", "round64"),
        ("trunc", "trunc64"),
    ] {
        for value in values {
            check_call(&mut dispatcher, &m, builtin, name, &Value::Float64(value));
        }
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_rounding_builtins_match_vm_for_integer_and_float32_inputs() {
    let m = module(
        r#"
        use std.math as m;
        func floor_i8(v int8) float64{return m.floor(v);}
        func ceil_i8(v int8) float64{return m.ceil(v);}
        func round_i8(v int8) float64{return m.round(v);}
        func trunc_i8(v int8) float64{return m.trunc(v);}
        func floor_u16(v uint16) float64{return m.floor(v);}
        func ceil_u16(v uint16) float64{return m.ceil(v);}
        func round_u16(v uint16) float64{return m.round(v);}
        func trunc_u16(v uint16) float64{return m.trunc(v);}
        func floor_i64(v int64) float64{return m.floor(v);}
        func ceil_i64(v int64) float64{return m.ceil(v);}
        func round_i64(v int64) float64{return m.round(v);}
        func trunc_i64(v int64) float64{return m.trunc(v);}
        func floor_u64(v uint64) float64{return m.floor(v);}
        func ceil_u64(v uint64) float64{return m.ceil(v);}
        func round_u64(v uint64) float64{return m.round(v);}
        func trunc_u64(v uint64) float64{return m.trunc(v);}
        func floor_f32(v float32) float64{return m.floor(v);}
        func ceil_f32(v float32) float64{return m.ceil(v);}
        func round_f32(v float32) float64{return m.round(v);}
        func trunc_f32(v float32) float64{return m.trunc(v);}
        func main() float64{
            assert_eq(floor_i8(int8(-3)),-3.0);
            assert_eq(ceil_i8(int8(-3)),-3.0);
            assert_eq(round_i8(int8(-3)),-3.0);
            assert_eq(trunc_i8(int8(-3)),-3.0);
            assert_eq(floor_u16(uint16(3)),3.0);
            assert_eq(ceil_u16(uint16(3)),3.0);
            assert_eq(round_u16(uint16(3)),3.0);
            assert_eq(trunc_u16(uint16(3)),3.0);
            assert_eq(floor_i64(int64(-3)),-3.0);
            assert_eq(ceil_i64(int64(-3)),-3.0);
            assert_eq(round_i64(int64(-3)),-3.0);
            assert_eq(trunc_i64(int64(-3)),-3.0);
            assert_eq(floor_u64(uint64(3)),3.0);
            assert_eq(ceil_u64(uint64(3)),3.0);
            assert_eq(round_u64(uint64(3)),3.0);
            assert_eq(trunc_u64(uint64(3)),3.0);
            assert_eq(floor_f32(float32(2.5)),2.0);
            assert_eq(ceil_f32(float32(2.5)),3.0);
            assert_eq(round_f32(float32(-2.5)),-3.0);
            assert_eq(trunc_f32(float32(-2.5)),-2.0);
            assert_eq(floor_f32(float32(-0.5)),-1.0);
            assert_eq(ceil_f32(float32(-0.5)),-0.0);
            assert_eq(round_f32(float32(-0.5)),-1.0);
            assert_eq(trunc_f32(float32(-0.5)),-0.0);
            const nan = m.log(-1);
            assert(m.isNaN(floor_f32(float32(nan))));
            return floor_f32(float32(2.5));
        }
    "#,
    );
    let eligible = eligible_names(&m);
    let builtins = ["floor", "ceil", "round", "trunc"];
    let suffixes = ["i8", "u16", "i64", "u64", "f32"];
    for builtin in builtins {
        for suffix in suffixes {
            let name = format!("{builtin}_{suffix}");
            assert!(
                eligible.contains(&name.as_str()),
                "rounding helper {name} should be native eligible"
            );
        }
    }
    assert!(
        eligible.contains(&"main"),
        "main uses only scalar math and assertions, which are now native eligible"
    );
    let expected_execution = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected_execution);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let int_cases = [
        ("i8", int(0x80, 8, true)),
        ("i8", int(0xfd, 8, true)),
        ("i8", int(127, 8, true)),
        ("u16", int(u16::MAX as u64, 16, false)),
        ("i64", int(1u64 << 63, 64, true)),
        ("i64", int(i64::MAX as u64, 64, true)),
        ("u64", int(u64::MAX, 64, false)),
        ("u64", int(1u64 << 63, 64, false)),
    ];
    for builtin in builtins {
        for (suffix, arg) in &int_cases {
            let name = format!("{builtin}_{suffix}");
            check_call(&mut dispatcher, &m, builtin, &name, arg);
        }
    }
    for builtin in builtins {
        let name = format!("{builtin}_f32");
        for value in [
            0.0f32,
            -0.0,
            0.5,
            -0.5,
            2.5,
            -2.5,
            2.7,
            -2.7,
            0.49999994,
            -0.49999994,
            f32::MAX,
            f32::MIN,
            f32::INFINITY,
            f32::NEG_INFINITY,
            f32::NAN,
        ] {
            check_call(&mut dispatcher, &m, builtin, &name, &Value::Float32(value));
        }
    }
}
