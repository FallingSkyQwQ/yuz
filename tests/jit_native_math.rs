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
fn expect_f32(value: Value, expected: f32) {
    match value {
        Value::Float32(actual) => assert_eq!(actual.to_bits(), expected.to_bits()),
        _ => panic!("expected float32 result"),
    }
}
fn expect_f64(value: Value, expected: f64) {
    match value {
        Value::Float64(actual) => assert_eq!(actual.to_bits(), expected.to_bits()),
        _ => panic!("expected float64 result"),
    }
}
fn expect_f32_nan(value: Value) {
    match value {
        Value::Float32(actual) => assert!(actual.is_nan()),
        _ => panic!("expected float32 NaN result"),
    }
}
fn expect_f64_nan(value: Value) {
    match value {
        Value::Float64(actual) => assert!(actual.is_nan()),
        _ => panic!("expected float64 NaN result"),
    }
}
fn eligible_names(module: &yuz::vm::ir::Module) -> Vec<&str> {
    yuz::jit::emit::eligible_functions(module)
        .unwrap()
        .into_iter()
        .map(|id| module.functions[id as usize].name.as_str())
        .collect()
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_min_max_match_vm_for_integers_and_floats_including_nan_and_infinities() {
    let m = module(
        r#"
        func min_i8(a int8,b int8) int8{return std.math.min(a,b);}
        func max_i8(a int8,b int8) int8{return std.math.max(a,b);}
        func min_u8(a uint8,b uint8) uint8{return std.math.min(a,b);}
        func max_u8(a uint8,b uint8) uint8{return std.math.max(a,b);}
        func min_i16(a int16,b int16) int16{return std.math.min(a,b);}
        func max_i16(a int16,b int16) int16{return std.math.max(a,b);}
        func min_u16(a uint16,b uint16) uint16{return std.math.min(a,b);}
        func max_u16(a uint16,b uint16) uint16{return std.math.max(a,b);}
        func min_i32(a int32,b int32) int32{return std.math.min(a,b);}
        func max_i32(a int32,b int32) int32{return std.math.max(a,b);}
        func min_u32(a uint32,b uint32) uint32{return std.math.min(a,b);}
        func max_u32(a uint32,b uint32) uint32{return std.math.max(a,b);}
        func min_i64(a int64,b int64) int64{return std.math.min(a,b);}
        func max_i64(a int64,b int64) int64{return std.math.max(a,b);}
        func min_u64(a uint64,b uint64) uint64{return std.math.min(a,b);}
        func max_u64(a uint64,b uint64) uint64{return std.math.max(a,b);}
        func min_f32(a float32,b float32) float32{return std.math.min(a,b);}
        func max_f32(a float32,b float32) float32{return std.math.max(a,b);}
        func min_f64(a float64,b float64) float64{return std.math.min(a,b);}
        func max_f64(a float64,b float64) float64{return std.math.max(a,b);}
        func main(){
            assert_eq(min_i8(int8(-127),int8(127)),int8(-127));
            assert_eq(max_i8(int8(-127),int8(127)),int8(127));
            assert_eq(min_u8(uint8(250),uint8(3)),uint8(3));
            assert_eq(max_u8(uint8(250),uint8(3)),uint8(250));
            assert_eq(min_i16(int16(-32767),int16(32767)),int16(-32767));
            assert_eq(max_i16(int16(-32767),int16(32767)),int16(32767));
            assert_eq(min_u16(uint16(65535),uint16(2)),uint16(2));
            assert_eq(max_u16(uint16(65535),uint16(2)),uint16(65535));
            assert_eq(min_i32(int32(-2147483647),int32(2147483647)),int32(-2147483647));
            assert_eq(max_i32(int32(-2147483647),int32(2147483647)),int32(2147483647));
            assert_eq(min_u32(uint32(4294967295),uint32(7)),uint32(7));
            assert_eq(max_u32(uint32(4294967295),uint32(7)),uint32(4294967295));
            assert_eq(min_i64(int64(-9223372036854775807),int64(9223372036854775807)),int64(-9223372036854775807));
            assert_eq(max_i64(int64(-9223372036854775807),int64(9223372036854775807)),int64(9223372036854775807));
            assert_eq(min_u64(uint64(18446744073709551615),uint64(1)),uint64(1));
            assert_eq(min_u64(uint64(9223372036854775808),uint64(1)),uint64(1));
            assert_eq(max_u64(uint64(18446744073709551615),uint64(1)),uint64(18446744073709551615));
            const nan=std.math.log(-1);
            const nan32=float32(nan);
            const inf=std.math.exp(1000);
            const negInf=std.math.log(0);
            const inf32=float32(inf);
            const negInf32=float32(negInf);
            assert_eq(min_f64(nan,2.5),2.5);
            assert_eq(min_f64(2.5,nan),2.5);
            assert(std.math.isNaN(min_f64(nan,nan)));
            assert_eq(max_f64(nan,2.5),2.5);
            assert_eq(max_f64(2.5,nan),2.5);
            assert(std.math.isNaN(max_f64(nan,nan)));
            assert_eq(min_f64(negInf,0.0),negInf);
            assert_eq(min_f64(0.0,negInf),negInf);
            assert_eq(max_f64(inf,0.0),inf);
            assert_eq(max_f64(negInf,inf),inf);
            assert_eq(min_f64(-1.5,2.25),-1.5);
            assert_eq(max_f64(-1.5,2.25),2.25);
            assert_eq(min_f32(nan32,float32(2.5)),float32(2.5));
            assert_eq(min_f32(float32(2.5),nan32),float32(2.5));
            assert(std.math.isNaN(min_f32(nan32,nan32)));
            assert_eq(max_f32(nan32,float32(2.5)),float32(2.5));
            assert_eq(max_f32(float32(2.5),nan32),float32(2.5));
            assert(std.math.isNaN(max_f32(nan32,nan32)));
            assert_eq(min_f32(negInf32,float32(0.0)),negInf32);
            assert_eq(max_f32(inf32,float32(0.0)),inf32);
            assert_eq(max_f32(negInf32,inf32),inf32);
            assert_eq(min_f32(float32(-1.5),float32(2.25)),float32(-1.5));
            assert_eq(max_f32(float32(-1.5),float32(2.25)),float32(2.25));
        }
    "#,
    );
    let eligible = eligible_names(&m);
    for expected in [
        "min_i8", "max_i8", "min_u8", "max_u8", "min_i16", "max_i16", "min_u16", "max_u16",
        "min_i32", "max_i32", "min_u32", "max_u32", "min_i64", "max_i64", "min_u64", "max_u64",
        "min_f32", "max_f32", "min_f64", "max_f64",
    ] {
        assert!(
            eligible.contains(&expected),
            "math helper {expected} should be native eligible"
        );
    }
    assert!(
        eligible.contains(&"main"),
        "main uses only scalar math and assertions, which are now native eligible"
    );
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let integer_cases = [
        (
            "min_i8",
            int(0xfd, 8, true),
            int(5, 8, true),
            int(0xfd, 8, true),
        ),
        (
            "max_i8",
            int(0x81, 8, true),
            int(0x7f, 8, true),
            int(0x7f, 8, true),
        ),
        (
            "min_u8",
            int(250, 8, false),
            int(3, 8, false),
            int(3, 8, false),
        ),
        (
            "max_u8",
            int(250, 8, false),
            int(3, 8, false),
            int(250, 8, false),
        ),
        (
            "min_i16",
            int(0xfffb, 16, true),
            int(5, 16, true),
            int(0xfffb, 16, true),
        ),
        (
            "max_u16",
            int(u16::MAX as u64, 16, false),
            int(2, 16, false),
            int(u16::MAX as u64, 16, false),
        ),
        (
            "min_i32",
            int(0xffff_fff9, 32, true),
            int(5, 32, true),
            int(0xffff_fff9, 32, true),
        ),
        (
            "max_u32",
            int(u32::MAX as u64, 32, false),
            int(2, 32, false),
            int(u32::MAX as u64, 32, false),
        ),
        (
            "min_i64",
            int(1u64 << 63, 64, true),
            int(3, 64, true),
            int(1u64 << 63, 64, true),
        ),
        (
            "max_i64",
            int(i64::MAX as u64, 64, true),
            int(3, 64, true),
            int(i64::MAX as u64, 64, true),
        ),
        (
            "min_u64",
            int(u64::MAX, 64, false),
            int(1, 64, false),
            int(1, 64, false),
        ),
        (
            "max_u64",
            int(u64::MAX, 64, false),
            int(1, 64, false),
            int(u64::MAX, 64, false),
        ),
    ];
    for (name, a, b, expected) in integer_cases {
        let actual = direct_call(&mut dispatcher, &m, name, &[a, b]);
        assert_eq!(actual, expected, "direct native {name}");
    }
    expect_f64(
        direct_call(
            &mut dispatcher,
            &m,
            "min_f64",
            &[Value::Float64(f64::NAN), Value::Float64(3.0)],
        ),
        3.0,
    );
    expect_f64(
        direct_call(
            &mut dispatcher,
            &m,
            "max_f64",
            &[Value::Float64(3.0), Value::Float64(f64::NAN)],
        ),
        3.0,
    );
    expect_f64_nan(direct_call(
        &mut dispatcher,
        &m,
        "min_f64",
        &[Value::Float64(f64::NAN), Value::Float64(f64::NAN)],
    ));
    expect_f64(
        direct_call(
            &mut dispatcher,
            &m,
            "max_f64",
            &[
                Value::Float64(f64::NEG_INFINITY),
                Value::Float64(f64::INFINITY),
            ],
        ),
        f64::INFINITY,
    );
    expect_f32(
        direct_call(
            &mut dispatcher,
            &m,
            "min_f32",
            &[Value::Float32(f32::NAN), Value::Float32(3.0)],
        ),
        3.0,
    );
    expect_f32(
        direct_call(
            &mut dispatcher,
            &m,
            "max_f32",
            &[Value::Float32(3.0), Value::Float32(f32::NAN)],
        ),
        3.0,
    );
    expect_f32_nan(direct_call(
        &mut dispatcher,
        &m,
        "max_f32",
        &[Value::Float32(f32::NAN), Value::Float32(f32::NAN)],
    ));
    expect_f32(
        direct_call(
            &mut dispatcher,
            &m,
            "min_f32",
            &[Value::Float32(f32::NEG_INFINITY), Value::Float32(0.0)],
        ),
        f32::NEG_INFINITY,
    );
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_is_finite_and_is_nan_match_vm_across_every_numeric_width() {
    let m = module(
        r#"
        func finite_i8(v int8) bool{return std.math.isFinite(v);}
        func nan_i8(v int8) bool{return std.math.isNaN(v);}
        func finite_u8(v uint8) bool{return std.math.isFinite(v);}
        func nan_u8(v uint8) bool{return std.math.isNaN(v);}
        func finite_i16(v int16) bool{return std.math.isFinite(v);}
        func nan_i16(v int16) bool{return std.math.isNaN(v);}
        func finite_u16(v uint16) bool{return std.math.isFinite(v);}
        func nan_u16(v uint16) bool{return std.math.isNaN(v);}
        func finite_i32(v int32) bool{return std.math.isFinite(v);}
        func nan_i32(v int32) bool{return std.math.isNaN(v);}
        func finite_u32(v uint32) bool{return std.math.isFinite(v);}
        func nan_u32(v uint32) bool{return std.math.isNaN(v);}
        func finite_i64(v int64) bool{return std.math.isFinite(v);}
        func nan_i64(v int64) bool{return std.math.isNaN(v);}
        func finite_u64(v uint64) bool{return std.math.isFinite(v);}
        func nan_u64(v uint64) bool{return std.math.isNaN(v);}
        func finite_f32(v float32) bool{return std.math.isFinite(v);}
        func nan_f32(v float32) bool{return std.math.isNaN(v);}
        func finite_f64(v float64) bool{return std.math.isFinite(v);}
        func nan_f64(v float64) bool{return std.math.isNaN(v);}
        func main(){
            assert(finite_i8(int8(-127)));assert(!nan_i8(int8(-127)));
            assert(finite_u8(uint8(255)));assert(!nan_u8(uint8(255)));
            assert(finite_i16(int16(-32767)));assert(!nan_i16(int16(-32767)));
            assert(finite_u16(uint16(65535)));assert(!nan_u16(uint16(65535)));
            assert(finite_i32(int32(-2147483647)));assert(!nan_i32(int32(-2147483647)));
            assert(finite_u32(uint32(4294967295)));assert(!nan_u32(uint32(4294967295)));
            assert(finite_i64(int64(-9223372036854775807)));assert(!nan_i64(int64(-9223372036854775807)));
            assert(finite_u64(uint64(18446744073709551615)));assert(!nan_u64(uint64(18446744073709551615)));
            const nan=std.math.log(-1);
            const nan32=float32(nan);
            const inf=std.math.exp(1000);
            const negInf=std.math.log(0);
            const inf32=float32(inf);
            assert(finite_f64(1.25));assert(!finite_f64(nan));assert(!finite_f64(inf));assert(!finite_f64(negInf));
            assert(nan_f64(nan));assert(!nan_f64(1.25));assert(!nan_f64(inf));
            assert(finite_f32(float32(1.25)));assert(!finite_f32(nan32));assert(!finite_f32(inf32));
            assert(nan_f32(nan32));assert(!nan_f32(float32(1.25)));assert(!nan_f32(inf32));
        }
    "#,
    );
    let eligible = eligible_names(&m);
    for expected in [
        "finite_i8",
        "nan_i8",
        "finite_u8",
        "nan_u8",
        "finite_i16",
        "nan_i16",
        "finite_u16",
        "nan_u16",
        "finite_i32",
        "nan_i32",
        "finite_u32",
        "nan_u32",
        "finite_i64",
        "nan_i64",
        "finite_u64",
        "nan_u64",
        "finite_f32",
        "nan_f32",
        "finite_f64",
        "nan_f64",
    ] {
        assert!(
            eligible.contains(&expected),
            "finite/NaN helper {expected} should be native eligible"
        );
    }
    assert!(
        eligible.contains(&"main"),
        "main uses only scalar math and assertions, which are now native eligible"
    );
    let expected = execute::execute(&m).unwrap();
    let report = native::execute_report(&m, &Default::default()).unwrap();
    assert_eq!(report.execution, expected);
    assert_eq!(report.compiled_functions, eligible.len());
    assert!(report.native_calls > 0);

    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    let checks = [
        ("finite_i8", int(0x81, 8, true), Value::Bool(true)),
        ("nan_i8", int(0x81, 8, true), Value::Bool(false)),
        ("finite_u8", int(255, 8, false), Value::Bool(true)),
        ("nan_u8", int(255, 8, false), Value::Bool(false)),
        ("finite_i16", int(0xfffb, 16, true), Value::Bool(true)),
        ("nan_i16", int(0xfffb, 16, true), Value::Bool(false)),
        (
            "finite_u16",
            int(u16::MAX as u64, 16, false),
            Value::Bool(true),
        ),
        (
            "nan_u16",
            int(u16::MAX as u64, 16, false),
            Value::Bool(false),
        ),
        ("finite_i32", int(0x8000_0000, 32, true), Value::Bool(true)),
        ("nan_i32", int(0x8000_0000, 32, true), Value::Bool(false)),
        (
            "finite_u32",
            int(u32::MAX as u64, 32, false),
            Value::Bool(true),
        ),
        (
            "nan_u32",
            int(u32::MAX as u64, 32, false),
            Value::Bool(false),
        ),
        ("finite_i64", int(1u64 << 63, 64, true), Value::Bool(true)),
        ("nan_i64", int(1u64 << 63, 64, true), Value::Bool(false)),
        ("finite_u64", int(u64::MAX, 64, false), Value::Bool(true)),
        ("nan_u64", int(u64::MAX, 64, false), Value::Bool(false)),
    ];
    for (name, arg, expected) in checks {
        let actual = direct_call(&mut dispatcher, &m, name, &[arg]);
        assert_eq!(actual, expected, "direct native {name}");
    }
    for (name, arg, expected) in [
        ("finite_f64", f64::NAN, false),
        ("nan_f64", f64::NAN, true),
        ("finite_f64", f64::INFINITY, false),
        ("finite_f64", f64::NEG_INFINITY, false),
        ("nan_f64", f64::INFINITY, false),
        ("finite_f64", 1.25, true),
        ("nan_f64", 1.25, false),
    ] {
        let actual = direct_call(&mut dispatcher, &m, name, &[Value::Float64(arg)]);
        assert_eq!(
            actual,
            Value::Bool(expected),
            "direct native {name} for {arg}"
        );
    }
    for (name, arg, expected) in [
        ("finite_f32", f32::NAN, false),
        ("nan_f32", f32::NAN, true),
        ("finite_f32", f32::INFINITY, false),
        ("nan_f32", f32::INFINITY, false),
        ("finite_f32", 1.25, true),
        ("nan_f32", 1.25, false),
    ] {
        let actual = direct_call(&mut dispatcher, &m, name, &[Value::Float32(arg)]);
        assert_eq!(
            actual,
            Value::Bool(expected),
            "direct native {name} for {arg}"
        );
    }
}

#[test]
#[ignore = "requires YUZ_LLVM_LIBRARY"]
fn native_math_helpers_round_trip_direct_arguments_and_results() {
    let m = module(
        r#"
        func imin(a int64,b int64) int64{return std.math.min(a,b);}
        func umin(a uint64,b uint64) uint64{return std.math.min(a,b);}
        func umax(a uint64,b uint64) uint64{return std.math.max(a,b);}
        func fmin(a float64,b float64) float64{return std.math.min(a,b);}
        func fmax32(a float32,b float32) float32{return std.math.max(a,b);}
        func finite(a float64) bool{return std.math.isFinite(a);}
        func isnan(a float64) bool{return std.math.isNaN(a);}
        func main(){
            assert_eq(imin(1,2),1);
            assert_eq(umin(uint64(1),uint64(2)),uint64(1));
            assert_eq(umax(uint64(1),uint64(2)),uint64(2));
            assert_eq(fmin(1.0,2.0),1.0);
            assert_eq(fmax32(float32(1),float32(2)),float32(2));
            assert(finite(1.0));
            assert(isnan(std.math.log(-1)));
        }
    "#,
    );
    let mut dispatcher = native::Dispatcher::new(&m, &native::library_path().unwrap()).unwrap();
    assert_eq!(
        direct_call(
            &mut dispatcher,
            &m,
            "imin",
            &[int(u64::MAX - 4, 64, true), int(7, 64, true)]
        ),
        int(u64::MAX - 4, 64, true)
    );
    assert_eq!(
        direct_call(
            &mut dispatcher,
            &m,
            "umin",
            &[int(u64::MAX, 64, false), int(9, 64, false)]
        ),
        int(9, 64, false)
    );
    assert_eq!(
        direct_call(
            &mut dispatcher,
            &m,
            "umax",
            &[int(u64::MAX, 64, false), int(9, 64, false)]
        ),
        int(u64::MAX, 64, false)
    );
    let nan = f64::from_bits(0x7ff8_0000_0000_1234);
    expect_f64(
        direct_call(
            &mut dispatcher,
            &m,
            "fmin",
            &[Value::Float64(nan), Value::Float64(-7.5)],
        ),
        -7.5,
    );
    expect_f64_nan(direct_call(
        &mut dispatcher,
        &m,
        "fmin",
        &[Value::Float64(nan), Value::Float64(f64::NAN)],
    ));
    expect_f32(
        direct_call(
            &mut dispatcher,
            &m,
            "fmax32",
            &[Value::Float32(f32::NEG_INFINITY), Value::Float32(4.5)],
        ),
        4.5,
    );
    assert_eq!(
        direct_call(
            &mut dispatcher,
            &m,
            "finite",
            &[Value::Float64(f64::INFINITY)]
        ),
        Value::Bool(false)
    );
    assert_eq!(
        direct_call(&mut dispatcher, &m, "isnan", &[Value::Float64(nan)]),
        Value::Bool(true)
    );
}
