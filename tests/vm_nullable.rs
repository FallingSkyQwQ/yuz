use yuz::{
    ast::{BinaryOp, Diagnostic, Span},
    vm::{
        self,
        execute::{MemoryStats, NativeDispatcher, Options, Value},
        ir::*,
    },
};

fn both(source: &str) -> Module {
    let program = yuz::compile(source).unwrap_or_else(|error| panic!("{source}\n{error}"));
    let module =
        vm::lower::lower(&program, "main").unwrap_or_else(|error| panic!("{source}\n{error}"));
    vm::verify::verify(&module).unwrap();
    let reference = yuz::runtime::execute(&program)
        .unwrap_or_else(|error| panic!("reference: {source}\n{error}"));
    let result =
        vm::execute::execute(&module).unwrap_or_else(|error| panic!("VM: {source}\n{error}"));
    assert_eq!(result.stdout, reference.stdout, "{source}");
    assert_eq!(
        result.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    module
}
fn nullable(ty: ValueType) -> ValueType {
    ValueType::Nullable(Box::new(ty))
}
fn ins(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::new(10, 20),
    }
}
fn raw(types: Vec<ValueType>, ret: ValueType, ops: Vec<Op>) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "main".into(),
            params: vec![],
            return_type: ret,
            registers: types,
            code: ops.into_iter().map(ins).collect(),
            preserve: vec![],
            span: Span::default(),
        }],
    }
}

#[test]
fn nullable_integer_literals_arithmetic_and_results_preserve_every_width() {
    for (ty, high, wrapped, bits, signed) in [
        ("int8", "127", "-128", 8, true),
        ("int16", "32767", "-32768", 16, true),
        ("int32", "2147483647", "-2147483648", 32, true),
        (
            "int64",
            "9223372036854775807",
            "-9223372036854775808",
            64,
            true,
        ),
        ("uint8", "255", "0", 8, false),
        ("uint16", "65535", "0", 16, false),
        ("uint32", "4294967295", "0", 32, false),
        ("uint64", "18446744073709551615", "0", 64, false),
    ] {
        let source = format!(
            r#"
            func echo(value {ty}?) {ty}? {{return value;}}
            func result() {ty}? {{return {high} + 1;}}
            func main() {ty}? {{
                var value {ty}?={high}+1;
                assert_eq(value??1,{ty}({wrapped}));
                assert_eq(echo({high})??0,{ty}({high}));
                assert_eq(result()??1,{ty}({wrapped}));
                value=null;assert(value==null);assert(null==value);
                value={high};assert(value!=null);assert(null!=value);
                if value!=null {{assert_eq(value+1,{ty}({wrapped}));}}
                const elements List[{ty}?]=[null,{high}+1];
                assert(elements[0]==null);assert_eq(elements[1]??1,{ty}({wrapped}));
                std.io.println(value);return value;
            }}"#
        );
        let module = both(&source);
        let value = vm::execute::execute(&module).unwrap().value;
        assert!(matches!(value, Value::Int {bits:b,signed:s,..} if b==bits && s==signed));
        for function in &module.functions {
            for instruction in &function.code {
                if let Op::Binary {
                    op: BinaryOp::Add,
                    left,
                    ..
                } = instruction.op
                {
                    assert_eq!(
                        function.registers[left as usize],
                        ValueType::Int { bits, signed }
                    );
                }
            }
        }
    }
}
#[test]
fn nullable_float_bool_char_string_and_unit_keep_payload_representation() {
    for (ty, bits) in [("float32", 32), ("float64", 64)] {
        let module = both(&format!(
            r#"func main() {ty}? {{
            var value {ty}?=-(0.25+0.5);assert_eq(value??1.0,{ty}(-0.75));
            const values List[{ty}?]=[null,0.5+1.0];
            assert_eq(values.get(1)??null,values[1]);
            value=null;assert_eq(value??0.25,{ty}(0.25));return 0.5+1.0;
        }}"#
        ));
        let value = vm::execute::execute(&module).unwrap().value;
        assert!(matches!(
            (value, bits),
            (Value::Float32(_), 32) | (Value::Float64(_), 64)
        ));
    }
    both(
        r#"func main(){
        const flag bool?=true;assert(flag??false);const letter char?='😀';assert_eq(letter??'x','😀');
        const text string?="猫"+"😀";assert_eq(text??"","猫😀");
        const absent string?=null;std.io.println(absent);std.io.println(text);
        const values List[bool?]=[null,true,false];assert_eq(values.clone(),values);
    }"#,
    );
    let module = raw(
        vec![ValueType::Unit, nullable(ValueType::Unit)],
        nullable(ValueType::Unit),
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Wrap { dst: 1, src: 0 },
            Op::Return { src: 1 },
        ],
    );
    assert_eq!(vm::execute::execute(&module).unwrap().value, Value::Unit);
}
#[test]
fn coalescing_and_logical_operators_evaluate_each_operand_once_and_lazily() {
    both(
        r#"
        func pick(log List[int],present bool) int? {log.push(1);if present{return 7;}return null;}
        func fallback(log List[int]) int {log.push(2);return 9;}
        func effect(log List[int]) bool {log.push(3);return true;}
        func main(){
            const log List[int]=[];
            assert_eq(pick(log,true)??fallback(log),7);assert_eq(log,[1]);
            assert_eq(pick(log,false)??fallback(log),9);assert_eq(log,[1,1,2]);
            assert(!(false&&effect(log)));assert(true||effect(log));assert_eq(log,[1,1,2]);
            const missing int?=null;assert(!(missing!=null&&effect(log)));assert(missing==null||effect(log));
            const present int?=7;assert(present!=null&&present+1==8&&effect(log));
            assert_eq(log,[1,1,2,3]);std.io.println(log);
        }
    "#,
    );
}
#[test]
fn if_else_while_and_rhs_narrowing_use_checked_binding_reads() {
    let module = both(
        r#"
        func inspect(value int8?) int8 {if null==value{return 4;}else{return value+1;}}
        func main(){
            assert_eq(inspect(null),int8(4));assert_eq(inspect(127),int8(-128));
            var value int8?=127;
            if value!=null&&value+1==int8(-128){
                const saved int8=value;
                {const value int16=1000;assert_eq(value+1,int16(1001));}
                assert_eq(saved,int8(127));
            }
            var total=0;const numbers=[1,2,3];var item=numbers.pop();
            while null!=item&&item>0{total+=item;item=numbers.pop();}
            assert_eq(total,6);assert(item==null);
            value=null;if value==null{value=4;}else{std.io.println(value+1);}
            assert_eq(value??0,int8(4));std.io.println(total);
        }
    "#,
    );
    assert!(
        module
            .functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::Unwrap { .. }))
    );
    both(
        r#"func main(){const value int?=7;if value!=null{
        {const value int?=null;assert(value==null);}
        const another int?=null;assert(another==null);
    }}"#,
    );
}
#[test]
fn assignments_invalidate_proofs_and_nullable_to_payload_is_not_a_cast() {
    for source in [
        "func main(){var value int?=1;const plain int=value;}",
        "func main(){var value int?=1;const plain=int(value);}",
        "func main(){var value int?=1;if value!=null{value=null;const plain int=value;}}",
        "func main(){var value int?=1;while value!=null{value=null;std.io.println(value+1);}}",
        "func main(){var value int?=1;if value!=null{{const value int?=null;const plain int=value;}}}",
        "func use(ref value int?){if value!=null{const plain int=value;}}func main(){var value int?=1;use(ref value);}",
    ] {
        assert!(yuz::compile(source).is_err(), "{source}");
    }
    for source in ["func main(){const value int?=1;const read=()=>value;std.io.println(read());}"] {
        let program = yuz::compile(source).unwrap();
        assert!(
            matches!(
                vm::lower::lower(&program, "main"),
                Err(LowerError::Unsupported(_))
            ),
            "{source}"
        );
    }
    // Ref parameters to nullable locals now use the general place ABI.
    let source = "func change(ref value int?){value=null;}func main(){var value int?=1;change(ref value);assert(value==null);std.io.println(value??0);}";
    let program = yuz::compile(source).unwrap();
    let module = vm::lower::lower(&program, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    let actual = vm::execute::execute(&module).unwrap();
    let reference = yuz::runtime::execute(&program).unwrap();
    assert_eq!(actual.stdout, reference.stdout);
    assert_eq!(actual.value.to_string(), reference.value.to_string());
    // Safe field reads through a nullable struct are now supported bytecode,
    // not a reference-only fallback.
    let program = yuz::compile(
        "struct Point{x int;}func main(){const point Point?=null;std.io.println(point?.x??1);}",
    )
    .unwrap();
    let module = vm::lower::lower(&program, "main").unwrap();
    vm::verify::verify(&module).unwrap();
    assert_eq!(vm::execute::execute(&module).unwrap().stdout, "1\n");
}
#[test]
fn collection_nullable_elements_functions_and_cached_generics_stay_in_vm() {
    both(
        r#"
        func id[T](value T) T{return value;}
        func maybe[T](value T?) T?{return value;}
        func first[T](values List[T]) T?{return values.get(0);}
        func fixed[T](values Array[T,2]) T?{return values.get(1);}
        func main(){
            const values List[int8?]=[null,127+1];const copied=values.clone();
            const view View[int8?]=values;assert_eq(view.get(1)??null,int8(-128));
            assert(first(values)==null);assert_eq(id(values),copied);
            assert_eq(maybe(7)??0,7);assert(maybe[int8](null)==null);
            const fixedValues=Array[uint64?,2]([null,18446744073709551615]);
            assert_eq(fixed(fixedValues)??null,maybe[uint64](18446744073709551615));
            const nested=maybe[int8?](127);const absent=maybe[int8?](null);
            assert_eq(nested??null,maybe[int8](127));assert(absent==null);
            const nestedList List[List[int8]?]=[null,[1,2]];
            assert_eq((nestedList.get(1)??null)??[],[int8(1),int8(2)]);
            const arrays List[Array[int8?,2]]=[Array[int8?,2]([null,1])];
            assert(arrays.get(0)!=null);std.io.println(values);std.io.println(fixedValues);
        }
    "#,
    );
}
#[test]
fn pop_and_get_preserve_old_view_data_logical_lengths_and_backing_reuse() {
    both(
        r#"
        func position(log List[int]) int{log.push(9);return 0;}
        func main(){
            const values=[1,2];const alias=values;const old=values[:];
            assert_eq(values.pop()??0,2);assert_eq(alias.len(),1);
            assert(values.get(1)==null);assert_eq(old.get(1)??0,2);
            values.push(7);assert_eq(old[1],7);values.push(8);
            values[0]=9;assert_eq(old[0],1);assert_eq(alias[0],9);
            assert_eq(values.pop()??0,8);assert_eq(values.pop()??0,7);assert_eq(values.pop()??0,9);
            assert(values.pop()==null);assert_eq(values.len(),0);assert(values.get(0)==null);
            assert_eq(old[1],7);values.push(10);assert_eq(old[0],1);
            const log List[int]=[];assert_eq(old.get(position(log))??0,1);assert_eq(log,[9]);
            assert(old.get(2)==null);assert(old.get(uint64(9223372036854775807))==null);
            assert_eq("猫😀".get(1)??'x','😀');assert("猫😀".get(2)==null);
            const array=Array[int8?,2]([null,127]);const arrayView View[int8?]=array;
            assert(array.get(0)==null);assert_eq(arrayView.get(1)??null,int8(127));
            assert(array.get(2)==null);std.io.println(old);std.io.println(values);
        }
    "#,
    );
}
#[test]
fn pop_and_get_copy_array_payloads_but_keep_reference_payloads_shared() {
    both(
        r#"func main(){
        const arrays=[Array[string,1](["original"])];const old=arrays[:];
        const fromGet=arrays.get(0)??Array[string,1](["fallback"]);
        fromGet[0]="get";const resident=arrays[0];assert_eq(resident[0],"original");
        const fromPop=arrays.pop()??Array[string,1](["fallback"]);
        fromPop[0]="pop";const oldArray=old[0];assert_eq(oldArray[0],"original");assert(arrays.get(0)==null);
        arrays.push(Array[string,1](["replacement"]));const replaced=old[0];assert_eq(replaced[0],"replacement");
        const lists=[[1]];const shared=lists.pop()??[];shared.push(2);
        const view List[int]?=shared;assert_eq(view??[],[1,2]);std.io.println(fromPop);
    }"#,
    );
}
#[test]
fn negative_get_is_an_error_for_every_reference_collection_kind() {
    for base in ["[1]", "Array[int,1]([1])", "[1][:]", "\"😀\""] {
        let source = format!("func main(){{const value={base};value.get(-1);}}");
        let program = yuz::compile(&source).unwrap();
        assert!(yuz::runtime::execute(&program).is_err());
        let module = vm::lower::lower(&program, "main").unwrap();
        let stats = MemoryStats::default();
        let error = vm::execute::execute_with_memory_stats(&module, &Options::default(), &stats)
            .unwrap_err();
        assert!(error.message.contains("negative"), "{error}");
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
}
#[test]
fn all_new_ops_reject_bad_types_and_registers_even_in_dead_code_before_effects() {
    struct Hook(usize);
    impl NativeDispatcher for Hook {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            self.0 += 1;
            Ok(None)
        }
    }
    let mut original = raw(
        vec![ValueType::Unit],
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Call {
                dst: 0,
                function: 1,
                args: vec![],
            },
            Op::Return { src: 0 },
        ],
    );
    original.functions.push(
        raw(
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
        .functions
        .remove(0),
    );
    let invalid = u32::MAX;
    let types = vec![
        ValueType::Unit,
        ValueType::Bool,
        ValueType::int(),
        ValueType::Int {
            bits: 8,
            signed: true,
        },
        nullable(ValueType::int()),
        nullable(ValueType::Int {
            bits: 8,
            signed: true,
        }),
        ValueType::List {
            element: Box::new(ValueType::int()),
        },
        ValueType::Array {
            element: Box::new(ValueType::int()),
            len: 1,
        },
        ValueType::Slice {
            element: Box::new(ValueType::int()),
        },
        ValueType::String,
        nullable(ValueType::Char),
        nullable(nullable(ValueType::int())),
    ];
    let bad_ops = vec![
        Op::Constant {
            dst: 2,
            value: Constant::Null,
        },
        Op::Constant {
            dst: 4,
            value: Constant::Int(1),
        },
        Op::Constant {
            dst: invalid,
            value: Constant::Null,
        },
        Op::Wrap { dst: 2, src: 2 },
        Op::Wrap { dst: 4, src: 3 },
        Op::Wrap {
            dst: invalid,
            src: 2,
        },
        Op::Wrap {
            dst: 4,
            src: invalid,
        },
        Op::Unwrap { dst: 2, src: 2 },
        Op::Unwrap { dst: 3, src: 4 },
        Op::Unwrap {
            dst: invalid,
            src: 4,
        },
        Op::Unwrap {
            dst: 2,
            src: invalid,
        },
        Op::UnwrapAlias { dst: 2, src: 4 },
        Op::UnwrapAlias { dst: 6, src: 6 },
        Op::UnwrapAlias {
            dst: invalid,
            src: 4,
        },
        Op::UnwrapAlias {
            dst: 6,
            src: invalid,
        },
        Op::IsNull { dst: 1, src: 2 },
        Op::IsNull { dst: 2, src: 4 },
        Op::IsNull {
            dst: invalid,
            src: 4,
        },
        Op::IsNull {
            dst: 1,
            src: invalid,
        },
        Op::Pop { dst: 4, base: 7 },
        Op::Pop { dst: 5, base: 6 },
        Op::Pop {
            dst: invalid,
            base: 6,
        },
        Op::Pop {
            dst: 4,
            base: invalid,
        },
        Op::Get {
            dst: 4,
            base: 2,
            index: 2,
        },
        Op::Get {
            dst: 5,
            base: 6,
            index: 2,
        },
        Op::Get {
            dst: 4,
            base: 6,
            index: 1,
        },
        Op::Get {
            dst: invalid,
            base: 6,
            index: 2,
        },
        Op::Get {
            dst: 4,
            base: invalid,
            index: 2,
        },
        Op::Get {
            dst: 4,
            base: 6,
            index: invalid,
        },
        Op::Get {
            dst: 4,
            base: 9,
            index: 2,
        },
        Op::Alias { dst: 2, src: 2 },
        Op::Alias { dst: 7, src: 6 },
        Op::Alias {
            dst: invalid,
            src: 6,
        },
        Op::Alias {
            dst: 6,
            src: invalid,
        },
        Op::Cast { dst: 2, src: 4 },
        Op::Copy { dst: 4, src: 2 },
        Op::Binary {
            dst: 4,
            op: BinaryOp::Add,
            left: 4,
            right: 4,
        },
    ];
    for op in bad_ops {
        for dead in [false, true] {
            let mut module = original.clone();
            let function = &mut module.functions[module.entry as usize];
            function.registers = types.clone();
            let instruction = ins(op.clone());
            if dead {
                function.code.push(instruction);
            } else {
                function.code.insert(0, instruction);
            }
            let error = vm::verify::verify(&module).unwrap_err();
            assert_eq!(error.span, Span::new(10, 20), "{op:?}");
            let mut hook = Hook(0);
            assert_eq!(
                vm::execute::execute_with_native(&module, &Options::default(), &mut hook)
                    .unwrap_err(),
                error
            );
            assert_eq!(hook.0, 0);
        }
    }
}
#[test]
fn new_ops_participate_in_must_initialize_and_checked_unwrap_traps() {
    let types = vec![
        ValueType::Unit,
        ValueType::int(),
        nullable(ValueType::int()),
        ValueType::Bool,
        ValueType::List {
            element: Box::new(ValueType::int()),
        },
        nullable(ValueType::List {
            element: Box::new(ValueType::int()),
        }),
    ];
    for op in [
        Op::Wrap { dst: 2, src: 1 },
        Op::Unwrap { dst: 1, src: 2 },
        Op::IsNull { dst: 3, src: 2 },
        Op::Pop { dst: 2, base: 4 },
        Op::Get {
            dst: 2,
            base: 4,
            index: 1,
        },
        Op::Alias { dst: 4, src: 4 },
    ] {
        let module = raw(
            types.clone(),
            ValueType::Unit,
            vec![
                op,
                Op::Constant {
                    dst: 0,
                    value: Constant::Unit,
                },
                Op::Return { src: 0 },
            ],
        );
        assert!(
            vm::verify::verify(&module)
                .unwrap_err()
                .message
                .contains("before initialization")
        );
    }
    let module = raw(
        types,
        ValueType::int(),
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Null,
            },
            Op::Unwrap { dst: 1, src: 2 },
            Op::Return { src: 1 },
        ],
    );
    vm::verify::verify(&module).unwrap();
    let error = vm::execute::execute(&module).unwrap_err();
    assert!(error.message.contains("checked unwrap of null"));
    assert_eq!(error.span, Span::new(10, 20));
}
#[test]
fn nullable_type_depth_and_size_are_verified_inside_every_container() {
    for outer in [0, 1, 2, 3] {
        let mut ty = ValueType::int();
        for _ in 0..17 {
            ty = nullable(ty);
        }
        ty = match outer {
            0 => ty,
            1 => ValueType::List {
                element: Box::new(ty),
            },
            2 => ValueType::Array {
                element: Box::new(ty),
                len: 1,
            },
            _ => ValueType::Slice {
                element: Box::new(ty),
            },
        };
        let module = raw(
            vec![ty.clone()],
            ty,
            vec![
                Op::Constant {
                    dst: 0,
                    value: Constant::Null,
                },
                Op::Return { src: 0 },
            ],
        );
        assert!(
            vm::verify::verify(&module)
                .unwrap_err()
                .message
                .contains("nesting")
        );
    }
    let too_large = nullable(ValueType::Array {
        element: Box::new(nullable(ValueType::Array {
            element: Box::new(ValueType::int()),
            len: 2048,
        })),
        len: 2048,
    });
    let module = raw(
        vec![too_large.clone()],
        too_large,
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Null,
            },
            Op::Return { src: 0 },
        ],
    );
    // Nullable null allocates no array backing; a large but addressable type
    // must not be rejected by the removed one-million-element quota.
    vm::verify::verify(&module).unwrap();
    assert_eq!(vm::execute::execute(&module).unwrap().value, Value::Null);
}
#[test]
fn nullable_ops_and_types_are_declined_by_native_scalar_emission() {
    let module = both(
        "func scalar(x int) int{return std.math.abs(x)+1;}func optional(x int) int?{return x;}func main(){assert_eq(optional(scalar(-1))??0,2);}",
    );
    let eligible = yuz::jit::emit::eligible_functions(&module).unwrap();
    let scalar = module
        .functions
        .iter()
        .position(|f| f.name == "scalar")
        .unwrap() as u32;
    assert_eq!(eligible, vec![scalar]);
    let emitted = yuz::jit::emit::emit(&module).unwrap();
    assert_eq!(emitted.functions, vec![scalar]);
    let roundtrip: Module = serde_json::from_str(&serde_json::to_string(&module).unwrap()).unwrap();
    assert_eq!(roundtrip, module);
    vm::verify::verify(&roundtrip).unwrap();
}

#[test]
fn checker_rejects_collection_method_ref_typeargs_arity_and_wrong_indices() {
    for base in ["[1]", "Array[int,1]([1])", "[1][:]", "\"😀\""] {
        for call in [
            "get(ref index)",
            "get[int](0)",
            "get(true)",
            "get(1.5)",
            "get()",
            "get(0,1)",
        ] {
            let source = format!("func main(){{const values={base};var index=0;values.{call};}}");
            let error = yuz::compile(&source).unwrap_err();
            if call == "get(ref index)" {
                assert!(error.message.contains("ref"), "{source}: {error}");
            }
        }
    }
    for call in ["pop(ref index)", "pop[int]()", "pop(0)"] {
        let source = format!("func main(){{const values=[1];var index=0;values.{call};}}");
        assert!(yuz::compile(&source).is_err(), "{source}");
    }
    for base in ["Array[int,1]([1])", "[1][:]", "\"😀\""] {
        let source = format!("func main(){{const values={base};values.pop();}}");
        assert!(yuz::compile(&source).is_err(), "{source}");
    }
}
#[test]
fn high_uint64_get_is_nonnegative_and_out_of_bounds_indices_are_not_negative() {
    for base in ["[1]", "Array[int,1]([1])", "[1][:]", "\"😀\""] {
        for high in ["9223372036854775808", "18446744073709551615"] {
            both(&format!(
                "func main(){{const values={base};const index uint64={high};assert(values.get(index)==null);}}"
            ));
            let source = format!(
                "func main(){{const values={base};const index uint64={high};values[index];}}"
            );
            let program = yuz::compile(&source).unwrap();
            let reference = yuz::runtime::execute(&program).unwrap_err();
            assert!(reference.message.contains("bounds"), "{reference}");
            assert!(!reference.message.contains("nonnegative"));
            let module = vm::lower::lower(&program, "main").unwrap();
            let error = vm::execute::execute(&module).unwrap_err();
            assert!(error.message.contains("bounds"), "{error}");
            assert!(!error.message.contains("negative"));
        }
    }
}
#[test]
fn receiver_and_read_snapshots_precede_argument_and_later_operand_effects() {
    both(
        r#"
        func overwrite(values View[int],log List[int]) int{values[0]=9;log.push(1);return 0;}
        func popIndex(values List[int]) int{values.pop();return 0;}
        func main(){
            const values=Array[int,1]([1]);const view=values[:];const log List[int]=[];
            assert_eq(values.get(overwrite(view,log))??0,9);assert_eq(log,[1]);
            const list=[1,2];const snapshot=list.get(0);
            assert_eq(list.get(popIndex(list))??0,1);list[0]=7;assert_eq(snapshot??0,1);
            const payload Array[int,1]?=values;const independent=payload??Array[int,1]([0]);
            independent[0]=3;assert_eq(values[0],9);
            const shared List[int]?=list;const alias=shared??[];alias[0]=8;assert_eq(list[0],8);
        }
    "#,
    );
}

#[test]
fn shadowing_does_not_leave_a_stale_outer_proof_in_nullable_contexts() {
    both(
        "func main(){const value int?=7;if value!=null{{const value int?=null;assert(value==null);}assert_eq(value??0,7);}}",
    );
}
#[test]
fn generic_nullable_context_can_come_from_later_arguments_without_effect_reordering() {
    both(
        r#"func choose[T](missing T?, value T) T?{return missing??value;}
        func main(){const value int8=127;assert_eq(choose(null,value)??0,int8(127));
        assert_eq(choose(null,Array[int,1]([7]))??Array[int,1]([0]),Array[int,1]([7]));}
    "#,
    );
}

#[test]
fn get_and_index_integer_widths_keep_unsigned_magnitudes_and_signed_boundaries() {
    for (ty, max, signed) in [
        ("int8", "127", true),
        ("int16", "32767", true),
        ("int32", "2147483647", true),
        ("int64", "9223372036854775807", true),
        ("uint8", "255", false),
        ("uint16", "65535", false),
        ("uint32", "4294967295", false),
        ("uint64", "18446744073709551615", false),
    ] {
        for (base, last) in [
            ("[1,2]", "2"),
            ("Array[int,2]([1,2])", "2"),
            ("[1,2][:]", "2"),
            ("\"猫😀\"", "'😀'"),
        ] {
            both(&format!(
                "func main(){{const values={base};const zero {ty}=0;const one {ty}=1;const length {ty}=2;const maximum {ty}={max};assert_eq(values.get(one)??{last},{last});assert_eq(values[one],{last});assert(values.get(length)==null);assert(values.get(maximum)==null);}}"
            ));
            for boundary in ["2", max] {
                let source = format!(
                    "func main(){{const values={base};const index {ty}={boundary};values[index];}}"
                );
                let program = yuz::compile(&source).unwrap();
                let reference = yuz::runtime::execute(&program).unwrap_err();
                assert!(reference.message.contains("bounds"), "{ty}: {reference}");
                let module = vm::lower::lower(&program, "main").unwrap();
                let error = vm::execute::execute(&module).unwrap_err();
                assert!(error.message.contains("bounds"), "{ty}: {error}");
            }
            if signed {
                for method in ["get(index)", "[index]"] {
                    let source = if method.starts_with('[') {
                        format!(
                            "func main(){{const values={base};const index {ty}=-1;values{method};}}"
                        )
                    } else {
                        format!(
                            "func main(){{const values={base};const index {ty}=-1;values.{method};}}"
                        )
                    };
                    let program = yuz::compile(&source).unwrap();
                    assert!(
                        yuz::runtime::execute(&program)
                            .unwrap_err()
                            .message
                            .contains("nonnegative")
                    );
                    let module = vm::lower::lower(&program, "main").unwrap();
                    assert!(
                        vm::execute::execute(&module)
                            .unwrap_err()
                            .message
                            .contains("negative")
                    );
                }
            }
        }
    }
}

#[test]
fn nullable_array_receivers_borrow_checked_backing_but_values_copy() {
    both(
        r#"func change(values View[int]) int{values[0]=11;return 0;}
        func copied(value Array[int,1]) Array[int,1]{value[0]=4;return value;}
        func main(){
            var array Array[int,1]?=Array[int,1]([1]);
            if array!=null{
                array[0]=9;assert_eq(array[0],9);
                const view View[int]=array;view[0]=10;assert_eq(array[0],10);
                assert_eq(array.get(change(view))??0,11);assert_eq(array[0],11);
                const snapshot=array;snapshot[0]=3;assert_eq(array[0],11);
                const returned=copied(array);assert_eq(returned[0],4);assert_eq(array[0],11);
            }
            assert_eq(array??Array[int,1]([0]),Array[int,1]([11]));
            const extracted=array??Array[int,1]([0]);extracted[0]=8;
            assert_eq(array??Array[int,1]([0]),Array[int,1]([11]));
        }"#,
    );
}

#[test]
fn borrowed_unwrap_is_typed_initialized_checked_and_never_an_unchecked_cast() {
    let array = ValueType::Array {
        element: Box::new(ValueType::int()),
        len: 1,
    };
    let types = vec![
        ValueType::Unit,
        array.clone(),
        nullable(array),
        nullable(ValueType::int()),
        ValueType::int(),
    ];
    for op in [
        Op::UnwrapAlias { dst: 0, src: 2 },
        Op::UnwrapAlias { dst: 1, src: 1 },
        Op::UnwrapAlias { dst: 4, src: 3 },
        Op::UnwrapAlias {
            dst: u32::MAX,
            src: 2,
        },
        Op::UnwrapAlias {
            dst: 1,
            src: u32::MAX,
        },
    ] {
        let module = raw(
            types.clone(),
            ValueType::Unit,
            vec![
                Op::Constant {
                    dst: 0,
                    value: Constant::Unit,
                },
                Op::Return { src: 0 },
                op,
            ],
        );
        assert!(vm::verify::verify(&module).is_err());
        assert!(vm::execute::execute(&module).is_err());
    }
    let module = raw(
        types.clone(),
        ValueType::Unit,
        vec![
            Op::UnwrapAlias { dst: 1, src: 2 },
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Return { src: 0 },
        ],
    );
    assert!(
        vm::verify::verify(&module)
            .unwrap_err()
            .message
            .contains("before initialization")
    );
    let module = raw(
        types,
        ValueType::Unit,
        vec![
            Op::Constant {
                dst: 2,
                value: Constant::Null,
            },
            Op::UnwrapAlias { dst: 1, src: 2 },
            Op::Constant {
                dst: 0,
                value: Constant::Unit,
            },
            Op::Return { src: 0 },
        ],
    );
    vm::verify::verify(&module).unwrap();
    let stats = MemoryStats::default();
    assert!(
        vm::execute::execute_with_memory_stats(&module, &Options::default(), &stats)
            .unwrap_err()
            .message
            .contains("checked borrowed unwrap of null")
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
