mod support;
use std::{
    collections::BTreeMap,
    rc::{Rc, Weak},
};
use yuz::{
    ast::{Diagnostic, Span},
    vm::{
        execute::{self, HeapString, MemoryStats, NativeDispatcher, Options, Value},
        ir::*,
        lifetime, lower, verify,
    },
};
const UNMATCHED: &str = "non-exhaustive match: no arm matched";
fn checked(source: &str) -> (yuz::ast::Program, Module) {
    let p = yuz::compile(source).unwrap_or_else(|e| panic!("{source}\n{e}"));
    let m = lower::lower(&p, "main").unwrap_or_else(|e| panic!("{source}\n{e}"));
    verify::verify(&m).unwrap();
    (p, m)
}
fn diff(source: &str, stdout: &str) -> Module {
    let (p, m) = checked(source);
    let reference = yuz::runtime::execute(&p).unwrap();
    let vm = execute::execute(&m).unwrap();
    assert_eq!(vm.stdout, reference.stdout, "{source}");
    assert_eq!(vm.stdout, stdout, "{source}");
    assert_eq!(
        vm.value.to_string(),
        reference.value.to_string(),
        "{source}"
    );
    m
}
fn instruction(op: Op) -> Instruction {
    Instruction {
        op,
        span: Span::new(10, 20),
    }
}
fn raw(registers: Vec<ValueType>, code: Vec<Op>) -> Module {
    Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "main".into(),
            params: vec![],
            return_type: ValueType::Unit,
            registers,
            code: code.into_iter().map(instruction).collect(),
            preserve: vec![],
            span: Span::default(),
        }],
        layouts: Vec::new(),
    }
}
#[derive(Default)]
struct Calls(Vec<String>);
impl NativeDispatcher for Calls {
    fn call(
        &mut self,
        m: &Module,
        id: FunctionId,
        _: &[Value],
        _: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        self.0.push(m.functions[id as usize].name.clone());
        Ok(None)
    }
}
#[test]
fn ordered_first_match_default_in_middle_and_no_fallthrough() {
    let m = diff(
        r#"
        func choose(x int) int {
            var n=0;
            switch x {case 1:n=10;case 1:n=99;default:n=20;case 2:n=30;}
            return n;
        }
        func main(){std.io.println(choose(1));std.io.println(choose(2));std.io.println(choose(3));}
    "#,
        "10\n20\n20\n",
    );
    assert!(
        !m.functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::Trap { .. }))
    );
}
#[test]
fn unicode_string_cases_and_duplicate_priority() {
    diff(
        r#"
        func choose(s string){switch s{case "猫😀":std.io.println(1);case "猫😀":std.io.println(99);case "":std.io.println(2);default:std.io.println(3);}}
        func main(){choose("猫😀");choose("");choose("other");}
    "#,
        "1\n2\n3\n",
    );
}
#[test]
fn bool_exhaustiveness_closes_the_chain_without_trap() {
    let m = diff(
        r#"
        func choose(b bool) int{switch b{case true:return 1;case true:return 99;case false:return 2;}}
        func reverse(b bool) int{switch b{case false:return 3;case true:return 4;}}
        func main(){std.io.println(choose(true));std.io.println(choose(false));std.io.println(reverse(true));std.io.println(reverse(false));}
    "#,
        "1\n2\n4\n3\n",
    );
    assert!(
        !m.functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::Trap { .. }))
    );
}
#[test]
fn scrutinee_evaluates_once_after_multiple_failed_cases() {
    let m = diff(
        r#"
        func next(counter List[int]) int{counter[0]+=1;std.io.println("eval");return counter[0];}
        func main(){const counter=[0];switch next(counter){case -1:std.io.println(99);case 0:std.io.println(98);case 1:std.io.println(1);default:std.io.println(97);}std.io.println(counter[0]);}
    "#,
        "eval\n1\n1\n",
    );
    let mut calls = Calls::default();
    execute::execute_with_native(&m, &Options::default(), &mut calls).unwrap();
    // List indexing now lowers through managed place ABI, so the function is
    // never offered to the scalar native dispatcher; stdout above still proves
    // the scrutinee executed exactly once.
    assert!(calls.0.is_empty());
}
#[test]
fn bindings_shadow_only_the_arm_and_capture_value_snapshot() {
    diff(
        r#"
        func main(){var source=7;const bound=99;
            switch source{case bound:source=8;switch bound{case bound:std.io.println(bound);}std.io.println(bound);}
            std.io.println(bound);std.io.println(source);
            switch 1{case bound:std.io.println(bound);}std.io.println(bound);
        }
    "#,
        "7\n7\n99\n8\n1\n99\n",
    );
}
#[test]
fn arrays_keep_byvalue_semantics_in_scrutinee_and_binding() {
    diff(
        r#"
        func main(){var original=Array[int,2]([1,2]);
            switch original{case snapshot:original[0]=9;std.io.println(snapshot[0]);std.io.println(snapshot[1]);}
            std.io.println(original[0]);switch original{default:std.io.println(original[1]);}
        }
    "#,
        "1\n2\n9\n2\n",
    );
}
#[test]
fn wildcard_and_binding_cover_existing_non_enum_vm_types() {
    diff(
        r#"
        func unit(){}
        func main(){
            switch unit(){case _:std.io.println("unit");}
            switch float32(1.5){case f:std.io.println(f);}
            switch '猫'{case c:std.io.println(c);}
            const values=[1,2];switch values{case alias:values[0]=3;std.io.println(alias[0]);}
            const view=values[:];switch view{case slice:values[1]=4;std.io.println(slice[1]);}
            switch values{default:std.io.println("list");}switch view{case _:std.io.println("view");}
        }
    "#,
        "unit\n1.5\n猫\n3\n4\nlist\nview\n",
    );
}
#[test]
fn signed_patterns_never_narrow_before_comparison() {
    for (ty, value, alias) in [
        ("int8", 127i64, 255i64),
        ("int8", -128, 128),
        ("int8", 0, 256),
        ("int8", 127, -129),
        ("int16", -1, 65535),
        ("int16", -32768, 32768),
        ("int32", -1, 4294967295),
        ("int32", -2147483648, 2147483648),
        ("int64", i64::MIN, i64::MAX),
        ("int64", i64::MAX, i64::MIN),
    ] {
        diff(
            &format!(
                r#"func main(){{const value={ty}({value});switch value{{case {alias}:std.io.println("alias");case {value}:std.io.println("equal");default:std.io.println("wrong");}}}}"#
            ),
            "equal\n",
        );
    }
}
#[test]
fn unsigned_patterns_reject_negative_and_out_of_range_aliases() {
    for (ty, value, alias) in [
        ("uint8", 255i64, -1i64),
        ("uint8", 0, 256),
        ("uint8", 1, 257),
        ("uint8", 128, -128),
        ("uint16", 65535, -1),
        ("uint16", 0, 65536),
        ("uint32", 4294967295, -1),
        ("uint32", 0, 4294967296),
        ("uint64", 0, -1),
        ("uint64", i64::MAX, i64::MIN),
    ] {
        diff(
            &format!(
                r#"func main(){{const value={ty}({value});switch value{{case {alias}:std.io.println("alias");case {value}:std.io.println("equal");default:std.io.println("wrong");}}}}"#
            ),
            "equal\n",
        );
    }
}
#[test]
fn uint64_high_bit_is_not_a_signed_pattern_in_reference_or_vm() {
    diff(
        r#"
        func choose(value uint64){switch value{case -1:std.io.println("minus-one");case -9223372036854775808:std.io.println("minimum");case 9223372036854775807:std.io.println("equal");default:std.io.println("high");}}
        func main(){choose(18446744073709551615);choose(9223372036854775808);choose(9223372036854775807);}
    "#,
        "high\nhigh\nequal\n",
    );
}
#[test]
fn partial_match_errors_preserve_message_span_and_terminal_behavior() {
    for source in [
        "func after(){}func main(){switch 2{case 1:after();}after();}",
        "func after(){}func main(){switch \"猫\"{case \"dog\":after();}after();}",
        "func after(){}func main(){switch 0{}after();}",
        "func after(){}func main(){switch int8(127){case 255:after();}after();}",
        "func after(){}func main(){const value uint64=18446744073709551615;switch value{case -1:after();}after();}",
    ] {
        let (p, m) = checked(source);
        let reference = yuz::runtime::execute(&p).unwrap_err();
        let stats = MemoryStats::default();
        let mut calls = Calls::default();
        let vm = execute::execute_with_native_and_memory_stats(
            &m,
            &Options::default(),
            &mut calls,
            &stats,
        )
        .unwrap_err();
        assert_eq!(vm.message, UNMATCHED);
        assert_eq!(reference.message.lines().next(), Some(UNMATCHED));
        assert_eq!(vm.span, reference.span);
        assert!(calls.0.is_empty(), "unmatched or subsequent call executed");
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
        let trap = m.functions[0]
            .code
            .iter()
            .find(|i| matches!(i.op, Op::Trap { .. }))
            .unwrap();
        assert_eq!(trap.span, vm.span);
    }
}
#[test]
fn matched_partial_switch_continues_without_running_later_arms() {
    diff(
        "func main(){switch 2{case 1:std.io.println(99);case 2:std.io.println(2);case 2:std.io.println(98);}std.io.println(3);}",
        "2\n3\n",
    );
}
#[test]
fn returns_terminate_selected_arm_and_keep_returned_binding() {
    diff(
        r#"
        func choose(value string) string{switch value{case "stop":return "literal";case bound:return bound;}std.io.println("unreachable");return "wrong";}
        func main() string{std.io.println(choose("stop"));switch choose("kept"){case result:return result;}}
    "#,
        "literal\n",
    );
}
#[test]
fn switch_break_continue_use_nearest_existing_loop() {
    diff(
        r#"
        func main(){var total=0;
            for i in 0..5{switch i{case 1:continue;case 4:break;case n:total+=n;}std.io.println(i);}
            std.io.println(total);var n=0;
            while n<4{n+=1;switch n{case 1:continue;case 3:break;default:std.io.println(n);}}
            loop{switch 0{default:std.io.println("loop");break;}}
        }
    "#,
        "0\n2\n3\n5\n2\nloop\n",
    );
}
#[test]
fn nested_switch_and_inner_loop_do_not_mix_scopes_or_break_targets() {
    diff(
        r#"
        func main(){for i in 0..3{switch i{case outer:
            var n=0;loop{n+=1;switch n{case 1:continue;case inner:switch inner{default:break;}}}
            std.io.println(outer);switch outer{case 1:continue;case 2:break;default:std.io.println("after");}
        }}}
    "#,
        "0\nafter\n1\n2\n",
    );
}
#[test]
fn unreachable_arm_breaks_do_not_turn_terminal_loops_into_fallthrough() {
    // The checker conservatively sees dead breaks; isolate lowering's active
    // edge accounting rather than weaken the source checker.
    for source in [
        "func main() int{loop{switch 0{default:return 7;case n:break;}}}",
        "func main() int{loop{switch 0{case 0:return 7;case 0:break;default:return 8;}}}",
        "func main() int{loop{switch uint8(255){case -1:break;default:return 7;}}}",
        "func main() int{loop{switch true{case true:return 7;case false:return 8;case true:break;}}}",
        "func main() int{loop{return 7;switch 0{case n:break;}}}",
    ] {
        let p = yuz::parser::parse(source).unwrap();
        let m = lower::lower_unchecked(&p, "main").unwrap();
        verify::verify(&m).unwrap();
        assert_eq!(execute::execute(&m).unwrap().value.as_int(), Some(7));
        assert_eq!(yuz::runtime::execute(&p).unwrap().value.as_int(), Some(7));
    }
}
#[test]
fn arm_bindings_release_on_normal_break_continue_and_return_edges() {
    let (p, m) = checked(
        r#"
        func capture(s string){}func probe(n int){}
        func keep() string{switch "returned"{case bound:capture(bound);return bound;}}
        func main() string{
            switch "normal"{case bound:capture(bound);}probe(0);
            var n=0;loop{n+=1;switch "continue"{case bound:capture(bound);if n==1{continue;}break;}}probe(1);
            for i in 0..2{switch "break"{case bound:capture(bound);break;}}probe(2);
            switch "outer"{case bound:capture(bound);loop{switch "inner"{case inner:capture(inner);break;}}probe(3);}
            probe(4);return keep();
        }
    "#,
    );
    struct Observe {
        strings: BTreeMap<String, Weak<HeapString>>,
        probes: usize,
    }
    impl Observe {
        fn alive(&self, name: &str) -> bool {
            self.strings
                .get(name)
                .is_some_and(|s| s.upgrade().is_some())
        }
    }
    impl NativeDispatcher for Observe {
        fn call(
            &mut self,
            m: &Module,
            id: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            match m.functions[id as usize].name.as_str() {
                "capture" => {
                    let Value::String(s) = &args[0] else {
                        panic!("string")
                    };
                    self.strings.insert(s.to_string(), Rc::downgrade(s));
                }
                "probe" => {
                    let n = args[0].as_int().unwrap();
                    for name in ["normal", "continue", "break", "inner"] {
                        assert!(!self.alive(name), "retained {name} at {n}");
                    }
                    assert_eq!(self.alive("outer"), n == 3);
                    self.probes += 1;
                }
                "keep" => return Ok(None),
                name => panic!("unexpected {name}"),
            }
            Ok(Some(Value::Unit))
        }
    }
    let stats = MemoryStats::default();
    let mut observer = Observe {
        strings: BTreeMap::new(),
        probes: 0,
    };
    let result = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut observer,
        &stats,
    )
    .unwrap();
    assert_eq!(
        result.value.to_string(),
        yuz::runtime::execute(&p).unwrap().value.to_string()
    );
    assert_eq!(observer.probes, 5);
    assert!(observer.alive("returned"));
    assert_eq!(stats.live_allocations(), 1);
    let last_owner = result.value.clone();
    drop(result);
    assert!(observer.alive("returned"));
    drop(last_owner);
    assert!(!observer.alive("returned"));
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn native_diagnostics_clean_up_live_switch_and_arm_owners_without_replay() {
    let (_, m) = checked(
        r#"func checkpoint(stage int){}func main(){checkpoint(0);const list=["kept"];checkpoint(1);switch "arm"{case bound:for i in 0..3{checkpoint(2);list[0]=bound;checkpoint(3);}}checkpoint(4);}"#,
    );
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
                    "checkpoint failure",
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
    for stage in 0..5 {
        let stats = MemoryStats::default();
        let mut native = FailAt {
            stage,
            calls: vec![],
            vm_entries: 0,
        };
        let error = execute::execute_with_native_and_memory_stats(
            &m,
            &Options::default(),
            &mut native,
            &stats,
        )
        .unwrap_err();
        assert_eq!(error.message, "checkpoint failure");
        assert_eq!(native.calls.last(), Some(&stage));
        assert_eq!(native.calls.iter().filter(|&&n| n == stage).count(), 1);
        assert_eq!(native.vm_entries, 0, "native error must not replay in VM");
        assert_eq!(
            (stats.live_bytes(), stats.live_allocations()),
            (0, 0),
            "stage {stage}"
        );
        if stage > 0 {
            assert!(stats.peak_live_bytes() > 0);
        }
    }
}
#[test]
fn trap_is_counted_register_free_terminal_and_roundtrips() {
    let m = raw(
        vec![],
        vec![Op::Trap {
            message: "terminal 猫".into(),
        }],
    );
    verify::verify(&m).unwrap();
    let json = serde_json::to_vec(&m).unwrap();
    let decoded: Module = serde_json::from_slice(&json).unwrap();
    assert_eq!(m, decoded);
    assert_eq!(
        execute::execute(&decoded).unwrap_err(),
        Diagnostic::new("terminal 猫", Span::new(10, 20))
    );
    let options = Options {
        call_depth_limit: Some(0),
        ..Default::default()
    };
    assert!(
        execute::execute_with_options(&decoded, &options)
            .unwrap_err()
            .message
            .contains("call depth")
    );
}
#[test]
fn malformed_trap_spans_and_aggregate_text_are_verified_before_calls() {
    let (_, base) = checked("func before(){}func main(){before();switch 2{case 1:}before();}");
    let trap = base.functions[0]
        .code
        .iter()
        .position(|i| matches!(i.op, Op::Trap { .. }))
        .unwrap();
    for (op, span, needle) in [(
        Op::Trap {
            message: UNMATCHED.into(),
        },
        Span::new(20, 10),
        "invalid instruction span",
    )] {
        let mut m = base.clone();
        m.functions[0].code[trap] = Instruction { op, span };
        let stats = MemoryStats::default();
        let mut calls = Calls::default();
        let error = execute::execute_with_native_and_memory_stats(
            &m,
            &Options::default(),
            &mut calls,
            &stats,
        )
        .unwrap_err();
        assert!(error.message.contains(needle), "{error}");
        assert!(calls.0.is_empty());
        assert_eq!(stats.peak_live_bytes(), 0);
    }
    let mut m = raw(
        vec![],
        vec![
            Op::Trap {
                message: "a".repeat(8 * 1024 * 1024),
            },
            Op::Trap {
                message: "b".repeat(8 * 1024 * 1024),
            },
        ],
    );
    // Diagnostic/module text is not constrained by the old string quota.
    verify::verify(&m).unwrap();
    m.functions[0].name.clear();
    verify::verify(&m).unwrap();
}
#[test]
fn trap_cfg_has_no_successor_but_dead_code_is_structurally_checked() {
    let mut m = raw(
        vec![ValueType::Unit],
        vec![
            Op::Trap {
                message: UNMATCHED.into(),
            },
            Op::Return { src: 0 },
        ],
    );
    verify::verify(&m).unwrap(); // Uninitialized unreachable Return is legal.
    m.functions[0].code[1].op = Op::Return { src: 1 };
    assert!(
        verify::verify(&m)
            .unwrap_err()
            .message
            .contains("out of bounds")
    );
    let m = raw(
        vec![ValueType::Bool, ValueType::Unit],
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::Bool(false),
            },
            Op::Branch {
                condition: 0,
                if_true: 2,
                if_false: 3,
            },
            Op::Trap {
                message: UNMATCHED.into(),
            },
            Op::Constant {
                dst: 1,
                value: Constant::Unit,
            },
            Op::Return { src: 1 },
        ],
    );
    verify::verify(&m).unwrap();
    execute::execute(&m).unwrap();
}
#[test]
fn lifetime_treats_trap_as_terminal_and_is_idempotent() {
    let mut m = raw(
        vec![ValueType::String, ValueType::Unit],
        vec![
            Op::Constant {
                dst: 0,
                value: Constant::String("temporary".into()),
            },
            Op::Trap {
                message: UNMATCHED.into(),
            },
            Op::Copy { dst: 0, src: 0 },
            Op::Return { src: 1 },
        ],
    );
    lifetime::optimize(&mut m).unwrap();
    let trap = m.functions[0]
        .code
        .iter()
        .position(|i| matches!(i.op, Op::Trap { .. }))
        .unwrap();
    assert!(matches!(
        m.functions[0].code[trap - 1].op,
        Op::Drop { src: 0 }
    ));
    assert!(matches!(m.functions[0].code[trap + 1].op, Op::Copy { .. }));
    let once = m.clone();
    lifetime::optimize(&mut m).unwrap();
    assert_eq!(m, once);
    let stats = MemoryStats::default();
    assert_eq!(
        execute::execute_with_memory_stats(&m, &Options::default(), &stats)
            .unwrap_err()
            .message,
        UNMATCHED
    );
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn enum_switch_uses_verified_vm_without_reference_fallback() {
    let module = diff(
        "enum State{idle;run(int);}func choose(s State) int{switch s{case State.idle:return 0;case State.run(n):return n;}}func main() int{return choose(State.run(7));}",
        "",
    );
    assert_eq!(execute::execute(&module).unwrap().value.as_int(), Some(7));
    assert!(
        module
            .functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::EnumTag { .. }))
    );
    diff(
        "enum State{idle;}func main(){switch State.idle{default:}}",
        "",
    );
}

#[test]
fn cases_have_independent_scopes_and_bindings_do_not_escape() {
    diff(
        "func choose(x int){switch x{case 0:const local=1;std.io.println(local);default:const local=2;std.io.println(local);}}func main(){choose(0);choose(1);}",
        "1\n2\n",
    );
    for source in [
        "func main(){switch 1{case bound:}std.io.println(bound);}",
        "func main(){switch 1{case 1:const local=1;default:std.io.println(local);}}",
    ] {
        assert!(yuz::compile(source).is_err(), "{source}");
    }
}
#[test]
fn heap_budget_errors_clean_up_live_switch_arm_and_partial_work() {
    let (_, m) = checked(
        r#"func main(){switch "arm"{case bound:var text=bound;const held List[string]=[];for i in 0..21{text=text+text;}for i in 0..32{held.push(text+"x");}}}"#,
    );
    let stats = MemoryStats::default();
    let error =
        execute::execute_with_memory_stats(&m, &support::bounded_options(), &stats).unwrap_err();
    assert!(
        error
            .message
            .contains("live heap allocation exceeds configured limit 67108864"),
        "{error}"
    );
    assert!(stats.peak_live_bytes() > 16 * 1024 * 1024);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}

#[test]
fn binding_in_middle_wins_and_empty_selected_arm_does_not_fallthrough() {
    let m = diff(
        "func main(){switch 2{case 1:std.io.println(99);case value:std.io.println(value);case 2:std.io.println(98);}switch 1{case 1:case 2:std.io.println(97);default:std.io.println(96);}std.io.println(3);}",
        "2\n3\n",
    );
    assert!(
        !m.functions
            .iter()
            .flat_map(|f| &f.code)
            .any(|i| matches!(i.op, Op::Trap { .. }))
    );
}
#[test]
fn partial_error_in_callee_does_not_execute_caller_after_trap() {
    let (p, m) =
        checked("func after(){}func fail(){switch 2{case 1:after();}}func main(){fail();after();}");
    assert_eq!(
        yuz::runtime::execute(&p)
            .unwrap_err()
            .message
            .lines()
            .next(),
        Some(UNMATCHED)
    );
    let mut calls = Calls::default();
    let stats = MemoryStats::default();
    assert_eq!(
        execute::execute_with_native_and_memory_stats(&m, &Options::default(), &mut calls, &stats)
            .unwrap_err()
            .message,
        UNMATCHED
    );
    assert_eq!(calls.0, ["fail"]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
