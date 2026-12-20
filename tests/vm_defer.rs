mod support;
use yuz::ast::Diagnostic;
use yuz::vm::{
    execute::{self, MemoryStats, NativeDispatcher, Options, Value},
    ir::*,
    lifetime, lower, verify,
};
fn module(source: &str) -> Module {
    let p = yuz::compile(source).unwrap_or_else(|d| panic!("{d}\n{source}"));
    let m = lower::lower(&p, "main").unwrap_or_else(|d| panic!("{d}\n{source}"));
    verify::verify(&m).unwrap();
    m
}
fn parity(source: &str, expected: &str) {
    let m = module(source);
    assert_eq!(execute::execute(&m).unwrap().stdout, expected);
    assert_eq!(
        yuz::runtime::execute(&yuz::compile(source).unwrap())
            .unwrap()
            .stdout,
        expected
    );
    let mut twice = m.clone();
    lifetime::optimize(&mut twice).unwrap();
    assert_eq!(m, twice);
}
#[test]
fn lifo_only_reached_registrations_execute() {
    parity(
        r#"func f(n int) throws{defer{std.io.print("a");}if n==0{return;}defer{std.io.print("b");}
        if n==1{throw Error("x");}defer{std.io.print("c");}}
        func main(){try{f(0);f(1);}catch e{std.io.print(e.message);}try{f(2);}catch e{}}
    "#,
        "abaxcba",
    );
}
#[test]
fn captures_read_var_late_without_inner_shadow() {
    parity(
        r#"func main(){var x="outer";defer{std.io.println(x);}var n=1;
        {defer{std.io.println(n);}n=2;{const n=9;defer{std.io.println(n);}}}
        {const x="shadow";defer{std.io.println(x);}}x="late";}
    "#,
        "9\n2\nshadow\nlate\n",
    );
}
#[test]
fn return_snapshot_scalar_array_and_shared_list() {
    parity(
        r#"func scalar() int{var n=1;defer{n=9;}return n;}
        func array() Array[int,1]{var a=Array[int,1]([1]);defer{a[0]=9;}return a;}
        func list() List[int]{const a=[1];defer{a[0]=9;}return a;}
        func main(){assert_eq(scalar(),1);std.io.println(array()[0]);std.io.println(list()[0]);}
    "#,
        "1\n9\n",
    );
}
#[test]
fn nested_calls_handlers_and_new_defers_inside_cleanup() {
    parity(
        r#"func fail() throws{defer{std.io.print("f");}throw Error("failure");}
        func main(){defer{std.io.print("z");}try{
        defer{defer{std.io.print("n");}try{fail();}catch e{std.io.print("c");}std.io.print("d");}
        defer{throw Error("cleanup");}std.io.print("b");}catch e{std.io.print(e.message);}std.io.print("a");}
    "#,
        "bfcdncleanupaz",
    );
}
#[test]
fn cleanup_throw_replaces_return_at_corresponding_try_boundary() {
    parity(
        r#"func f() int{try{defer{throw Error("cleanup");}return 1;}catch e{std.io.println(e.message);return 2;}}
        func main(){assert_eq(f(),2);}
    "#,
        "cleanup\n",
    );
}
#[test]
fn later_cleanup_failure_replaces_pending_throw_without_skipping_others() {
    parity(
        r#"func main(){try{defer{std.io.print("1");throw Error("last");}
        defer{std.io.print("2");throw Error("middle");}defer{std.io.print("3");}throw Error("original");
        }catch e{std.io.println(e.message());}}
    "#,
        "321last\n",
    );
}
#[test]
fn break_continue_for_while_loop_switch_cleanup_before_target() {
    parity(
        r#"func main(){for i in 0..3{defer{std.io.print(i);}if i==0{continue;}if i==1{break;}std.io.print(9);}
        var n=0;while n<3{n+=1;defer{std.io.print(n);}if n==1{continue;}break;}
        loop{defer{std.io.print("o");}loop{defer{std.io.print("i");}break;}break;}
        for i in [1,2]{defer{std.io.print("f");}switch i{case 1:defer{std.io.print("c");}continue;default:defer{std.io.print("b");}break;}}}
    "#,
        "0112iocfbf",
    );
}
#[test]
fn multi_level_recursive_vm_unwind() {
    parity(
        r#"func f(n int) int throws{defer{std.io.print(n);}if n==0{throw Error("x");}return try f(n-1);}
        func main(){try{f(5);}catch e{std.io.println(e.message);}}
    "#,
        "012345x\n",
    );
}
#[derive(Default)]
struct Observe {
    calls: Vec<i64>,
    steps_per_call: u64,
}
impl NativeDispatcher for Observe {
    fn call(
        &mut self,
        m: &Module,
        f: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        assert_eq!(*executed_steps, 0);
        if m.functions[f as usize].name == "observe" {
            *executed_steps = self.steps_per_call;
            self.calls.push(args[0].as_int().unwrap());
            Ok(Some(Value::Unit))
        } else {
            Ok(None)
        }
    }
}
#[test]
fn cleanup_finite_loops_and_saturated_steps_keep_captured_owners_alive() {
    let m = module(
        r#"func observe(x int){}func main(){const owned="owner";defer{observe(1);assert_eq(owned,"owner");}observe(0);}"#,
    );
    for steps_per_call in [0, u64::MAX] {
        let stats = MemoryStats::default();
        let mut observer = Observe {
            steps_per_call,
            ..Default::default()
        };
        let full = execute::execute_with_native_and_memory_stats(
            &m,
            &Options::default(),
            &mut observer,
            &stats,
        )
        .unwrap();
        assert_eq!(observer.calls, vec![0, 1]);
        assert!(full.steps > 0);
        if steps_per_call == u64::MAX {
            assert_eq!(full.steps, u64::MAX);
        }
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
        assert!(stats.peak_live_bytes() > 0);
    }
    let finite = module(
        r#"func observe(x int){}func main(){const owned="owner";defer{for i in 0..256{assert_eq(owned,"owner");observe(i);}}observe(-1);}"#,
    );
    for steps_per_call in [0, u64::MAX] {
        let stats = MemoryStats::default();
        let mut observer = Observe {
            steps_per_call,
            ..Default::default()
        };
        let full = execute::execute_with_native_and_memory_stats(
            &finite,
            &Options::default(),
            &mut observer,
            &stats,
        )
        .unwrap();
        assert_eq!(observer.calls, (-1..256).collect::<Vec<_>>());
        if steps_per_call == u64::MAX {
            assert_eq!(full.steps, u64::MAX);
        }
        assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
    }
}
#[test]
fn diagnostic_in_finite_cleanup_still_drains_other_defers_and_owners() {
    let m = module(
        r#"func observe(x int){}func main(){const owned="owner";defer{observe(2);assert_eq(owned,"owner");}defer{for i in 0..256{assert_eq(owned,"owner");}assert(false);}observe(0);}"#,
    );
    let stats = MemoryStats::default();
    let mut observer = Observe::default();
    let error = execute::execute_with_native_and_memory_stats(
        &m,
        &Options::default(),
        &mut observer,
        &stats,
    )
    .unwrap_err();
    assert!(error.message.contains("assert"), "{error}");
    assert_eq!(observer.calls, vec![0, 2]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn call_depth_failure_runs_cleanup_and_releases_every_owner() {
    let m = module(
        "func observe(x int){}func recurse(n int){const owned=\"owner\";defer{observe(n);assert_eq(owned,\"owner\");}recurse(n+1);}func main(){recurse(0);}",
    );
    let stats = MemoryStats::default();
    let mut observer = Observe::default();
    let error = execute::execute_with_native_and_memory_stats(
        &m,
        &Options {
            call_depth_limit: Some(4),
            ..Default::default()
        },
        &mut observer,
        &stats,
    )
    .unwrap_err();
    assert!(error.message.contains("call depth"));
    assert_eq!(observer.calls, vec![2, 1, 0]);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn old_scalar_leaf_stays_eligible_managed_callee_never_dispatched() {
    let m = module(
        "func leaf(n int) int{return n+1;}func managed(n int) int{defer{assert(n>0);}return n;}func main(){assert_eq(managed(1),1);assert_eq(leaf(1),2);}",
    );
    let leaf = m.functions.iter().find(|f| f.name == "leaf").unwrap();
    assert!(
        !leaf
            .code
            .iter()
            .any(|i| matches!(i.op, Op::ScopeEnter { .. } | Op::ScopeExit))
    );
    struct Native;
    impl NativeDispatcher for Native {
        fn call(
            &mut self,
            m: &Module,
            f: FunctionId,
            args: &[Value],
            _: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            assert_ne!(m.functions[f as usize].name, "managed");
            Ok(Some(Value::Int {
                value: args[0].as_u64().unwrap() + 1,
                bits: 64,
                signed: true,
            }))
        }
    }
    execute::execute_with_native(&m, &Options::default(), &mut Native).unwrap();
}
fn rejected(m: &Module) {
    let diagnostic = verify::verify(m).unwrap_err();
    let mut observer = Observe::default();
    assert_eq!(
        execute::execute_with_native(m, &Options::default(), &mut observer).unwrap_err(),
        diagnostic
    );
    assert!(
        observer.calls.is_empty(),
        "verification must precede effects"
    );
}
#[test]
fn malformed_control_registers_spans_targets_text_reject_before_effects() {
    let base = module(
        "func observe(x int){}func main(){observe(0);const value=\"owner\";defer{assert_eq(value,\"owner\");observe(1);}try{throw Error(\"x\");}catch e{assert_eq(e.message(),\"x\");}}",
    );
    let entry = base.entry as usize;
    for mutate in 0..9 {
        let mut m = base.clone();
        let f = &mut m.functions[entry];
        match mutate {
            0 => {
                let pc = f
                    .code
                    .iter()
                    .position(|i| matches!(i.op, Op::Defer { .. }))
                    .unwrap();
                f.code[0].op = Op::Jump {
                    target: pc as u32 + 1,
                };
            }
            1 => {
                f.code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::CleanupEnd))
                    .unwrap()
                    .op = Op::HandlerExit;
            }
            2 => {
                let src = f.registers.len() as u32;
                f.code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::Throw { .. }))
                    .unwrap()
                    .op = Op::Throw { src };
            }
            3 => {
                f.code.last_mut().unwrap().span = yuz::ast::Span::new(4, 3);
            }
            4 => {
                if let Op::Defer { end, .. } = &mut f
                    .code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::Defer { .. }))
                    .unwrap()
                    .op
                {
                    *end = 0;
                }
            }
            5 => {
                if let Op::HandlerEnter { target, end, .. } = &mut f
                    .code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::HandlerEnter { .. }))
                    .unwrap()
                    .op
                {
                    *target = *end;
                }
            }
            6 => {
                if let Op::Defer { captures, .. } = &mut f
                    .code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::Defer { .. }))
                    .unwrap()
                    .op
                {
                    captures.clear();
                }
            }
            7 => {
                f.code.last_mut().unwrap().span = yuz::ast::Span::new(2, 1);
            }
            _ => {
                if let Op::Defer { captures, .. } = &mut f
                    .code
                    .iter_mut()
                    .find(|i| matches!(i.op, Op::Defer { .. }))
                    .unwrap()
                    .op
                {
                    captures.push(u32::MAX);
                }
            }
        }
        rejected(&m);
    }
}
#[test]
fn malformed_capture_drop_and_exception_must_init() {
    let mut m = module(
        "func observe(x int){}func main(){const owned=\"owner\";defer{assert_eq(owned,\"owner\");}observe(0);}",
    );
    let f = &mut m.functions[0];
    let captured = f
        .code
        .iter()
        .find_map(|i| {
            if let Op::Defer { captures, .. } = &i.op {
                captures.first().copied()
            } else {
                None
            }
        })
        .unwrap();
    f.code
        .iter_mut()
        .find(|i| matches!(i.op, Op::Call { .. }))
        .unwrap()
        .op = Op::Drop { src: captured };
    rejected(&m);
    let mut m = module(
        "func fail() int throws{throw Error(\"x\");}func main(){try{fail();}catch e{std.io.println(e.message());}}",
    );
    let f = &mut m.functions[0];
    let dst = f
        .code
        .iter()
        .find_map(|i| {
            if let Op::Call { dst, .. } = i.op {
                Some(dst)
            } else {
                None
            }
        })
        .unwrap();
    if let Op::Builtin { args, .. } = &mut f
        .code
        .iter_mut()
        .find(|i| matches!(i.op, Op::Builtin { .. }))
        .unwrap()
        .op
    {
        args[0] = dst;
    }
    rejected(&m);
}

#[test]
fn structured_verification_and_dynamic_defer_registration_are_bounded() {
    let mut code = Vec::new();
    for pc in 0..129 {
        code.push(Instruction {
            op: Op::ScopeEnter {
                end: (257 - pc) as u32,
                owned: vec![],
            },
            span: Default::default(),
        });
    }
    for _ in 0..129 {
        code.push(Instruction {
            op: Op::ScopeExit,
            span: Default::default(),
        });
    }
    code.push(Instruction {
        op: Op::Constant {
            dst: 0,
            value: Constant::Unit,
        },
        span: Default::default(),
    });
    code.push(Instruction {
        op: Op::Return { src: 0 },
        span: Default::default(),
    });
    let m = Module {
        version: FORMAT_VERSION,
        entry: 0,
        functions: vec![Function {
            name: "main".into(),
            params: vec![],
            return_type: ValueType::Unit,
            registers: vec![ValueType::Unit],
            code,
            preserve: vec![],
            span: Default::default(),
        }],
        layouts: Vec::new(),
    };
    assert!(verify::verify(&m).unwrap_err().message.contains("nesting"));
    rejected(&m);
    let mut m = module(
        "func observe(x int){}func main(){const owned=\"owner\";defer{assert_eq(owned,\"owner\");}observe(0);}",
    );
    let f = &mut m.functions[0];
    let target = f
        .code
        .iter()
        .position(|i| matches!(i.op, Op::Defer { .. }))
        .unwrap() as u32;
    f.code
        .iter_mut()
        .find(|i| matches!(i.op, Op::Call { .. }))
        .unwrap()
        .op = Op::Jump { target };
    verify::verify(&m).unwrap();
    let stats = MemoryStats::default();
    let diagnostic =
        execute::execute_with_memory_stats(&m, &support::bounded_options(), &stats).unwrap_err();
    assert!(diagnostic.message.contains("control record"));
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
#[test]
fn cfor_cleanup_precedes_step_and_header_handles_all_exit_kinds() {
    parity(
        r#"func main(){var outside=9;for(var i=0;i<3;i+=1){defer{std.io.print(i);}if i==0{continue;}if i==1{break;}}
        std.io.print(outside);try{for(var header=0;header<2;header+=1){defer{throw Error("cleanup");}continue;}}catch e{std.io.print(e.message());}
        defer{for(var j=0;j<2;j+=1){defer{std.io.print(j);}}}}
    "#,
        "019cleanup01",
    );
    parity(
        r#"func f() int{for(var i=0;;i+=1){defer{std.io.print(i);}return 7;}}func main(){assert_eq(f(),7);}
    "#,
        "0",
    );
}

#[test]
fn registration_binds_existing_variables_not_later_same_scope_shadows() {
    parity(
        "func main(){const value=7;{defer{std.io.println(value+1);}const value=\"later\";}var n=1;defer{std.io.println(n);}n=2;}",
        "8\n2\n",
    );
    parity(
        "func main(){for var i=0;i<3;i+=1{defer{std.io.println(i);}const i=99;}}",
        "0\n1\n2\n",
    );
}
#[test]
fn deferred_closure_capture_analysis_also_uses_registration_binding_order() {
    let source = "func main(){const value=7;const f=func(){defer{std.io.println(value);}const value=\"later\";};f();}";
    let p = yuz::compile(source).unwrap();
    assert_eq!(yuz::runtime::execute(&p).unwrap().stdout, "7\n");
    let module = lower::lower(&p, "main").unwrap();
    verify::verify(&module).unwrap();
    let stats = execute::MemoryStats::default();
    let actual = execute::execute_with_memory_stats(&module, &Options::default(), &stats).unwrap();
    assert_eq!(actual.stdout, "7\n");
    drop(actual);
    assert_eq!((stats.live_bytes(), stats.live_allocations()), (0, 0));
}
