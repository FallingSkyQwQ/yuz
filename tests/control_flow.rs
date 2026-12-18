use yuz::{ast::*, check, compile, parser};

fn accept(source: &str) {
    compile(source).unwrap_or_else(|e| panic!("compile: {e}\n{source}"));
}

fn reject(source: &str, needle: &str) {
    let error = compile(source).expect_err(source);
    assert!(
        error.message.contains(needle),
        "expected {needle}, got {error}\n{source}"
    );
}

#[test]
fn scalar_switch_without_default_does_not_establish_a_return() {
    for source in [
        "func f(x int) int{switch x{case 0:return 1;}}",
        "func f(x int) int{switch x{case 0:return 1;case 1:return 2;}}",
        r#"func f(x string) int{switch x{case "a":return 1;}}"#,
        "func f(x int) int{if x==0{switch x{case 0:return 1;}}else{return 2;}}",
        "func f(x int) int{try{switch x{case 0:return 1;}}catch e{return 2;}}",
    ] {
        reject(source, "return");
    }
}

#[test]
fn scalar_switch_with_default_and_every_arm_returning_is_accepted() {
    for source in [
        "func f(x int) int{switch x{case 0:return 1;default:return 2;}}",
        r#"func f(x string) int{switch x{case "a":return 1;default:return 2;}}"#,
        "func f(x int) int{switch x{case 0:return 1;}return 2;}",
        "func f(x int) int{switch x{default:return 1;}}",
        "func f(x int) int{switch x{case value:return value;}}",
        "func f(x int) int{switch x{case 0:loop{}default:return 2;}}",
    ] {
        accept(source);
    }
}

#[test]
fn enum_and_bool_returns_use_checked_exhaustiveness() {
    accept(
        "enum State{idle;running(int);}func f(x State) int{switch x{case State.idle:return 0;case State.running(n):return n;}}",
    );
    accept(
        "enum State[T]{idle;running(T);}func f(x State[int]) int{switch x{case State.idle:return 0;case State.running(n):return n;}}",
    );
    accept("func f(x bool) int{switch x{case true:return 1;case false:return 2;}}");
    accept("func f(x bool) int{switch x{case true:return 1;default:return 2;}}");
    reject(
        "func f(x bool) int{switch x{case true:return 1;}}",
        "non-exhaustive",
    );
    reject(
        "enum State{idle;running(int);}func f(x State) int{switch x{case State.idle:return 0;}}",
        "non-exhaustive",
    );
    reject(
        "enum State{running(int);}func f(x State) int{switch x{case State.running(0):return 0;}}",
        "non-exhaustive",
    );
}

#[test]
fn exhaustive_switch_still_requires_all_arms_to_return() {
    for source in [
        "func f(x int) int{switch x{case 0:return 1;default:}}",
        "func f(x int) int{switch x{case 0:default:return 2;}}",
        "func f(x bool) int{switch x{case true:return 1;case false:}}",
        "enum State{idle;running(int);}func f(x State) int{switch x{case State.idle:return 0;case State.running(n):}}",
    ] {
        reject(source, "return");
    }
}

#[test]
fn anonymous_function_returns_also_use_checked_exhaustiveness() {
    reject(
        "func main(){const f=func(x int) int{switch x{case 0:return 1;}};}",
        "return",
    );
    accept("func main(){const f=func(x int) int{switch x{case 0:return 1;default:return 2;}};}");
    accept(
        "func main(){const f=func(x bool) int{switch x{case true:return 1;case false:return 2;}};}",
    );
    reject(
        "func main(){const f=func(x bool) int{switch x{case true:return 1;case false:}};}",
        "return",
    );
}

#[test]
fn obviously_infinite_loops_do_not_fall_out() {
    for source in [
        "func f() int{loop{}}",
        "func f() int{loop{continue;}}",
        "func f(x bool) int{loop{if x{return 1;}else{continue;}}}",
        "func f() int{loop{loop{break;}}}",
        "func f() int{loop{while true{break;}}}",
        "func f() int{loop{for n in [1]{break;}}}",
        "func f() int{loop{const nested=func(){loop{break;}};}}",
        "func f() int{loop{try{continue;}catch e{return 1;}}}",
        "func main(){const f=func() int{loop{}};}",
    ] {
        accept(source);
    }
}

#[test]
fn breaks_that_can_exit_the_loop_prevent_an_infinite_loop_proof() {
    for body in [
        "break;",
        "if true{break;}",
        "{break;}",
        "parallel{break;}",
        "try{break;}catch e{}",
        "try{}catch e{break;}",
        "switch 0{case 0:break;}",
        "break;return 1;",
    ] {
        reject(&format!("func f() int{{loop{{{body}}}}}"), "return");
        accept(&format!("func f() int{{loop{{{body}}}return 2;}}"));
    }
}

#[test]
fn explicit_return_rules_are_preserved() {
    reject("func f() int{const value=1;}", "return");
    reject("func f(x bool) int{if x{return 1;}}", "return");
    reject("func f() int{while true{}}", "return");
    reject("func f() int{return;}", "expected");
    reject("func f() int{loop{return;}}", "expected");
    reject("func f() int{loop{return true;}}", "expected");
    accept("func main(){switch 0{case 0:}} ");
    accept("func f(x bool) int{if x{return 1;}else{return 2;}}");
    accept("func f() int{try{return 1;}catch e{return 2;}}");
    accept(r#"func f() int throws{throw Error("bad");}"#);
}

#[test]
fn defer_control_checks_visit_both_try_and_catch_bodies() {
    for body in [
        "try{return;}catch e{}",
        "try{}catch e{return;}",
        "try{if true{return;}}catch e{}",
        "try{}catch e{switch true{case true:return;case false:}}",
        "try{parallel{return;}}catch e{}",
        "try{defer{return;}}catch e{}",
    ] {
        reject(&format!("func main(){{defer{{{body}}}}}"), "defer cannot");
    }
    for control in ["break;", "continue;"] {
        for body in [
            format!("try{{{control}}}catch e{{}}"),
            format!("try{{}}catch e{{{control}}}"),
            format!("try{{loop{{{control}}}}}catch e{{}}"),
        ] {
            reject(
                &format!("func main(){{loop{{defer{{{body}}}break;}}}}"),
                "defer cannot",
            );
        }
    }
}

#[test]
fn new_function_and_task_returns_are_not_defer_transfers() {
    accept(
        "func main(){defer{try{const f=func() int{return 1;};f();}catch e{const g=func(){return;};g();}}}",
    );
    accept(
        "func main(){defer{try{const task=spawn{return 1;};}catch e{const task=spawn{return;};}}}",
    );
    reject(
        "func main(){loop{defer{const f=func(){break;};}break;}}",
        "outside a loop",
    );
    reject(
        "func main(){loop{defer{const f=func(){continue;};}break;}}",
        "outside a loop",
    );
}

const FALLIBLE: &str = r#"
struct Box{value int;}
func fail() int throws{throw Error("bad");}
func flag() bool throws{throw Error("bad");}
func items() List[int] throws{throw Error("bad");}
func box() Box throws{throw Error("bad");}
func optional() Box? throws{throw Error("bad");}
"#;

fn effect_statements() -> &'static [&'static str] {
    &[
        "var value=0;value=try fail();",
        "var value=0;value+=try fail();",
        "var values=[1];values[try fail()]=1;",
        "var value=Box{value:0};value.value=try fail();",
        "if try flag(){}",
        "while try flag(){break;}",
        "for value in try items(){}",
        "switch try fail(){case 0:default:}",
        "const values=[try fail()];",
        "const values=Array[int,1]([try fail()]);",
        "const value=Box{value:try fail()};",
        "const value=-(try fail());",
        "const value=!(try flag());",
        "const value=(try box()).value;",
        "const value=(try optional())?.value;",
        "const value=[1][try fail()];",
        "const value=(try items())[0];",
        "const value=[1][0:try fail()];",
        "const value=[1][try fail():];",
        "const value=(try fail())..(try fail());",
        "std.io.println(try fail());",
        "const value=(try optional())?.value??0;",
        "const value=(try fail())+1;",
        "const value=1+(try fail());",
        "const values=try [1].map(x=>try fail());",
        "const f=func() int{return try fail();};const value=try f();",
        "defer{const value=try fail();}",
        "try{}catch e{const value=try fail();}",
        "try fail();const f=func(){};",
        "try fail();try{fail();}catch e{}",
    ]
}

#[test]
fn task_effects_cover_all_statement_and_expression_positions() {
    for statement in effect_statements() {
        reject(
            &format!("{FALLIBLE}func main(){{const task=spawn{{{statement}return 0;}};}}"),
            "owner of fallible tasks requires throws",
        );
        accept(&format!(
            "{FALLIBLE}func main() throws{{const task=spawn{{{statement}return 0;}};}}"
        ));
    }
    reject(
        &format!("{FALLIBLE}func main(){{const task=spawn{{return try fail();}};}}"),
        "owner of fallible tasks requires throws",
    );
    reject(
        &format!(r#"{FALLIBLE}func main(){{const task=spawn{{throw Error("bad");}};}}"#),
        "owner of fallible tasks requires throws",
    );
}

#[test]
fn parallel_exit_must_be_inside_the_catch_not_just_the_spawn() {
    for statement in effect_statements() {
        accept(&format!(
            "{FALLIBLE}func main(){{try{{parallel{{const task=spawn{{{statement}return 0;}};}}}}catch e{{}}}}"
        ));
        reject(
            &format!(
                "{FALLIBLE}func main(){{parallel{{try{{const task=spawn{{{statement}return 0;}};}}catch e{{}}}}}}"
            ),
            "owner of fallible tasks requires throws",
        );
    }
    reject(
        &format!(
            "{FALLIBLE}func main(){{try{{const task=spawn{{return try fail();}};}}catch e{{}}}}"
        ),
        "owner of fallible tasks requires throws",
    );
}

#[test]
fn local_task_catches_discharge_only_errors_in_the_task_body() {
    for statement in effect_statements() {
        accept(&format!(
            "{FALLIBLE}func main(){{const task=spawn{{try{{{statement}}}catch e{{}}return 0;}};}}"
        ));
    }
    accept(&format!(
        "{FALLIBLE}func main(){{const task=spawn{{try{{return fail();}}catch e{{return 0;}}}};}}"
    ));
}

#[test]
fn inferred_closure_effects_cover_the_same_positions() {
    for statement in effect_statements() {
        reject(
            &format!("{FALLIBLE}func main(){{const f=func(){{{statement}}};f();}}"),
            "requires try",
        );
        reject(
            &format!("{FALLIBLE}func main(){{const f=func(){{{statement}}};try f();}}"),
            "requires throws",
        );
        accept(&format!(
            "{FALLIBLE}func main() throws{{const f=func(){{{statement}}};try f();}}"
        ));
        accept(&format!(
            "{FALLIBLE}func main(){{const f=func(){{try{{{statement}}}catch e{{}}}};f();}}"
        ));
    }
}

#[test]
fn nested_parallel_exit_handlers_use_the_nearest_group() {
    for body in [
        "try{parallel{parallel{const task=spawn{return try fail();};}}}catch e{}",
        "parallel{try{parallel{const task=spawn{return try fail();};}}catch e{}}",
        "try{parallel{try{const task=spawn{return try fail();};}catch e{}}}catch e{}",
    ] {
        accept(&format!("{FALLIBLE}func main(){{{body}}}"));
    }
    for body in [
        "parallel{try{const task=spawn{return try fail();};}catch e{}}",
        "parallel{parallel{try{const task=spawn{return try fail();};}catch e{}}}",
        "try{parallel{}}catch e{parallel{const task=spawn{return try fail();};}}",
    ] {
        reject(
            &format!("{FALLIBLE}func main(){{{body}}}"),
            "owner of fallible tasks requires throws",
        );
        accept(&format!("{FALLIBLE}func main() throws{{{body}}}"));
    }
}

#[test]
fn group_exit_errors_are_not_hidden_by_a_catch_inside_an_inferred_owner() {
    let body = "parallel{try{const task=spawn{return try fail();};}catch e{}}";
    reject(
        &format!("{FALLIBLE}func main(){{const f=func(){{{body}}};f();}}"),
        "requires try",
    );
    reject(
        &format!("{FALLIBLE}func main(){{const task=spawn{{{body}}};}}"),
        "owner of fallible tasks requires throws",
    );
    accept(&format!(
        "{FALLIBLE}func main(){{const f=func(){{try{{{body}}}catch e{{}}}};f();}}"
    ));
}

#[test]
fn closure_creation_does_not_execute_or_inherit_the_parent_task_region() {
    accept(&format!(
        "{FALLIBLE}func main(){{const task=spawn{{const f=func() int{{return try fail();}};return 0;}};}}"
    ));
    let body = "const task=spawn{return try fail();};";
    reject(
        &format!(
            "{FALLIBLE}func main(){{try{{parallel{{const f=func(){{{body}}};const call=func(){{f();}};}}}}catch e{{}}}}"
        ),
        "requires try",
    );
    accept(&format!(
        "{FALLIBLE}func main(){{try{{parallel{{const f=func(){{{body}}};const call=func(){{try f();}};}}}}catch e{{}}}}"
    ));
    accept(&format!(
        "{FALLIBLE}func main(){{try{{parallel{{const task=spawn{{{body}}};}}}}catch e{{}}}}"
    ));
}

#[test]
fn nonfallible_tasks_and_checked_wait_calls_remain_supported() {
    accept("func main(){const task=spawn{return 1;};const value=task.wait();}");
    accept(&format!(
        "{FALLIBLE}func main() throws{{const task=spawn{{return try fail();}};const value=try task.wait();}}"
    ));
    reject(
        &format!(
            "{FALLIBLE}func main() throws{{const task=spawn{{return try fail();}};const value=task.wait();}}"
        ),
        "requires try",
    );
    reject(
        &format!(
            "{FALLIBLE}func main(){{const task=spawn{{return try fail();}};try{{task.wait();}}catch e{{}}}}"
        ),
        "owner of fallible tasks requires throws",
    );
}

const NULLABLE: &str = "struct User{name string;}func find() User?{return null;}";

#[test]
fn while_narrows_stable_nullable_locals_like_if() {
    for declaration in ["var user=find();", "const user=find();"] {
        for condition in ["user!=null", "null!=user", "user!=null&&user.name!=\"\""] {
            accept(&format!(
                "{NULLABLE}func main(){{{declaration}while {condition}{{std.io.println(user.name);break;}}}}"
            ));
        }
    }
    accept(&format!(
        "{NULLABLE}func inspectUser(user User?){{while user!=null{{std.io.println(user.name);break;}}}}"
    ));
}

#[test]
fn while_refinements_do_not_survive_reassignment_or_the_loop() {
    reject(
        &format!(
            "{NULLABLE}func main(){{var user=find();while user!=null{{user=null;std.io.println(user.name);}}}}"
        ),
        "struct",
    );
    reject(
        &format!(
            "{NULLABLE}func main(){{var user=find();while user!=null{{break;}}std.io.println(user.name);}}"
        ),
        "struct",
    );
    reject(
        &format!(
            "{NULLABLE}func main(){{var user=find();while user==null{{std.io.println(user.name);}}}}"
        ),
        "struct",
    );
    accept(&format!(
        "{NULLABLE}func main(){{var user=find();while user!=null{{if true{{std.io.println(user.name);}}user=null;}}}}"
    ));
}

#[test]
fn ref_parameters_and_shared_mutable_captures_are_not_narrowed() {
    for branch in ["if", "while"] {
        reject(
            &format!(
                "{NULLABLE}func inspectUser(ref user User?){{{branch} user!=null{{std.io.println(user.name);}}}}"
            ),
            "struct",
        );
        reject(
            &format!(
                "{NULLABLE}func change(ref user User?){{user=null;}}func main(){{var user=find();{branch} user!=null{{change(ref user);std.io.println(user.name);}}}}"
            ),
            "struct",
        );
        reject(
            &format!(
                "{NULLABLE}func main(){{var user=find();const mutate=func(){{user=null;}};{branch} user!=null{{std.io.println(user.name);}}}}"
            ),
            "struct",
        );
        reject(
            &format!(
                "{NULLABLE}func main(){{var user=find();const task=spawn{{user=null;}};{branch} user!=null{{std.io.println(user.name);}}}}"
            ),
            "struct",
        );
        reject(
            &format!(
                "{NULLABLE}func main(){{const inspectUser=func(ref user User?){{{branch} user!=null{{std.io.println(user.name);}}}};}}"
            ),
            "struct",
        );
    }
}

#[test]
fn return_results_are_attached_to_statements_not_diagnostic_spans() {
    // AST consumers may provide equal/default spans. An unrelated exhaustive
    // closure switch must not make the scalar switch in the owner exhaustive.
    let mut program = parser::parse("func f(x int) int{const good=func(b bool) int{switch b{case true:return 1;case false:return 2;}};switch x{case 0:return 1;}}").unwrap();
    let Item::Function(function) = &mut program.items[0] else {
        panic!()
    };
    let StmtKind::Let { value, .. } = &mut function.body[0].kind else {
        panic!()
    };
    let ExprKind::Closure { body, .. } = &mut value.kind else {
        panic!()
    };
    body[0].span = Span::default();
    function.body[1].span = Span::default();
    let error = check::check(&program).expect_err("scalar switch is still partial");
    assert!(error.message.contains("return"), "{error}");
}

#[test]
fn nested_checked_matches_keep_their_own_return_results() {
    accept(
        "func f(x bool) int{switch x{case true:return 1;case false:return 2;}const partial=func(n int){switch n{case 0:}};}",
    );
    reject(
        "func f(x int) int{switch x{case 0:const complete=func(b bool) int{switch b{case true:return 1;case false:return 2;}};return 1;}}",
        "return",
    );
    accept(
        "func f(x int) int{switch x{case 0:switch x{case 0:return 1;default:return 2;}default:return 3;}}",
    );
    reject(
        "func f(x int) int{switch x{case 0:switch x{case 0:return 1;}default:return 3;}}",
        "return",
    );
}

#[test]
fn nested_function_checks_restore_the_owner_context() {
    reject(
        &format!("{FALLIBLE}func main(){{const f=func() throws{{}};try fail();}}"),
        "requires throws",
    );
    accept(&format!(
        "{FALLIBLE}func main(){{try{{const f=func(){{}};fail();}}catch e{{}}}}"
    ));
    accept(&format!(
        "{FALLIBLE}func main(){{try{{parallel{{const f=func(){{}};const task=spawn{{return try fail();}};}}}}catch e{{}}}}"
    ));
    reject(
        &format!(
            "{FALLIBLE}func main(){{parallel{{try{{parallel{{const task=spawn{{return try fail();}};}}}}catch e{{}}const task=spawn{{return try fail();}};}}}}"
        ),
        "owner of fallible tasks requires throws",
    );
    accept("func main(){loop{const f=func(){};break;}}");
    accept(&format!(
        "{NULLABLE}func main(){{const f=func(ref user User?){{}};var user=find();while user!=null{{const noop=func(){{}};std.io.println(user.name);break;}}}}"
    ));
    accept("func main(){var value int?=1;while value!=null{const sum=value+1;value=null;}}");
    reject(
        "func main(){var value int?=1;while value!=null{value=null;const sum=value+1;}}",
        "arithmetic requires numbers",
    );
}
