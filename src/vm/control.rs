//! Bounded structural control regions and exceptional CFG edges. No AST state.
use super::{ir::*, verify};
use crate::ast::Diagnostic;

pub(crate) const MAX_CONTROL_DEPTH: usize = 128;
const MAX_CONTROL_WORDS: usize = 4_194_304;
const MAX_CONTROL_WORK: usize = 67_108_864;
#[derive(Clone)]
pub(crate) struct Edge {
    pub target: usize,
    pub error: Option<Register>,
    pub clear: Vec<usize>,
}
pub(crate) struct Flow {
    pub contexts: Vec<Vec<usize>>,
    pub edges: Vec<Vec<Edge>>,
}
fn err(f: &Function, pc: usize, message: &str) -> Diagnostic {
    Diagnostic::new(
        format!("bytecode verification: {message} at instruction {pc}"),
        f.code.get(pc).map(|i| i.span).unwrap_or(f.span),
    )
}
fn charge(f: &Function, work: &mut usize, amount: usize) -> Result<(), Diagnostic> {
    *work = work
        .checked_add(amount)
        .ok_or_else(|| err(f, 0, "control analysis overflow"))?;
    if *work > MAX_CONTROL_WORK {
        return Err(err(f, 0, "control analysis work exceeds limit"));
    }
    Ok(())
}
pub(crate) fn analyze_edges(module: &Module, f: &Function) -> Result<Vec<Vec<Edge>>, Diagnostic> {
    analyze(module, f).map(|flow| flow.edges)
}
pub(crate) fn analyze(module: &Module, f: &Function) -> Result<Flow, Diagnostic> {
    let n = f.code.len();
    let mut contexts = Vec::with_capacity(n);
    let mut stack = Vec::new();
    let mut words = 0usize;
    let mut work = 0;
    let mut owners = vec![None; f.registers.len()];
    let mut captured = vec![false; f.registers.len()];
    let mut preserved = vec![false; f.registers.len()];
    for &r in &f.preserve {
        preserved[r as usize] = true;
    }
    for (pc, i) in f.code.iter().enumerate() {
        words = words
            .checked_add(stack.len())
            .ok_or_else(|| err(f, pc, "control size overflow"))?;
        if words > MAX_CONTROL_WORDS {
            return Err(err(f, pc, "control context matrix exceeds limit"));
        }
        contexts.push(stack.clone());
        match &i.op {
            Op::Method | Op::Closure { .. }
                if pc != usize::from(matches!(f.code.first().map(|i| &i.op), Some(Op::Throws))) =>
            {
                return Err(err(
                    f,
                    pc,
                    "Method/Closure must be at function entry after Throws",
                ));
            }
            Op::Throws if pc != 0 => {
                return Err(err(f, pc, "Throws must be the first instruction"));
            }
            Op::TaskOwnerEnter { end } => {
                if *end as usize <= pc || !matches!(f.code[*end as usize].op, Op::TaskOwnerExit) {
                    return Err(err(f, pc, "task owner end must name its TaskOwnerExit"));
                }
                stack.push(pc);
            }
            Op::TaskGroupEnter { end } => {
                if *end as usize <= pc
                    || !matches!(f.code[*end as usize].op, Op::TaskGroupExit { .. })
                {
                    return Err(err(f, pc, "task group end must name its TaskGroupExit"));
                }
                stack.push(pc);
            }
            Op::ScopeEnter { end, owned } => {
                if *end as usize <= pc || !matches!(f.code[*end as usize].op, Op::ScopeExit) {
                    return Err(err(f, pc, "scope end must name its ScopeExit"));
                }
                for &r in owned {
                    if (r as usize) < f.params.len() || owners[r as usize].replace(pc).is_some() {
                        return Err(err(f, pc, "duplicate or parameter lexical owner"));
                    }
                }
                stack.push(pc);
            }
            Op::HandlerEnter { end, target, .. } => {
                if *end as usize <= pc
                    || !matches!(f.code[*end as usize].op, Op::HandlerExit)
                    || *target as usize <= *end as usize
                {
                    return Err(err(f, pc, "invalid handler end or catch target"));
                }
                stack.push(pc);
            }
            Op::Defer { end, captures } => {
                let lexical = stack.iter().rev().find(|&&p| {
                    !matches!(
                        f.code[p].op,
                        Op::TaskOwnerEnter { .. } | Op::TaskGroupEnter { .. }
                    )
                });
                if !lexical.is_some_and(|&p| matches!(f.code[p].op, Op::ScopeEnter { .. })) {
                    return Err(err(f, pc, "defer requires a lexical scope"));
                }
                if *end as usize <= pc || !matches!(f.code[*end as usize].op, Op::CleanupEnd) {
                    return Err(err(f, pc, "defer end must name its CleanupEnd"));
                }
                let mut previous = None;
                for &r in captures {
                    if previous.is_some_and(|p| p >= r) || !preserved[r as usize] {
                        return Err(err(
                            f,
                            pc,
                            "defer captures must be sorted, unique and preserved",
                        ));
                    }
                    captured[r as usize] = true;
                    previous = Some(r);
                }
                stack.push(pc);
            }
            Op::ScopeExit
            | Op::TaskOwnerExit
            | Op::TaskGroupExit { .. }
            | Op::HandlerExit
            | Op::CleanupEnd => {
                let Some(start) = stack.pop() else {
                    return Err(err(f, pc, "unpaired control end"));
                };
                let end = match (&f.code[start].op, &i.op) {
                    (Op::ScopeEnter { end, .. }, Op::ScopeExit)
                    | (Op::TaskOwnerEnter { end }, Op::TaskOwnerExit)
                    | (Op::TaskGroupEnter { end }, Op::TaskGroupExit { .. })
                    | (Op::HandlerEnter { end, .. }, Op::HandlerExit)
                    | (Op::Defer { end, .. }, Op::CleanupEnd) => *end as usize,
                    _ => return Err(err(f, pc, "wrong control end instruction")),
                };
                if pc != end {
                    return Err(err(f, pc, "mismatched control region end"));
                }
            }
            _ => {}
        }
        if stack.len() > MAX_CONTROL_DEPTH {
            return Err(err(f, pc, "control nesting exceeds limit 128"));
        }
    }
    if !stack.is_empty() {
        return Err(err(f, n, "unclosed control region"));
    }
    // Infer the structural definition region for every temporary as well as
    // named owners. A forged capture list cannot hide an outer unowned register
    // from lifetime or must-init by just omitting it from preserve metadata.
    // Store a prefix of the first defining context instead of cloning that
    // context per register.
    let mut origins: Vec<Option<(usize, usize)>> = vec![None; f.registers.len()];
    for origin in origins.iter_mut().take(f.params.len()) {
        *origin = Some((0, 0));
    }
    for (pc, i) in f.code.iter().enumerate() {
        if let Some(r) = verify::destination(&i.op) {
            let ctx = &contexts[pc];
            match origins[r as usize] {
                None => origins[r as usize] = Some((pc, ctx.len())),
                Some((first_pc, len)) => {
                    let limit = len.min(ctx.len());
                    let common = contexts[first_pc][..limit]
                        .iter()
                        .zip(ctx)
                        .take_while(|(a, b)| a == b)
                        .count();
                    origins[r as usize] = Some((first_pc, common));
                }
            }
            charge(f, &mut work, ctx.len() + 1)?;
        }
    }
    let structured = f.code.iter().any(|i| matches!(i.op, Op::ScopeEnter { .. }));
    let fallible = matches!(f.code.first().map(|i| &i.op), Some(Op::Throws));
    let mut edges = vec![Vec::new(); n];
    let mut operands = Vec::new();
    for (pc, i) in f.code.iter().enumerate() {
        let ctx = &contexts[pc];
        if let Op::Drop { src } = i.op {
            if captured[src as usize]
                || structured
                    && preserved[src as usize]
                    && (owners[src as usize].is_some() || (src as usize) < f.params.len())
            {
                return Err(err(
                    f,
                    pc,
                    "Drop releases a source binding or capture before cleanup",
                ));
            }
        }
        // Every read/write of an outer binding in a cleanup must appear in its
        // capture contract, including write-only mutations and nested bodies.
        operands.clear();
        verify::reads(&i.op, |r| operands.push(r));
        if let Some(r) = verify::destination(&i.op) {
            operands.push(r);
        }
        for &r in &operands {
            if let Some(owner) = owners[r as usize] {
                if !ctx.contains(&owner) {
                    return Err(err(f, pc, "binding used outside its lifetime"));
                }
            }
        }
        for &start in ctx {
            if let Op::Defer { captures, .. } = &f.code[start].op {
                for &r in &operands {
                    charge(f, &mut work, 1)?;
                    let outer = (r as usize) < f.params.len()
                        || owners[r as usize].is_some_and(|owner| owner < start)
                        || origins[r as usize].is_some_and(|(origin_pc, origin_len)| {
                            origin_len == 0 || !contexts[origin_pc][..origin_len].contains(&start)
                        });
                    if outer && captures.binary_search(&r).is_err() {
                        return Err(err(f, pc, "cleanup uses an undeclared captured binding"));
                    }
                }
            }
        }
        let mut add = |target: usize,
                       error: Option<Register>,
                       expected: &[usize]|
         -> Result<(), Diagnostic> {
            if target >= n {
                edges[pc].push(Edge {
                    target,
                    error,
                    clear: vec![],
                });
                return Ok(());
            }
            if contexts[target] != expected {
                return Err(err(
                    f,
                    pc,
                    "illegal jump into or across control/cleanup region",
                ));
            }
            let clear = ctx
                .iter()
                .skip(expected.len())
                .copied()
                .filter(|&p| matches!(f.code[p].op, Op::ScopeEnter { .. }))
                .collect::<Vec<_>>();
            charge(f, &mut work, clear.len() + expected.len() + 1)?;
            edges[pc].push(Edge {
                target,
                error,
                clear,
            });
            Ok(())
        };
        match &i.op {
            Op::Jump { target } => add(*target as usize, None, ctx)?,
            Op::Transfer { target } => {
                let dst = &contexts[*target as usize];
                if dst.len() > ctx.len()
                    || !ctx.starts_with(dst)
                    || ctx[dst.len()..]
                        .iter()
                        .any(|&p| matches!(f.code[p].op, Op::Defer { .. }))
                {
                    return Err(err(
                        f,
                        pc,
                        "transfer cannot enter a region or escape cleanup",
                    ));
                }
                add(*target as usize, None, dst)?;
            }
            Op::Branch {
                if_true, if_false, ..
            } => {
                add(*if_true as usize, None, ctx)?;
                add(*if_false as usize, None, ctx)?;
            }
            Op::ScopeEnter { .. }
            | Op::HandlerEnter { .. }
            | Op::TaskOwnerEnter { .. }
            | Op::TaskGroupEnter { .. } => {
                let mut next = ctx.clone();
                next.push(pc);
                add(pc + 1, None, &next)?;
            }
            Op::TaskOwnerExit | Op::TaskGroupExit { .. } => {
                if ctx.is_empty() {
                    return Err(err(f, pc, "task control end outside a region"));
                }
                add(pc + 1, None, &ctx[..ctx.len() - 1])?
            }
            Op::Defer { end, .. } => {
                add(*end as usize + 1, None, ctx)?;
                let mut next = ctx.clone();
                next.push(pc);
                add(pc + 1, None, &next)?;
            }
            Op::ScopeExit | Op::HandlerExit => add(pc + 1, None, &ctx[..ctx.len() - 1])?,
            Op::CleanupEnd | Op::Trap { .. } | Op::Panic { .. } | Op::Throw { .. } => {}
            Op::Return { .. } => {
                if ctx
                    .iter()
                    .any(|&p| matches!(f.code[p].op, Op::Defer { .. }))
                {
                    return Err(err(f, pc, "return cannot escape cleanup"));
                }
            }
            _ => add(pc + 1, None, ctx)?,
        }
        let handler = ctx.iter().enumerate().rev().find_map(|(depth, &start)| {
            if let Op::HandlerEnter { target, error, .. } = f.code[start].op {
                Some((depth, target as usize, error))
            } else {
                None
            }
        });
        if let Op::HandlerEnter { target, .. } = i.op {
            if contexts[target as usize] != *ctx {
                return Err(err(f, pc, "catch target must be outside its handler"));
            }
        }
        let throws = matches!(i.op, Op::Throw { .. } | Op::ReadText { .. })
            || match &i.op {
                Op::HostCall { call, args, .. } => {
                    let contract = call.contract();
                    if let Some(index) = contract.callback_argument() {
                        let callback_throws = args
                            .get(index)
                            .and_then(|r| f.registers.get(*r as usize))
                            .is_some_and(|ty| {
                                matches!(ty, ValueType::Function(signature) if signature.throws)
                            });
                        contract.throws_with_callback(callback_throws)
                    } else {
                        contract.throws()
                    }
                }
                Op::CollectionMap { callback, .. } | Op::CollectionFilter { callback, .. } => {
                    matches!(
                        f.registers.get(*callback as usize),
                        Some(ValueType::Function(signature)) if signature.throws
                    )
                }
                Op::Call { function, .. } | Op::MethodCall { function, .. } => {
                    matches!(
                        module.functions[*function as usize]
                            .code
                            .first()
                            .map(|i| &i.op),
                        Some(Op::Throws)
                    )
                }
                Op::InterfaceCall { candidates, .. } => candidates.iter().any(|candidate| {
                    module
                        .functions
                        .get(candidate.function as usize)
                        .is_some_and(|function| {
                            matches!(function.code.first().map(|i| &i.op), Some(Op::Throws))
                        })
                }),
                Op::CallValue { callee, .. } => matches!(
                    f.registers.get(*callee as usize),
                    Some(ValueType::Function(signature)) if signature.throws
                ),
                Op::TaskWait { task, .. } => matches!(
                    f.registers.get(*task as usize),
                    Some(ValueType::Task { throws: true, .. })
                ),
                Op::TaskGroupExit { fallible } => *fallible,
                _ => false,
            };
        if throws && handler.is_none() && !fallible {
            return Err(err(
                f,
                pc,
                "unhandled throwing operation in nonthrows function",
            ));
        }
        // A defer can replace an ordinary exit/return with Throw. Its body also
        // has direct exceptional edges, so catch entry never gains call dsts.
        let exit = matches!(
            i.op,
            Op::ScopeExit | Op::Return { .. } | Op::Transfer { .. }
        );
        if (throws || exit)
            && let Some((depth, target, error)) = handler
        {
            add(target, Some(error), &ctx[..depth])?;
        }
    }
    Ok(Flow { contexts, edges })
}
