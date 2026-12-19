//! Structural/type verification followed by a bounded must-initialize CFG analysis.
//! Unreachable instructions still undergo every structural and type check.
use super::ir::*;
use crate::ast::{BinaryOp, Diagnostic, Span, UnaryOp};
use std::collections::VecDeque;

pub(crate) const MAX_ELEMENTS: usize = 1_048_576;
pub(crate) const MAX_STRING_BYTES: usize = 16 * 1024 * 1024;
const MAX_FUNCTIONS: usize = 4096;
const MAX_REGISTERS: usize = 16_384;
pub(crate) const MAX_CODE: usize = 262_144;
pub(crate) const MAX_TOTAL: usize = 1_048_576;
const MAX_CFG_WORDS: usize = 4_194_304;
const MAX_CFG_WORK: usize = 67_108_864;
const MAX_TYPE_DEPTH: usize = 16;

fn err(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(format!("bytecode verification: {}", message.into()), span)
}
fn bound(
    total: &mut usize,
    amount: usize,
    limit: usize,
    what: &str,
    span: Span,
) -> Result<(), Diagnostic> {
    *total = total
        .checked_add(amount)
        .ok_or_else(|| err(format!("{what} count overflow"), span))?;
    if *total > limit {
        return Err(err(format!("{what} exceeds limit {limit}"), span));
    }
    Ok(())
}

// Validate depth before using derived equality or recursively walking a type.
fn validate_type(ty: &ValueType, span: Span, nodes: &mut usize) -> Result<(), Diagnostic> {
    let mut todo = vec![(ty, 0usize)];
    let mut product = 1usize;
    while let Some((ty, depth)) = todo.pop() {
        bound(nodes, 1, MAX_TOTAL, "type nodes", span)?;
        if depth > MAX_TYPE_DEPTH {
            return Err(err("type nesting exceeds limit 16", span));
        }
        match ty {
            ValueType::Int { bits, .. } if !matches!(bits, 8 | 16 | 32 | 64) => {
                return Err(err(
                    "invalid integer width (expected 8, 16, 32 or 64)",
                    span,
                ));
            }
            ValueType::Float { bits } if !matches!(bits, 32 | 64) => {
                return Err(err("invalid float width (expected 32 or 64)", span));
            }
            ValueType::Array { element, len } => {
                if *len > MAX_ELEMENTS {
                    return Err(err("array length exceeds element limit", span));
                }
                product = product
                    .checked_mul((*len).max(1))
                    .ok_or_else(|| err("nested array size overflow", span))?;
                if product > MAX_ELEMENTS {
                    return Err(err("nested array size exceeds element limit", span));
                }
                todo.push((element, depth + 1));
            }
            ValueType::Nullable(element)
            | ValueType::Slice { element }
            | ValueType::List { element } => todo.push((element, depth + 1)),
            _ => {}
        }
    }
    Ok(())
}

/// Verify before any effects or execution allocations. This cannot constrain a
/// serializer's own allocations; serialized input must also have a byte limit.
pub fn verify(module: &Module) -> Result<(), Diagnostic> {
    let default = Span::default();
    if module.version != FORMAT_VERSION {
        return Err(err(
            format!("unsupported version {}", module.version),
            default,
        ));
    }
    if module.functions.is_empty() || module.functions.len() > MAX_FUNCTIONS {
        return Err(err("function count must be between 1 and 4096", default));
    }
    let entry = module
        .functions
        .get(module.entry as usize)
        .ok_or_else(|| err("entry function ID out of bounds", default))?;
    if !entry.params.is_empty() {
        return Err(err("entry function must have no parameters", entry.span));
    }
    let (mut registers, mut code, mut nodes, mut strings, mut operands) = (0, 0, 0, 0, 0);
    // Validate ALL types first, including signatures used by earlier functions.
    for f in &module.functions {
        if f.span.start > f.span.end {
            return Err(err("invalid function span", f.span));
        }
        if f.registers.len() > MAX_REGISTERS {
            return Err(err("register count exceeds limit 16384", f.span));
        }
        if f.code.len() > MAX_CODE {
            return Err(err("instruction count exceeds limit 262144", f.span));
        }
        bound(
            &mut registers,
            f.registers.len(),
            MAX_TOTAL,
            "total registers",
            f.span,
        )?;
        bound(
            &mut code,
            f.code.len(),
            MAX_TOTAL,
            "total instructions",
            f.span,
        )?;
        bound(
            &mut strings,
            f.name.len(),
            MAX_STRING_BYTES,
            "string bytes",
            f.span,
        )?;
        if f.params.len() > f.registers.len() {
            return Err(err("parameter count exceeds register count", f.span));
        }
        if f.preserve.len() > f.registers.len() {
            return Err(err("preserve metadata exceeds register count", f.span));
        }
        let mut preserved = vec![false; f.registers.len()];
        for &r in &f.preserve {
            let seen = preserved
                .get_mut(r as usize)
                .ok_or_else(|| err(format!("preserve register {r} out of bounds"), f.span))?;
            if *seen {
                return Err(err("duplicate register in preserve metadata", f.span));
            }
            *seen = true;
        }
        validate_type(&f.return_type, f.span, &mut nodes)?;
        for t in &f.registers {
            validate_type(t, f.span, &mut nodes)?;
        }
        for (i, p) in f.params.iter().enumerate() {
            validate_type(&p.ty, f.span, &mut nodes)?;
            if p.mutable {
                return Err(err(
                    "mutable parameters are not supported by this VM",
                    f.span,
                ));
            }
            if p.ty != f.registers[i] {
                return Err(err("parameter/register type mismatch", f.span));
            }
        }
    }
    let mut cfg_work = 0;
    for f in &module.functions {
        for instruction in &f.code {
            if instruction.span.start > instruction.span.end {
                return Err(err("invalid instruction span", instruction.span));
            }
            match &instruction.op {
                Op::Call { args, .. } | Op::Builtin { args, .. } => bound(
                    &mut operands,
                    args.len(),
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::ScopeEnter { owned: values, .. }
                | Op::Defer {
                    captures: values, ..
                }
                | Op::Array { values, .. }
                | Op::List { values, .. } => bound(
                    &mut operands,
                    values.len(),
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::Constant {
                    value: Constant::String(s),
                    ..
                } => bound(
                    &mut strings,
                    s.len(),
                    MAX_STRING_BYTES,
                    "string bytes",
                    instruction.span,
                )?,
                Op::Trap { message } => bound(
                    &mut strings,
                    message.len(),
                    MAX_STRING_BYTES,
                    "string bytes",
                    instruction.span,
                )?,
                _ => {}
            }
            validate_instruction(module, f, instruction)?;
        }
        let flow = super::control::analyze(module, f)?;
        initialization(f, &flow, &mut cfg_work)?;
    }
    Ok(())
}

fn validate_instruction(module: &Module, f: &Function, i: &Instruction) -> Result<(), Diagnostic> {
    use BinaryOp as B;
    use ValueType as T;
    let span = i.span;
    let ty = |r: Register| {
        f.registers
            .get(r as usize)
            .ok_or_else(|| err(format!("register {r} out of bounds"), span))
    };
    let same = |a: &T, b: &T| -> Result<(), Diagnostic> {
        if a == b {
            Ok(())
        } else {
            Err(err("operand/destination type mismatch", span))
        }
    };
    let require = |ok: bool, message: &str| -> Result<(), Diagnostic> {
        if ok { Ok(()) } else { Err(err(message, span)) }
    };
    let target = |t: u32| require((t as usize) < f.code.len(), "branch target out of bounds");
    match &i.op {
        Op::Throws | Op::ScopeExit | Op::HandlerExit | Op::CleanupEnd => Ok(()),
        Op::Panic { src } => {
            ty(*src)?;
            Ok(())
        }
        Op::ErrorNew { dst, message } => {
            same(ty(*message)?, &T::String)?;
            same(ty(*dst)?, &T::Error)
        }
        Op::ErrorMessage { dst, src } => {
            same(ty(*src)?, &T::Error)?;
            same(ty(*dst)?, &T::String)
        }
        Op::Throw { src } => same(ty(*src)?, &T::Error),
        Op::ReadText { dst, key, .. } => {
            same(ty(*key)?, &T::String)?;
            same(ty(*dst)?, &T::String)
        }
        Op::ScopeEnter { end, owned } => {
            target(*end)?;
            for r in owned {
                ty(*r)?;
            }
            Ok(())
        }
        Op::HandlerEnter {
            end,
            target: catch,
            error,
        } => {
            target(*end)?;
            target(*catch)?;
            same(ty(*error)?, &T::Error)
        }
        Op::Defer { end, captures } => {
            target(*end)?;
            for r in captures {
                ty(*r)?;
            }
            Ok(())
        }
        Op::Transfer { target: t } => target(*t),
        // Drop is idempotent: it checks bounds, but never reads the slot.
        Op::Drop { src } => {
            ty(*src)?;
            Ok(())
        }
        Op::Constant { dst, value } => require(
            matches!(
                (ty(*dst)?, value),
                (T::Unit, Constant::Unit)
                    | (T::Nullable(_), Constant::Null)
                    | (T::Bool, Constant::Bool(_))
                    | (T::Char, Constant::Char(_))
                    | (T::Int { .. }, Constant::Int(_))
                    | (T::Float { .. }, Constant::Float(_))
                    | (T::String, Constant::String(_))
            ),
            "constant type mismatch",
        ),
        Op::Alias { dst, src } => {
            require(ty(*src)?.is_reference(), "alias requires reference payload")?;
            same(ty(*dst)?, ty(*src)?)
        }
        Op::Copy { dst, src } => same(ty(*dst)?, ty(*src)?),
        Op::Wrap { dst, src } => {
            let T::Nullable(inner) = ty(*dst)? else {
                return Err(err("wrap destination must be nullable", span));
            };
            same(inner, ty(*src)?)
        }
        Op::Unwrap { dst, src } => {
            let T::Nullable(inner) = ty(*src)? else {
                return Err(err("unwrap source must be nullable", span));
            };
            same(ty(*dst)?, inner)
        }
        Op::UnwrapAlias { dst, src } => {
            let T::Nullable(inner) = ty(*src)? else {
                return Err(err("borrowed unwrap source must be nullable", span));
            };
            require(
                inner.is_reference(),
                "borrowed unwrap requires reference payload",
            )?;
            same(ty(*dst)?, inner)
        }
        Op::IsNull { dst, src } => {
            require(
                matches!(ty(*src)?, T::Nullable(_)),
                "isNull source must be nullable",
            )?;
            same(ty(*dst)?, &T::Bool)
        }
        Op::Pop { dst, base } => {
            let T::List { element } = ty(*base)? else {
                return Err(err("pop base must be List", span));
            };
            same(ty(*dst)?, &T::Nullable(element.clone()))
        }
        Op::Get { dst, base, index } => {
            let element = if *ty(*base)? == T::String {
                &T::Char
            } else {
                ty(*base)?
                    .element()
                    .ok_or_else(|| err("get base must be collection or string", span))?
            };
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "get index must be integer",
            )?;
            same(ty(*dst)?, &T::Nullable(Box::new(element.clone())))
        }
        Op::Unary { dst, op, src } => {
            let t = ty(*src)?;
            require(
                match op {
                    UnaryOp::Neg => t.is_numeric(),
                    UnaryOp::Not => matches!(t, T::Bool | T::Int { .. }),
                },
                "invalid unary operand type",
            )?;
            same(ty(*dst)?, t)
        }
        Op::Binary {
            dst,
            op,
            left,
            right,
        } => {
            let t = ty(*left)?;
            same(t, ty(*right)?)?;
            let comparison = matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge);
            let valid = match op {
                B::Eq | B::Ne => true,
                B::Lt | B::Le | B::Gt | B::Ge => t.is_numeric() || matches!(t, T::String | T::Char),
                B::Add => t.is_numeric() || *t == T::String,
                B::Sub | B::Mul | B::Div | B::Rem => t.is_numeric(),
                B::And | B::Or => *t == T::Bool,
                B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr => matches!(t, T::Int { .. }),
            };
            require(valid, "invalid binary operand type")?;
            same(ty(*dst)?, if comparison { &T::Bool } else { t })
        }
        Op::Cast { dst, src } => {
            let (d, s) = (ty(*dst)?, ty(*src)?);
            require(
                d == s
                    || (d.is_numeric() && s.is_numeric())
                    || matches!((s, d), (T::Char, T::Int { .. }) | (T::Int { .. }, T::Char))
                    || matches!((s, d),
                (T::Array { element: a, .. } | T::List { element: a }, T::Slice { element: b }) if a == b),
                "unsupported cast/type mismatch",
            )
        }
        Op::Jump { target: t } => target(*t),
        Op::Branch {
            condition,
            if_true,
            if_false,
        } => {
            same(ty(*condition)?, &T::Bool)?;
            target(*if_true)?;
            target(*if_false)
        }
        Op::Call {
            dst,
            function,
            args,
        } => {
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("call function ID out of bounds", span))?;
            require(
                args.len() == callee.params.len(),
                "call argument count mismatch",
            )?;
            same(ty(*dst)?, &callee.return_type)?;
            for (r, p) in args.iter().zip(&callee.params) {
                same(ty(*r)?, &p.ty)?;
            }
            Ok(())
        }
        Op::Return { src } => same(ty(*src)?, &f.return_type),
        Op::Trap { .. } => Ok(()),
        Op::Array { dst, values } => {
            let T::Array { element, len } = ty(*dst)? else {
                return Err(err("array destination must be array", span));
            };
            require(values.len() == *len, "array element count mismatch")?;
            for r in values {
                same(ty(*r)?, element)?;
            }
            Ok(())
        }
        Op::List { dst, values } => {
            let T::List { element } = ty(*dst)? else {
                return Err(err("list destination must be List", span));
            };
            require(
                values.len() <= MAX_ELEMENTS,
                "list element count exceeds limit",
            )?;
            for r in values {
                same(ty(*r)?, element)?;
            }
            Ok(())
        }
        Op::Push { dst, base, value } => {
            let T::List { element } = ty(*base)? else {
                return Err(err("push base must be List", span));
            };
            same(ty(*value)?, element)?;
            same(ty(*dst)?, &T::Unit)
        }
        Op::Clone { dst, src } => {
            require(ty(*src)?.element().is_some(), "clone requires a collection")?;
            same(ty(*dst)?, ty(*src)?)
        }
        Op::Snapshot { dst, src } => {
            let element = ty(*src)?
                .element()
                .ok_or_else(|| err("snapshot requires a collection", span))?;
            same(
                ty(*dst)?,
                &T::Slice {
                    element: Box::new(element.clone()),
                },
            )
        }
        Op::Index { dst, base, index } => {
            let element = if *ty(*base)? == T::String {
                &T::Char
            } else {
                ty(*base)?
                    .element()
                    .ok_or_else(|| err("index base must be array, slice or string", span))?
            };
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "index must be integer",
            )?;
            same(ty(*dst)?, element)
        }
        Op::StoreIndex { base, index, value } => {
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("store base must be array or slice", span))?;
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "index must be integer",
            )?;
            same(ty(*value)?, element)
        }
        Op::Slice {
            dst,
            base,
            start,
            end,
            inclusive,
        } => {
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("slice base must be array or slice", span))?;
            require(
                matches!(ty(*dst)?, T::Slice { element: e } if e.as_ref() == element),
                "slice destination element type mismatch",
            )?;
            for r in start.iter().chain(end.iter()) {
                require(
                    matches!(ty(*r)?, T::Int { .. }),
                    "slice bounds must be integer",
                )?;
            }
            require(
                !*inclusive || end.is_some(),
                "inclusive slice requires an end",
            )
        }
        Op::Len { dst, base } => {
            require(
                ty(*base)?.element().is_some() || *ty(*base)? == T::String,
                "len base must be array, slice or string",
            )?;
            same(ty(*dst)?, &T::int())
        }
        Op::Builtin { dst, builtin, args } => {
            // Validate bounds even for operands of wrong-arity builtins.
            for r in args {
                ty(*r)?;
            }
            let d = ty(*dst)?;
            let types = args
                .iter()
                .map(|r| ty(*r).cloned())
                .collect::<Result<Vec<_>, _>>()?;
            let result = builtin
                .result_type(&types)
                .map_err(|message| err(message, span))?;
            same(d, &result)
        }
    }
}

pub(crate) fn destination(op: &Op) -> Option<Register> {
    match op {
        Op::ErrorNew { dst, .. }
        | Op::ErrorMessage { dst, .. }
        | Op::ReadText { dst, .. }
        | Op::Constant { dst, .. }
        | Op::Copy { dst, .. }
        | Op::Alias { dst, .. }
        | Op::Wrap { dst, .. }
        | Op::Unwrap { dst, .. }
        | Op::UnwrapAlias { dst, .. }
        | Op::IsNull { dst, .. }
        | Op::Pop { dst, .. }
        | Op::Get { dst, .. }
        | Op::Unary { dst, .. }
        | Op::Binary { dst, .. }
        | Op::Cast { dst, .. }
        | Op::Call { dst, .. }
        | Op::Array { dst, .. }
        | Op::List { dst, .. }
        | Op::Push { dst, .. }
        | Op::Clone { dst, .. }
        | Op::Snapshot { dst, .. }
        | Op::Index { dst, .. }
        | Op::Slice { dst, .. }
        | Op::Len { dst, .. }
        | Op::Builtin { dst, .. } => Some(*dst),
        _ => None,
    }
}
pub(crate) fn reads(op: &Op, mut visit: impl FnMut(Register)) {
    match op {
        Op::ErrorNew { message: src, .. }
        | Op::ErrorMessage { src, .. }
        | Op::ReadText { key: src, .. }
        | Op::Throw { src }
        | Op::Panic { src }
        | Op::Copy { src, .. }
        | Op::Alias { src, .. }
        | Op::Wrap { src, .. }
        | Op::Unwrap { src, .. }
        | Op::UnwrapAlias { src, .. }
        | Op::IsNull { src, .. }
        | Op::Unary { src, .. }
        | Op::Cast { src, .. }
        | Op::Return { src }
        | Op::Clone { src, .. }
        | Op::Snapshot { src, .. } => visit(*src),
        Op::Binary { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        Op::Branch { condition, .. } => visit(*condition),
        Op::Defer { captures: args, .. } | Op::Call { args, .. } | Op::Builtin { args, .. } => {
            for r in args {
                visit(*r);
            }
        }
        Op::Array { values, .. } | Op::List { values, .. } => {
            for r in values {
                visit(*r);
            }
        }
        Op::Push { base, value, .. } => {
            visit(*base);
            visit(*value);
        }
        Op::Index { base, index, .. } | Op::Get { base, index, .. } => {
            visit(*base);
            visit(*index);
        }
        Op::StoreIndex { base, index, value } => {
            visit(*base);
            visit(*index);
            visit(*value);
        }
        Op::Slice {
            base, start, end, ..
        } => {
            visit(*base);
            for r in start.iter().chain(end.iter()) {
                visit(*r);
            }
        }
        Op::Len { base, .. } | Op::Pop { base, .. } => visit(*base),
        _ => {}
    }
}
fn initialization(
    f: &Function,
    flow: &super::control::Flow,
    work: &mut usize,
) -> Result<(), Diagnostic> {
    if f.code.is_empty() {
        return Err(err("reachable function falls off empty code", f.span));
    }
    let words = f.registers.len().div_ceil(64);
    let matrix = words
        .checked_mul(f.code.len())
        .ok_or_else(|| err("CFG size overflow", f.span))?;
    if matrix > MAX_CFG_WORDS {
        return Err(err(
            "CFG initialization matrix exceeds 32 MiB limit",
            f.span,
        ));
    }
    let mut input: Vec<Option<Vec<u64>>> = vec![None; f.code.len()];
    let mut entry = vec![0u64; words];
    for r in 0..f.params.len() {
        entry[r / 64] |= 1u64 << (r % 64);
    }
    input[0] = Some(entry);
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; f.code.len()];
    queued[0] = true;
    while let Some(pc) = queue.pop_front() {
        queued[pc] = false;
        bound(
            work,
            words.max(1),
            MAX_CFG_WORK,
            "CFG analysis work",
            f.span,
        )?;
        // Every queued instruction has an incoming state.
        let Some(state) = input[pc].clone() else {
            return Err(err("invalid CFG state", f.span));
        };
        let mut output = state.clone();
        if let Some(r) = destination(&f.code[pc].op) {
            output[r as usize / 64] |= 1u64 << (r % 64);
        }
        if let Op::Drop { src } = f.code[pc].op {
            output[src as usize / 64] &= !(1u64 << (src % 64));
        }
        for edge in &flow.edges[pc] {
            let successor = edge.target;
            let mut output = if edge.error.is_some() {
                state.clone()
            } else {
                output.clone()
            };
            for &scope in &edge.clear {
                if let Op::ScopeEnter { owned, .. } = &f.code[scope].op {
                    bound(work, owned.len(), MAX_CFG_WORK, "CFG owner work", f.span)?;
                    for &r in owned {
                        output[r as usize / 64] &= !(1u64 << (r % 64));
                    }
                }
            }
            if let Some(r) = edge.error {
                output[r as usize / 64] |= 1u64 << (r % 64);
            }
            if successor >= f.code.len() {
                return Err(err(
                    "reachable code falls off end without return",
                    f.code[pc].span,
                ));
            }
            let changed = match &mut input[successor] {
                None => {
                    input[successor] = Some(output.clone());
                    true
                }
                Some(old) => {
                    let mut changed = false;
                    for (a, b) in old.iter_mut().zip(&output) {
                        let next = *a & *b;
                        changed |= next != *a;
                        *a = next;
                    }
                    changed
                }
            };
            if changed && !queued[successor] {
                queued[successor] = true;
                queue.push_back(successor);
            }
        }
    }
    for (pc, state) in input.iter().enumerate() {
        if let Some(state) = state {
            let mut missing = None;
            reads(&f.code[pc].op, |r| {
                if state[r as usize / 64] & (1u64 << (r % 64)) == 0 {
                    missing = Some(r);
                }
            });
            if let Some(r) = missing {
                return Err(err(
                    format!("register {r} read before initialization at instruction {pc}"),
                    f.code[pc].span,
                ));
            }
        }
    }
    Ok(())
}
