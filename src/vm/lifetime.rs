//! Bounded CFG last-use release of non-preserved reference temporaries.
//!
//! Source bindings are preserved until their explicit lexical Drop. This pass
//! does not insert edge blocks: terminal instructions release through frame
//! teardown, and references live on any successor remain untouched.
use super::{ir::*, verify};
use crate::ast::{Diagnostic, Span};
use std::collections::VecDeque;

// The flat liveness matrix is at most 32 MiB. Work is shared across functions
// and includes bitset operations and operand visits, not just queue iterations.
const MAX_WORDS: usize = 4_194_304;
const MAX_WORK: usize = 67_108_864;
const UNTRACKED: usize = usize::MAX;

fn error(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(format!("bytecode lifetime: {}", message.into()), span)
}
fn charge(work: &mut usize, amount: usize, span: Span) -> Result<(), Diagnostic> {
    *work = work
        .checked_add(amount)
        .ok_or_else(|| error("analysis work overflow", span))?;
    if *work > MAX_WORK {
        return Err(error("analysis work exceeds bounded limit", span));
    }
    Ok(())
}
fn reference(ty: &ValueType) -> bool {
    ty.is_reference()
}
fn set(bits: &mut [u64], index: usize) {
    if index != UNTRACKED {
        bits[index / 64] |= 1u64 << (index % 64);
    }
}
fn clear(bits: &mut [u64], index: usize) {
    if index != UNTRACKED {
        bits[index / 64] &= !(1u64 << (index % 64));
    }
}

/// Verify the input before analysis, then insert ordinary counted Drop ops.
/// Successful output is verified as well. Any error leaves the module intact.
/// Re-running is stable: existing immediate Drop runs suppress duplicates.
/// Preservation metadata, register types, function IDs and spans are retained.
pub fn optimize(module: &mut Module) -> Result<(), Diagnostic> {
    verify::verify(module)?;
    let mut work = 0;
    let mut total_code: usize = module.functions.iter().map(|f| f.code.len()).sum();
    let mut replacements = Vec::with_capacity(module.functions.len());
    for f in &module.functions {
        replacements.push(optimize_function(module, f, &mut work, &mut total_code)?);
    }
    if replacements.iter().all(Option::is_none) {
        return Ok(());
    }
    // Keep the original code for rollback without cloning signatures/types.
    for (f, replacement) in module.functions.iter_mut().zip(&mut replacements) {
        if let Some(code) = replacement {
            std::mem::swap(&mut f.code, code);
        }
    }
    if let Err(diagnostic) = verify::verify(module) {
        for (f, original) in module.functions.iter_mut().zip(&mut replacements) {
            if let Some(code) = original {
                std::mem::swap(&mut f.code, code);
            }
        }
        return Err(diagnostic);
    }
    Ok(())
}

fn optimize_function(
    module: &Module,
    f: &Function,
    work: &mut usize,
    total_code: &mut usize,
) -> Result<Option<Vec<Instruction>>, Diagnostic> {
    let mut preserved = vec![false; f.registers.len()];
    for &r in &f.preserve {
        preserved[r as usize] = true; // verified before analysis
    }
    let mut tracked = vec![UNTRACKED; f.registers.len()];
    let mut registers = Vec::new();
    for (r, ty) in f.registers.iter().enumerate() {
        if reference(ty) && !preserved[r] {
            tracked[r] = registers.len();
            registers.push(r as Register);
        }
    }
    if registers.is_empty() {
        return Ok(None);
    }
    let flow = super::control::analyze_edges(module, f)?;
    let count = f.code.len();
    let words = registers.len().div_ceil(64);
    let matrix = count
        .checked_mul(words)
        .ok_or_else(|| error("liveness size overflow", f.span))?;
    if matrix > MAX_WORDS {
        return Err(error("liveness matrix exceeds 32 MiB limit", f.span));
    }
    charge(work, matrix + count, f.span)?;
    let mut live = Vec::new();
    live.try_reserve_exact(matrix)
        .map_err(|_| error("liveness matrix allocation failed", f.span))?;
    live.resize(matrix, 0u64);
    let mut offsets = vec![0usize; count + 1];
    for pc in 0..count {
        for next in flow[pc].iter().map(|e| e.target) {
            // Only unreachable falloff may exist in verified input.
            if next < count {
                offsets[next + 1] += 1;
            }
        }
    }
    for index in 0..count {
        offsets[index + 1] += offsets[index];
    }
    let mut cursor = offsets[..count].to_vec();
    let mut predecessors = vec![0usize; offsets[count]];
    for pc in 0..count {
        for next in flow[pc].iter().map(|e| e.target) {
            if next < count {
                predecessors[cursor[next]] = pc;
                cursor[next] += 1;
            }
        }
    }
    drop(cursor);
    // All instructions (including unreachable ones) participate. Starting at
    // bottom and unioning successors gives a monotone least fixed point.
    let mut queue: VecDeque<_> = (0..count).rev().collect();
    let mut queued = vec![true; count];
    let mut bits = vec![0u64; words];
    while let Some(pc) = queue.pop_front() {
        queued[pc] = false;
        live_out(f, &flow, pc, &live, &mut bits, work)?;
        if let Some(dst) = verify::destination(&f.code[pc].op) {
            clear(&mut bits, tracked[dst as usize]);
        }
        if let Op::Drop { src } = f.code[pc].op {
            clear(&mut bits, tracked[src as usize]);
        }
        let mut operands = 0;
        verify::reads(&f.code[pc].op, |r| {
            operands += 1;
            set(&mut bits, tracked[r as usize]);
        });
        charge(work, operands + words, f.code[pc].span)?;
        let old = &mut live[pc * words..(pc + 1) * words];
        if old != bits.as_slice() {
            old.copy_from_slice(&bits);
            for &previous in &predecessors[offsets[pc]..offsets[pc + 1]] {
                charge(work, 1, f.span)?;
                if !queued[previous] {
                    queued[previous] = true;
                    queue.push_back(previous);
                }
            }
        }
    }

    let mut output: Option<Vec<Instruction>> = None;
    let mut targets: Vec<u32> = Vec::new();
    let mut candidates = vec![0u64; words];
    let mut added = 0usize;
    for (pc, instruction) in f.code.iter().enumerate() {
        // Never append releases after terminals (nor before their operands).
        // An existing Drop has no reads/destination and needs no optimization.
        let skippable = matches!(
            instruction.op,
            Op::ScopeEnter { .. }
                | Op::ScopeExit
                | Op::TaskOwnerEnter { .. }
                | Op::TaskOwnerExit
                | Op::TaskGroupEnter { .. }
                | Op::TaskGroupExit { .. }
                | Op::HandlerEnter { .. }
                | Op::HandlerExit
                | Op::Defer { .. }
                | Op::CleanupEnd
                | Op::Transfer { .. }
                | Op::Throw { .. }
                | Op::Panic { .. }
                | Op::Jump { .. }
                | Op::Branch { .. }
                | Op::Return { .. }
                | Op::Trap { .. }
                | Op::Drop { .. }
        );
        let has_drops = if skippable {
            false
        } else {
            live_out(f, &flow, pc, &live, &mut bits, work)?;
            candidates.fill(0);
            let mut operands = 0;
            verify::reads(&instruction.op, |r| {
                operands += 1;
                set(&mut candidates, tracked[r as usize]);
            });
            if let Some(dst) = verify::destination(&instruction.op) {
                set(&mut candidates, tracked[dst as usize]);
            }
            charge(work, operands + words, instruction.span)?;
            for (candidate, live) in candidates.iter_mut().zip(&bits) {
                *candidate &= !live;
            }
            // Each contiguous existing Drop run is inspected at most once, by its
            // preceding non-Drop instruction. This also makes the pass idempotent.
            for next in &f.code[pc + 1..] {
                let Op::Drop { src } = next.op else { break };
                clear(&mut candidates, tracked[src as usize]);
                charge(work, 1, next.span)?;
            }
            candidates.iter().any(|&mask| mask != 0)
        };
        if has_drops && output.is_none() {
            // Delay the rewrite copy until the first inserted Drop so no-op
            // functions do not temporarily retain a second instruction stream.
            let mut code = Vec::with_capacity(count);
            code.extend(f.code[..pc].iter().cloned());
            targets.reserve(count);
            targets.extend(0..pc as u32);
            output = Some(code);
        }
        if let Some(code) = &mut output {
            targets.push(code.len() as u32);
            code.push(instruction.clone());
        }
        if has_drops {
            let code = output.as_mut().expect("rewrite buffer initialized");
            for (word, &mask) in candidates.iter().enumerate() {
                let mut mask = mask;
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    if count + added >= verify::MAX_CODE || *total_code >= verify::MAX_TOTAL {
                        return Err(error(
                            "inserted Drops exceed bytecode size limit",
                            instruction.span,
                        ));
                    }
                    code.push(Instruction {
                        op: Op::Drop {
                            src: registers[word * 64 + bit],
                        },
                        span: instruction.span,
                    });
                    *total_code += 1;
                    added += 1;
                }
            }
        }
    }
    let Some(mut output) = output else {
        return Ok(None);
    };
    if output.len() == count {
        return Ok(None);
    }
    for instruction in &mut output {
        match &mut instruction.op {
            Op::Jump { target } | Op::Transfer { target } => *target = targets[*target as usize],
            Op::ScopeEnter { end, .. } | Op::Defer { end, .. } => *end = targets[*end as usize],
            Op::TaskOwnerEnter { end } | Op::TaskGroupEnter { end } => {
                *end = targets[*end as usize];
            }
            Op::HandlerEnter { end, target, .. } => {
                *end = targets[*end as usize];
                *target = targets[*target as usize];
            }
            Op::Branch {
                if_true, if_false, ..
            } => {
                *if_true = targets[*if_true as usize];
                *if_false = targets[*if_false as usize];
            }
            _ => {}
        }
    }
    Ok(Some(output))
}

fn live_out(
    f: &Function,
    edges: &[Vec<super::control::Edge>],
    pc: usize,
    live: &[u64],
    bits: &mut [u64],
    work: &mut usize,
) -> Result<(), Diagnostic> {
    bits.fill(0);
    let words = bits.len();
    charge(work, words, f.code[pc].span)?;
    for next in edges[pc].iter().map(|e| e.target) {
        if next < f.code.len() {
            charge(work, words, f.code[pc].span)?;
            for (out, input) in bits.iter_mut().zip(&live[next * words..(next + 1) * words]) {
                *out |= *input;
            }
        }
    }
    Ok(())
}
