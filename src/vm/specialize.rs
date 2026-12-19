//! Compile-time type substitution for cached register-bytecode instances.
//! No source evaluator participates in specialization or execution.
use crate::ast::*;
use std::collections::BTreeMap;

pub(super) fn ty(value: &Type, bindings: &BTreeMap<String, Type>) -> Type {
    match value {
        Type::Named(name, args) if args.is_empty() && bindings.contains_key(name) => {
            bindings[name].clone()
        }
        Type::Named(name, args) => {
            Type::Named(name.clone(), args.iter().map(|t| ty(t, bindings)).collect())
        }
        Type::Array(t, n) => Type::Array(Box::new(ty(t, bindings)), *n),
        Type::Slice(t) => Type::Slice(Box::new(ty(t, bindings))),
        Type::Nullable(t) => Type::Nullable(Box::new(ty(t, bindings))),
        Type::Function(f) => Type::Function(f.map_types(|t| ty(t, bindings))),
        other => other.clone(),
    }
}
pub(super) fn function(source: &Function, bindings: &BTreeMap<String, Type>) -> Function {
    let mut instance = source.clone();
    instance.generics.clear();
    for parameter in &mut instance.params {
        parameter.ty = ty(&parameter.ty, bindings);
    }
    instance.return_type = ty(&instance.return_type, bindings);
    body(&mut instance.body, bindings);
    instance
}
fn body(statements: &mut [Stmt], bindings: &BTreeMap<String, Type>) {
    for statement in statements {
        match &mut statement.kind {
            StmtKind::Let {
                ty: annotation,
                value,
                ..
            } => {
                if let Some(t) = annotation {
                    *t = ty(t, bindings);
                }
                expr(value, bindings);
            }
            StmtKind::Assign { target, value, .. } => {
                expr(target, bindings);
                expr(value, bindings);
            }
            StmtKind::Expr(value) | StmtKind::Throw(value) => expr(value, bindings),
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    expr(value, bindings);
                }
            }
            StmtKind::TryCatch {
                body: b,
                catch_body,
                ..
            } => {
                body(b, bindings);
                body(catch_body, bindings);
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                expr(condition, bindings);
                body(then_body, bindings);
                body(else_body, bindings);
            }
            StmtKind::While { condition, body: b } => {
                expr(condition, bindings);
                body(b, bindings);
            }
            StmtKind::For {
                iterable, body: b, ..
            } => {
                expr(iterable, bindings);
                body(b, bindings);
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body: b,
            } => {
                for clause in init.iter_mut().chain(step) {
                    body(std::slice::from_mut(clause.as_mut()), bindings);
                }
                if let Some(condition) = condition {
                    expr(condition, bindings);
                }
                body(b, bindings);
            }
            StmtKind::Loop(b) | StmtKind::Block(b) | StmtKind::Scope(b) | StmtKind::Defer(b) => {
                body(b, bindings)
            }
            StmtKind::Match { value, arms } => {
                expr(value, bindings);
                for arm in arms {
                    body(&mut arm.body, bindings);
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}
fn expr(expression: &mut Expr, bindings: &BTreeMap<String, Type>) {
    match &mut expression.kind {
        ExprKind::Array(values) | ExprKind::Vec(values) => {
            for value in values {
                expr(value, bindings);
            }
        }
        ExprKind::Struct { fields, .. } => {
            for (_, value) in fields {
                expr(value, bindings);
            }
        }
        ExprKind::Unary { expr: value, .. } | ExprKind::Try(value) => expr(value, bindings),
        ExprKind::Cast { expr: value, ty: t } => {
            expr(value, bindings);
            *t = ty(t, bindings);
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
            expr(left, bindings);
            expr(right, bindings);
        }
        ExprKind::Call {
            callee,
            type_args,
            args,
        } => {
            expr(callee, bindings);
            for t in type_args {
                *t = ty(t, bindings);
            }
            for arg in args {
                expr(&mut arg.value, bindings);
            }
        }
        ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => expr(base, bindings),
        ExprKind::Index { base, index } => {
            expr(base, bindings);
            expr(index, bindings);
        }
        ExprKind::Range { start, end, .. } => {
            for value in start.iter_mut().chain(end) {
                expr(value, bindings);
            }
        }
        ExprKind::Closure {
            params,
            return_type,
            body: b,
            ..
        } => {
            for p in params {
                p.ty = ty(&p.ty, bindings);
            }
            *return_type = ty(return_type, bindings);
            body(b, bindings);
        }
        ExprKind::Spawn(b) => body(b, bindings),
        _ => {}
    }
}
