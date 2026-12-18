//! Source identities survive module linking, bytecode and packaged programs.
use crate::ast::*;
use serde::{Deserialize, Serialize};

pub type SourceId = u32;
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceFile {
    pub name: String,
    pub text: String,
}
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}
impl SourceMap {
    pub fn add(&mut self, name: String, text: String) -> Result<SourceId, String> {
        let id = SourceId::try_from(self.files.len()).map_err(|_| "too many source files")?;
        self.files.push(SourceFile { name, text });
        Ok(id)
    }
    pub fn files(&self) -> impl Iterator<Item = &SourceFile> {
        self.files.iter()
    }
    pub fn get(&self, id: SourceId) -> Option<&SourceFile> {
        self.files.get(id as usize)
    }
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
    pub fn len(&self) -> usize {
        self.files.len()
    }
    pub fn render(&self, diagnostic: &Diagnostic) -> String {
        match self.get(diagnostic.span.source) {
            Some(file) => diagnostic.render(&file.name, &file.text),
            None => format!(
                "error: {} (unknown source {})",
                diagnostic.message, diagnostic.span.source
            ),
        }
    }
}

pub(crate) fn assign(program: &mut Program, source: SourceId) {
    visit(program, &mut |span| span.source = source);
}
/// Walk all source-bearing nodes, including implicit receiver parameters.
pub(crate) fn visit(program: &mut Program, f: &mut impl FnMut(&mut Span)) {
    for item in &mut program.items {
        match item {
            Item::Function(function) => function_spans(function, f),
            Item::Struct(s) => {
                f(&mut s.span);
                for field in &mut s.fields {
                    f(&mut field.span);
                }
            }
            Item::Enum(e) => {
                f(&mut e.span);
                for variant in &mut e.variants {
                    f(&mut variant.span);
                }
            }
            Item::Interface(i) => {
                f(&mut i.span);
                for method in &mut i.methods {
                    function_spans(method, f);
                }
            }
            Item::Impl(i) => {
                f(&mut i.span);
                for method in &mut i.methods {
                    function_spans(method, f);
                }
            }
            Item::Use(u) => f(&mut u.span),
        }
    }
}
fn function_spans(function: &mut Function, f: &mut impl FnMut(&mut Span)) {
    f(&mut function.span);
    for param in &mut function.params {
        f(&mut param.span);
    }
    body_spans(&mut function.body, f);
}
fn body_spans(body: &mut [Stmt], f: &mut impl FnMut(&mut Span)) {
    for stmt in body {
        f(&mut stmt.span);
        match &mut stmt.kind {
            StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Throw(value) => {
                expr_spans(value, f)
            }
            StmtKind::Assign { target, value, .. } => {
                expr_spans(target, f);
                expr_spans(value, f);
            }
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    expr_spans(value, f);
                }
            }
            StmtKind::TryCatch {
                body, catch_body, ..
            } => {
                body_spans(body, f);
                body_spans(catch_body, f);
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                expr_spans(condition, f);
                body_spans(then_body, f);
                body_spans(else_body, f);
            }
            StmtKind::While { condition, body } => {
                expr_spans(condition, f);
                body_spans(body, f);
            }
            StmtKind::For { iterable, body, .. } => {
                expr_spans(iterable, f);
                body_spans(body, f);
            }
            StmtKind::Loop(body)
            | StmtKind::Block(body)
            | StmtKind::Scope(body)
            | StmtKind::Defer(body) => body_spans(body, f),
            StmtKind::Match { value, arms } => {
                expr_spans(value, f);
                for arm in arms {
                    f(&mut arm.span);
                    body_spans(&mut arm.body, f);
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }
}
fn expr_spans(expr: &mut Expr, f: &mut impl FnMut(&mut Span)) {
    f(&mut expr.span);
    match &mut expr.kind {
        ExprKind::Array(values) | ExprKind::Vec(values) => {
            for value in values {
                expr_spans(value, f);
            }
        }
        ExprKind::Struct { fields, .. } => {
            for (_, value) in fields {
                expr_spans(value, f);
            }
        }
        ExprKind::Unary { expr, .. } | ExprKind::Try(expr) | ExprKind::Cast { expr, .. } => {
            expr_spans(expr, f)
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
            expr_spans(left, f);
            expr_spans(right, f);
        }
        ExprKind::Call { callee, args, .. } => {
            expr_spans(callee, f);
            for arg in args {
                expr_spans(&mut arg.value, f);
            }
        }
        ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => expr_spans(base, f),
        ExprKind::Index { base, index } => {
            expr_spans(base, f);
            expr_spans(index, f);
        }
        ExprKind::Range { start, end, .. } => {
            if let Some(start) = start {
                expr_spans(start, f);
            }
            if let Some(end) = end {
                expr_spans(end, f);
            }
        }
        ExprKind::Closure { params, body, .. } => {
            for param in params {
                f(&mut param.span);
            }
            body_spans(body, f);
        }
        ExprKind::Spawn(body) => body_spans(body, f),
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Char(_)
        | ExprKind::Unit
        | ExprKind::Null
        | ExprKind::Path(_) => {}
    }
}
