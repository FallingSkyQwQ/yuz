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
    pub(crate) fn validate_span(&self, span: Span, fallback: &str) -> Result<(), String> {
        let text = if self.is_empty() && span.source == 0 {
            fallback
        } else {
            &self
                .get(span.source)
                .ok_or_else(|| format!("invalid source identity {}", span.source))?
                .text
        };
        if span.start > span.end
            || span.end > text.len()
            || !text.is_char_boundary(span.start)
            || !text.is_char_boundary(span.end)
        {
            return Err(format!(
                "invalid source span {}..{} for source {}",
                span.start, span.end, span.source
            ));
        }
        Ok(())
    }
    pub(crate) fn validate_program(&self, program: &Program, fallback: &str) -> Result<(), String> {
        for span in program_spans(program) {
            self.validate_span(span, fallback)?;
        }
        Ok(())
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
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                for clause in init.iter_mut().chain(step) {
                    body_spans(std::slice::from_mut(clause.as_mut()), f);
                }
                if let Some(condition) = condition {
                    expr_spans(condition, f);
                }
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
        | ExprKind::UInt(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Char(_)
        | ExprKind::Unit
        | ExprKind::Null
        | ExprKind::Path(_) => {}
    }
}

// An immutable worklist validates serialized programs without cloning their
// values or recursively walking attacker-controlled AST nesting.
enum SourceNode<'a> {
    Function(&'a Function),
    Statement(&'a Stmt),
    Expression(&'a Expr),
    Span(Span),
}
fn program_spans(program: &Program) -> impl Iterator<Item = Span> + '_ {
    let mut nodes = Vec::new();
    for item in &program.items {
        match item {
            Item::Function(f) => nodes.push(SourceNode::Function(f)),
            Item::Struct(s) => {
                nodes.push(SourceNode::Span(s.span));
                nodes.extend(s.fields.iter().map(|field| SourceNode::Span(field.span)));
            }
            Item::Enum(e) => {
                nodes.push(SourceNode::Span(e.span));
                nodes.extend(e.variants.iter().map(|v| SourceNode::Span(v.span)));
            }
            Item::Impl(i) => {
                nodes.push(SourceNode::Span(i.span));
                nodes.extend(i.methods.iter().map(SourceNode::Function));
            }
            Item::Interface(i) => {
                nodes.push(SourceNode::Span(i.span));
                nodes.extend(i.methods.iter().map(SourceNode::Function));
            }
            Item::Use(u) => nodes.push(SourceNode::Span(u.span)),
        }
    }
    std::iter::from_fn(move || {
        let node = nodes.pop()?;
        Some(match node {
            SourceNode::Span(span) => span,
            SourceNode::Function(f) => {
                nodes.extend(f.params.iter().map(|p| SourceNode::Span(p.span)));
                nodes.extend(f.body.iter().map(SourceNode::Statement));
                f.span
            }
            SourceNode::Statement(stmt) => {
                match &stmt.kind {
                    StmtKind::Let { value, .. }
                    | StmtKind::Expr(value)
                    | StmtKind::Throw(value) => nodes.push(SourceNode::Expression(value)),
                    StmtKind::Assign { target, value, .. } => {
                        nodes.push(SourceNode::Expression(target));
                        nodes.push(SourceNode::Expression(value));
                    }
                    StmtKind::Return(value) => {
                        nodes.extend(value.iter().map(SourceNode::Expression));
                    }
                    StmtKind::TryCatch {
                        body, catch_body, ..
                    } => {
                        nodes.extend(body.iter().chain(catch_body).map(SourceNode::Statement));
                    }
                    StmtKind::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        nodes.push(SourceNode::Expression(condition));
                        nodes.extend(then_body.iter().chain(else_body).map(SourceNode::Statement));
                    }
                    StmtKind::While { condition, body } => {
                        nodes.push(SourceNode::Expression(condition));
                        nodes.extend(body.iter().map(SourceNode::Statement));
                    }
                    StmtKind::For { iterable, body, .. } => {
                        nodes.push(SourceNode::Expression(iterable));
                        nodes.extend(body.iter().map(SourceNode::Statement));
                    }
                    StmtKind::CFor {
                        init,
                        condition,
                        step,
                        body,
                    } => {
                        for clause in init.iter().chain(step) {
                            nodes.push(SourceNode::Statement(clause));
                        }
                        if let Some(condition) = condition {
                            nodes.push(SourceNode::Expression(condition));
                        }
                        nodes.extend(body.iter().map(SourceNode::Statement));
                    }
                    StmtKind::Loop(body)
                    | StmtKind::Block(body)
                    | StmtKind::Scope(body)
                    | StmtKind::Defer(body) => nodes.extend(body.iter().map(SourceNode::Statement)),
                    StmtKind::Match { value, arms } => {
                        nodes.push(SourceNode::Expression(value));
                        for arm in arms {
                            nodes.push(SourceNode::Span(arm.span));
                            nodes.extend(arm.body.iter().map(SourceNode::Statement));
                        }
                    }
                    StmtKind::Break | StmtKind::Continue => {}
                }
                stmt.span
            }
            SourceNode::Expression(expr) => {
                match &expr.kind {
                    ExprKind::Array(values) | ExprKind::Vec(values) => {
                        nodes.extend(values.iter().map(SourceNode::Expression))
                    }
                    ExprKind::Struct { fields, .. } => {
                        nodes.extend(fields.iter().map(|(_, v)| SourceNode::Expression(v)))
                    }
                    ExprKind::Unary { expr, .. }
                    | ExprKind::Try(expr)
                    | ExprKind::Cast { expr, .. } => nodes.push(SourceNode::Expression(expr)),
                    ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
                        nodes.push(SourceNode::Expression(left));
                        nodes.push(SourceNode::Expression(right));
                    }
                    ExprKind::Call { callee, args, .. } => {
                        nodes.push(SourceNode::Expression(callee));
                        nodes.extend(args.iter().map(|a| SourceNode::Expression(&a.value)));
                    }
                    ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => {
                        nodes.push(SourceNode::Expression(base))
                    }
                    ExprKind::Index { base, index } => {
                        nodes.push(SourceNode::Expression(base));
                        nodes.push(SourceNode::Expression(index));
                    }
                    ExprKind::Range { start, end, .. } => {
                        nodes.extend(start.iter().chain(end).map(|e| SourceNode::Expression(e)));
                    }
                    ExprKind::Closure { params, body, .. } => {
                        nodes.extend(params.iter().map(|p| SourceNode::Span(p.span)));
                        nodes.extend(body.iter().map(SourceNode::Statement));
                    }
                    ExprKind::Spawn(body) => nodes.extend(body.iter().map(SourceNode::Statement)),
                    _ => {}
                }
                expr.span
            }
        })
    })
}
