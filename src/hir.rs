//! Immutable checked semantic snapshots. Names and spans are for diagnostics;
//! resolution and lifetime identities use structural IDs, never AST addresses.
use crate::ast::*;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SymbolId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct BindingId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RegionId(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Struct,
    Enum,
    Interface,
    Method,
    Field,
    Variant,
}
#[derive(Debug, Clone, PartialEq)]
pub struct Symbol {
    pub id: SymbolId,
    pub name: String,
    pub kind: SymbolKind,
    pub owner: Option<SymbolId>,
    pub index: Option<usize>,
    pub span: Span,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingMode {
    Value,
    Ref,
    Receiver,
}
#[derive(Debug, Clone, PartialEq)]
pub struct Binding {
    pub id: BindingId,
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub mode: BindingMode,
    pub region: RegionId,
    pub declaration: Option<NodeId>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq)]
pub struct Region {
    pub id: RegionId,
    pub parent: Option<RegionId>,
    pub bindings: Vec<BindingId>,
    pub defers: Vec<NodeId>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Resolution {
    Binding(BindingId),
    Symbol(SymbolId),
    Field {
        owner: SymbolId,
        index: usize,
    },
    Variant {
        owner: SymbolId,
        tag: usize,
    },
    InterfaceMethod {
        interface: SymbolId,
        method: SymbolId,
    },
    Builtin(String),
    Indirect,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueCategory {
    Value,
    Location,
    Namespace,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ownership {
    Copy,
    Shared,
    Borrowed,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorEffect {
    Infallible,
    MayThrow,
}
/// A checked storage path, distinct from the type of a narrowed value read.
/// Projection operands are source node IDs and are evaluated exactly once by
/// a backend when it constructs the location; this is not a copied value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Projection {
    NullablePayload,
    Field { owner: SymbolId, index: usize },
    ErrorMessage,
    Index { expression: NodeId },
    Slice { expression: NodeId },
}
#[derive(Debug, Clone, PartialEq)]
pub struct Place {
    pub root: BindingId,
    pub region: RegionId,
    pub storage_type: Type,
    pub projections: Vec<Projection>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaptureMode {
    Copy,
    SharedCell,
    Borrowed,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Capture {
    pub binding: BindingId,
    pub mode: CaptureMode,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedClosure {
    pub region: RegionId,
    pub params: Vec<BindingId>,
    pub captures: Vec<Capture>,
    pub task_body: bool,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedFunction {
    pub region: RegionId,
    pub params: Vec<BindingId>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedMethod {
    pub owner: SymbolId,
    pub target: Type,
    pub owner_generics: Vec<String>,
    pub generics: Vec<String>,
    pub receiver: bool,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedMethodCall {
    pub method: SymbolId,
    pub owner_args: Vec<Type>,
    pub method_args: Vec<Type>,
    /// The implicit receiver, or the explicit first argument of a static-form
    /// instance call. Receiverless static declarations have no receiver node.
    pub receiver: Option<NodeId>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedExpression {
    pub ty: Type,
    pub region: RegionId,
    pub category: ValueCategory,
    pub place: Option<Place>,
    pub ownership: Ownership,
    pub resolution: Option<Resolution>,
    pub generic_args: Vec<Type>,
    pub error_effect: ErrorEffect,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedStructField {
    pub symbol: SymbolId,
    pub name: String,
    pub ty: Type,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedStruct {
    pub name: String,
    pub generics: Vec<String>,
    pub fields: Vec<CheckedStructField>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedEnumVariant {
    pub symbol: SymbolId,
    pub name: String,
    pub payload: Vec<Type>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedEnum {
    pub name: String,
    pub generics: Vec<String>,
    /// Declaration order is the stable discriminant order within a snapshot.
    pub variants: Vec<CheckedEnumVariant>,
}
/// Fully resolved pattern tree. Backends must not infer owners or captures from
/// source spelling, nor confuse same-named bindings in different match arms.
#[derive(Debug, Clone, PartialEq)]
pub enum CheckedPattern {
    Wildcard,
    Binding(BindingId),
    Bool(bool),
    Int(i64),
    String(String),
    Variant {
        owner: SymbolId,
        tag: usize,
        payload: Vec<CheckedPattern>,
    },
}
#[derive(Debug, Clone, PartialEq)]
pub struct StructConstruction {
    pub owner: SymbolId,
    /// Source order, with declaration-layout index and expression identity.
    pub fields: Vec<(usize, NodeId)>,
}
#[derive(Debug, Clone, Default, PartialEq)]
pub struct SemanticModel {
    pub expressions: BTreeMap<NodeId, CheckedExpression>,
    pub bindings: Vec<Binding>,
    pub symbols: Vec<Symbol>,
    pub regions: Vec<Region>,
    pub exhaustive_matches: std::collections::BTreeSet<NodeId>,
    pub statement_regions: BTreeMap<NodeId, RegionId>,
    pub statement_bindings: BTreeMap<NodeId, Vec<BindingId>>,
    pub match_arm_bindings: BTreeMap<(NodeId, usize), Vec<BindingId>>,
    pub functions: BTreeMap<SymbolId, CheckedFunction>,
    pub methods: BTreeMap<SymbolId, CheckedMethod>,
    pub method_calls: BTreeMap<NodeId, CheckedMethodCall>,
    pub closures: BTreeMap<NodeId, CheckedClosure>,
    pub structs: BTreeMap<SymbolId, CheckedStruct>,
    pub enums: BTreeMap<SymbolId, CheckedEnum>,
    pub match_arm_patterns: BTreeMap<(NodeId, usize), CheckedPattern>,
    pub struct_constructions: BTreeMap<NodeId, StructConstruction>,
    pub(crate) symbol_names: BTreeMap<String, SymbolId>,
    type_symbols: BTreeMap<String, SymbolId>,
}
/// Checked AST plus semantic tables is the migration boundary. Tables are
/// produced by the checker itself, not a second approximate inference pass.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckedProgram {
    program: Program,
    semantics: SemanticModel,
}
impl CheckedProgram {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn semantics(&self) -> &SemanticModel {
        &self.semantics
    }
    pub fn into_program(self) -> Program {
        self.program
    }
    pub(crate) fn new(program: Program, semantics: SemanticModel) -> Self {
        Self { program, semantics }
    }
}
impl SemanticModel {
    pub fn region_is_within(&self, mut region: RegionId, ancestor: RegionId) -> bool {
        // Iterative and bounded by actual records, not a host-recursive walk.
        for _ in 0..self.regions.len() {
            if region == ancestor {
                return true;
            }
            let Some(parent) = self.regions.get(region.0 as usize).and_then(|r| r.parent) else {
                return false;
            };
            region = parent;
        }
        false
    }
    pub fn type_symbol(&self, name: &str) -> Option<SymbolId> {
        self.type_symbols.get(name).copied()
    }
    pub fn symbol(&self, name: &str) -> Option<SymbolId> {
        self.symbol_names.get(name).copied()
    }
    fn add_symbol(
        &mut self,
        name: String,
        kind: SymbolKind,
        owner: Option<SymbolId>,
        index: Option<usize>,
        span: Span,
    ) -> Result<SymbolId, Diagnostic> {
        let id = SymbolId(
            u32::try_from(self.symbols.len())
                .map_err(|_| Diagnostic::new("symbol ID overflow", span))?,
        );
        self.symbol_names.insert(name.clone(), id);
        self.symbols.push(Symbol {
            id,
            name,
            kind,
            owner,
            index,
            span,
        });
        Ok(id)
    }
    pub(crate) fn declarations(program: &Program) -> Result<Self, Diagnostic> {
        let mut m = Self::default();
        for item in &program.items {
            let declaration = match item {
                Item::Function(f) => Some((&f.name, SymbolKind::Function, f.span)),
                Item::Struct(s) => Some((&s.name, SymbolKind::Struct, s.span)),
                Item::Enum(e) => Some((&e.name, SymbolKind::Enum, e.span)),
                Item::Interface(i) => Some((&i.name, SymbolKind::Interface, i.span)),
                _ => None,
            };
            if let Some((name, kind, span)) = declaration {
                let id = m.add_symbol(name.clone(), kind, None, None, span)?;
                if matches!(
                    kind,
                    SymbolKind::Struct | SymbolKind::Enum | SymbolKind::Interface
                ) {
                    m.type_symbols.insert(name.clone(), id);
                }
            }
        }
        for item in &program.items {
            match item {
                Item::Struct(s) => {
                    let owner = m.type_symbol(&s.name).expect("collected struct symbol");
                    let mut fields = Vec::new();
                    for (index, field) in s.fields.iter().enumerate() {
                        let symbol = m.add_symbol(
                            format!("{}::{}", s.name, field.name),
                            SymbolKind::Field,
                            Some(owner),
                            Some(index),
                            field.span,
                        )?;
                        fields.push(CheckedStructField {
                            symbol,
                            name: field.name.clone(),
                            ty: field.ty.clone(),
                        });
                    }
                    m.structs.insert(
                        owner,
                        CheckedStruct {
                            name: s.name.clone(),
                            generics: s.generics.iter().map(|g| g.name.clone()).collect(),
                            fields,
                        },
                    );
                }
                Item::Enum(e) => {
                    let owner = m.type_symbol(&e.name).expect("collected enum symbol");
                    let mut variants = Vec::new();
                    for (tag, variant) in e.variants.iter().enumerate() {
                        let symbol = m.add_symbol(
                            format!("{}::{}", e.name, variant.name),
                            SymbolKind::Variant,
                            Some(owner),
                            Some(tag),
                            variant.span,
                        )?;
                        variants.push(CheckedEnumVariant {
                            symbol,
                            name: variant.name.clone(),
                            payload: variant.payload.clone(),
                        });
                    }
                    m.enums.insert(
                        owner,
                        CheckedEnum {
                            name: e.name.clone(),
                            generics: e.generics.iter().map(|g| g.name.clone()).collect(),
                            variants,
                        },
                    );
                }
                Item::Impl(i) => {
                    let owner = match &i.target {
                        Type::Named(n, _) => n.as_str(),
                        _ => continue,
                    };
                    for method in &i.methods {
                        let owner_id = m.type_symbol(owner).expect("collected method owner");
                        let id = m.add_symbol(
                            format!("{owner}::{}", method.name),
                            SymbolKind::Method,
                            Some(owner_id),
                            None,
                            method.span,
                        )?;
                        m.methods.insert(
                            id,
                            CheckedMethod {
                                owner: owner_id,
                                target: i.target.clone(),
                                owner_generics: i.generics.iter().map(|g| g.name.clone()).collect(),
                                generics: method.generics.iter().map(|g| g.name.clone()).collect(),
                                receiver: method.params.first().is_some_and(|p| p.name == "this"),
                            },
                        );
                    }
                }
                Item::Interface(i) => {
                    for method in &i.methods {
                        m.add_symbol(
                            format!("{}::{}", i.name, method.name),
                            SymbolKind::Method,
                            m.type_symbol(&i.name),
                            None,
                            method.span,
                        )?;
                    }
                }
                _ => {}
            }
        }
        Ok(m)
    }
}
pub(crate) fn ownership(ty: &Type) -> Ownership {
    match ty {
        Type::Nullable(inner) => ownership(inner),
        Type::Named(n, _)
            if matches!(
                n.as_str(),
                "List" | "Weak" | "string" | "Error" | "Task" | "__taskThrows"
            ) =>
        {
            Ownership::Shared
        }
        Type::Slice(_) | Type::Function(_) | Type::Dyn(_) => Ownership::Shared,
        _ => Ownership::Copy,
    }
}
/// Rebuild structural node identity in source-item order. Imported sources and
/// synthetic statements may have identical spans; cloning/moving has no effect.
pub(crate) fn identify(program: &mut Program) -> Result<(), Diagnostic> {
    let mut w = Identity { next: 0 };
    for item in &mut program.items {
        match item {
            Item::Function(f) => w.body(&mut f.body, 0)?,
            Item::Impl(i) => {
                for f in &mut i.methods {
                    w.body(&mut f.body, 0)?;
                }
            }
            Item::Interface(i) => {
                for f in &mut i.methods {
                    w.body(&mut f.body, 0)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}
struct Identity {
    next: u32,
}
impl Identity {
    fn id(&mut self, depth: usize, span: Span) -> Result<NodeId, Diagnostic> {
        if depth > 256 {
            return Err(Diagnostic::new(
                "checked AST nesting exceeds safe host traversal depth",
                span,
            ));
        }
        let id = NodeId(self.next);
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| Diagnostic::new("node ID overflow", span))?;
        Ok(id)
    }
    fn body(&mut self, body: &mut [Stmt], depth: usize) -> Result<(), Diagnostic> {
        for s in body {
            self.stmt(s, depth)?;
        }
        Ok(())
    }
    fn stmt(&mut self, s: &mut Stmt, depth: usize) -> Result<(), Diagnostic> {
        s.id = self.id(depth, s.span)?;
        let d = depth + 1;
        match &mut s.kind {
            StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Throw(value) => {
                self.expr(value, d)?
            }
            StmtKind::Assign { target, value, .. } => {
                self.expr(target, d)?;
                self.expr(value, d)?;
            }
            StmtKind::Return(value) => {
                if let Some(v) = value {
                    self.expr(v, d)?;
                }
            }
            StmtKind::TryCatch {
                body, catch_body, ..
            } => {
                self.body(body, d)?;
                self.body(catch_body, d)?;
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.expr(condition, d)?;
                self.body(then_body, d)?;
                self.body(else_body, d)?;
            }
            StmtKind::While { condition, body } => {
                self.expr(condition, d)?;
                self.body(body, d)?;
            }
            StmtKind::For { iterable, body, .. } => {
                self.expr(iterable, d)?;
                self.body(body, d)?;
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                if let Some(s) = init {
                    self.stmt(s, d)?;
                }
                if let Some(e) = condition {
                    self.expr(e, d)?;
                }
                if let Some(s) = step {
                    self.stmt(s, d)?;
                }
                self.body(body, d)?;
            }
            StmtKind::Loop(body)
            | StmtKind::Block(body)
            | StmtKind::Scope(body)
            | StmtKind::Defer(body) => self.body(body, d)?,
            StmtKind::Match { value, arms } => {
                self.expr(value, d)?;
                for arm in arms {
                    self.body(&mut arm.body, d)?;
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
        Ok(())
    }
    fn expr(&mut self, e: &mut Expr, depth: usize) -> Result<(), Diagnostic> {
        e.id = self.id(depth, e.span)?;
        let d = depth + 1;
        match &mut e.kind {
            ExprKind::Array(values) | ExprKind::Vec(values) => {
                for value in values {
                    self.expr(value, d)?;
                }
            }
            ExprKind::Struct { fields, .. } => {
                for (_, value) in fields {
                    self.expr(value, d)?;
                }
            }
            ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } | ExprKind::Try(expr) => {
                self.expr(expr, d)?
            }
            ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
                self.expr(left, d)?;
                self.expr(right, d)?;
            }
            ExprKind::Call { callee, args, .. } => {
                self.expr(callee, d)?;
                for arg in args {
                    self.expr(&mut arg.value, d)?;
                }
            }
            ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => {
                self.expr(base, d)?
            }
            ExprKind::Index { base, index } => {
                self.expr(base, d)?;
                self.expr(index, d)?;
            }
            ExprKind::Range { start, end, .. } => {
                for value in start.iter_mut().chain(end) {
                    self.expr(value, d)?;
                }
            }
            ExprKind::Closure { body, .. } | ExprKind::Spawn(body) => self.body(body, d)?,
            _ => {}
        }
        Ok(())
    }
}
