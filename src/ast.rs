use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    #[serde(default)]
    pub source: crate::sources::SourceId,
}
impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self {
            start,
            end,
            source: 0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub message: String,
    pub span: Span,
}
impl Diagnostic {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
        }
    }
    pub fn render(&self, name: &str, source: &str) -> String {
        let offset = self.span.start.min(source.len());
        let prefix = source.get(..offset).unwrap_or("");
        let line = prefix.bytes().filter(|b| *b == b'\n').count() + 1;
        let column = prefix.rsplit('\n').next().unwrap_or("").chars().count() + 1;
        format!("{name}:{line}:{column}: error: {}", self.message)
    }
}
impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for Diagnostic {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Type {
    Named(String, Vec<Type>),
    Slice(Box<Type>),
    Array(Box<Type>, usize),
    Unit,
    Infer,
    Dyn(String),
    Nullable(Box<Type>),
    Function(FunctionType),
}
impl Type {
    pub fn named(name: impl Into<String>) -> Self {
        Self::Named(name.into(), vec![])
    }
}
/// A callable signature, independent of its named/anonymous value identity.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct FunctionType {
    pub params: Vec<FunctionParameter>,
    pub return_type: Box<Type>,
    pub throws: bool,
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct FunctionParameter {
    pub ty: Type,
    pub mutable: bool,
}
impl FunctionType {
    pub fn from_function(function: &Function) -> Self {
        Self::from_parts(
            &function.params,
            function.return_type.clone(),
            function.throws,
        )
    }
    pub fn from_parts(params: &[Parameter], return_type: Type, throws: bool) -> Self {
        Self {
            params: params
                .iter()
                .map(|p| FunctionParameter {
                    ty: p.ty.clone(),
                    mutable: p.mutable,
                })
                .collect(),
            return_type: Box::new(return_type),
            throws,
        }
    }
    pub fn map_types(&self, mut map: impl FnMut(&Type) -> Type) -> Self {
        Self {
            params: self
                .params
                .iter()
                .map(|p| FunctionParameter {
                    ty: map(&p.ty),
                    mutable: p.mutable,
                })
                .collect(),
            return_type: Box::new(map(&self.return_type)),
            throws: self.throws,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GenericParam {
    pub name: String,
    pub bounds: Vec<Type>,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Parameter {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub public: bool,
    pub generics: Vec<GenericParam>,
    pub params: Vec<Parameter>,
    pub return_type: Type,
    #[serde(default)]
    pub throws: bool,
    pub body: Vec<Stmt>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FieldDef {
    pub name: String,
    pub ty: Type,
    pub public: bool,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StructDef {
    pub name: String,
    pub public: bool,
    pub generics: Vec<GenericParam>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Variant {
    pub name: String,
    pub payload: Vec<Type>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EnumDef {
    pub name: String,
    pub public: bool,
    pub generics: Vec<GenericParam>,
    pub variants: Vec<Variant>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImplDef {
    pub target: Type,
    pub interface: Option<Type>,
    pub generics: Vec<GenericParam>,
    pub methods: Vec<Function>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InterfaceDef {
    pub name: String,
    pub public: bool,
    pub generics: Vec<GenericParam>,
    pub methods: Vec<Function>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct UseDecl {
    pub path: Vec<String>,
    pub alias: Option<String>,
    pub public: bool,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Item {
    Function(Function),
    Struct(StructDef),
    Enum(EnumDef),
    Impl(ImplDef),
    Interface(InterfaceDef),
    Use(UseDecl),
}
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Program {
    pub items: Vec<Item>,
}

/// Structural identity inside one checked program snapshot. Reassigned before
/// checking imported or deserialized ASTs; neither spans nor addresses are IDs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct NodeId(pub u32);
impl Default for NodeId {
    fn default() -> Self {
        Self(u32::MAX)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Expr {
    #[serde(default)]
    pub id: NodeId,
    pub kind: ExprKind,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ExprKind {
    Int(i64),
    /// Positive integer magnitude above i64::MAX; requires uint64 context.
    UInt(u64),
    Float(f64),
    Bool(bool),
    String(String),
    Char(char),
    Unit,
    Null,
    Path(Vec<String>),
    Array(Vec<Expr>),
    Vec(Vec<Expr>),
    Struct {
        name: Vec<String>,
        fields: Vec<(String, Expr)>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        type_args: Vec<Type>,
        args: Vec<Argument>,
    },
    Field {
        base: Box<Expr>,
        name: String,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Range {
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        inclusive: bool,
    },
    Try(Box<Expr>),
    SafeField {
        base: Box<Expr>,
        name: String,
    },
    Coalesce {
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: Type,
    },
    Closure {
        params: Vec<Parameter>,
        return_type: Type,
        throws: bool,
        body: Vec<Stmt>,
    },
    Spawn(Vec<Stmt>),
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Argument {
    pub value: Expr,
    pub mutable: bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Stmt {
    #[serde(default)]
    pub id: NodeId,
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum StmtKind {
    Let {
        name: String,
        mutable: bool,
        ty: Option<Type>,
        value: Expr,
    },
    Assign {
        target: Expr,
        op: Option<BinaryOp>,
        value: Expr,
    },
    Expr(Expr),
    Return(Option<Expr>),
    Throw(Expr),
    TryCatch {
        body: Vec<Stmt>,
        error: String,
        catch_body: Vec<Stmt>,
    },
    If {
        condition: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        condition: Expr,
        body: Vec<Stmt>,
    },
    For {
        name: String,
        iterable: Expr,
        body: Vec<Stmt>,
    },
    CFor {
        init: Option<Box<Stmt>>,
        condition: Option<Expr>,
        step: Option<Box<Stmt>>,
        body: Vec<Stmt>,
    },
    Loop(Vec<Stmt>),
    Break,
    Continue,
    Block(Vec<Stmt>),
    Scope(Vec<Stmt>),
    Defer(Vec<Stmt>),
    Match {
        value: Expr,
        arms: Vec<MatchArm>,
    },
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    Wildcard,
    Binding(String),
    Variant(Vec<String>, Vec<Pattern>),
    Int(i64),
    Bool(bool),
    String(String),
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}
