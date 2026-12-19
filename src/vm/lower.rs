//! Lower the reachable first-order subset to typed register bytecode.
//! Unsupported is safe for fallback; Invalid identifies malformed compiler state.
use super::ir::{self, Builtin, Constant, Instruction, LowerError, Op, Register, ValueType};
use crate::ast::{self, BinaryOp, Expr, ExprKind, Span, Stmt, StmtKind, Type, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, LowerError>;

pub fn lower(program: &ast::Program, entry: &str) -> Result<ir::Module> {
    let mut cx = Context {
        declarations: BTreeMap::new(),
        unsupported_names: BTreeSet::new(),
        aliases: BTreeMap::new(),
        ids: BTreeMap::new(),
        pending: Vec::new(),
        signatures: Vec::new(),
    };
    for item in &program.items {
        match item {
            ast::Item::Function(f) => {
                if cx.declarations.insert(f.name.clone(), f).is_some() {
                    return Err(LowerError::invalid(
                        format!("duplicate function `{}`", f.name),
                        f.span,
                    ));
                }
            }
            ast::Item::Use(u) => {
                let last = u
                    .path
                    .last()
                    .ok_or_else(|| LowerError::invalid("empty import", u.span))?;
                let alias = u.alias.as_ref().unwrap_or(last);
                if cx.aliases.insert(alias.clone(), u.path.clone()).is_some() {
                    return Err(LowerError::invalid(
                        format!("duplicate import `{alias}`"),
                        u.span,
                    ));
                }
            }
            ast::Item::Struct(s) => {
                cx.unsupported_names.insert(s.name.clone());
            }
            ast::Item::Enum(e) => {
                cx.unsupported_names.insert(e.name.clone());
            }
            ast::Item::Interface(i) => {
                cx.unsupported_names.insert(i.name.clone());
            }
            ast::Item::Impl(_) => {} // Unreachable declarations do not disqualify a module.
        }
    }
    let entry_id = cx.function(entry, Span::default())?;
    if !cx.signatures[entry_id as usize].params.is_empty() {
        return Err(LowerError::invalid(
            "bytecode entry must have no parameters",
            cx.pending[entry_id as usize].span,
        ));
    }
    let mut functions = Vec::new();
    while functions.len() < cx.pending.len() {
        let id = functions.len();
        let source = cx.pending[id].clone();
        let signature = cx.signatures[id].clone();
        functions.push(Builder::new(&mut cx, &source, signature)?.build(&source)?);
    }
    let mut module = ir::Module {
        version: ir::FORMAT_VERSION,
        entry: entry_id,
        functions,
    };
    super::lifetime::optimize(&mut module).map_err(LowerError::Invalid)?;
    Ok(module)
}
#[derive(Clone)]
struct Signature {
    params: Vec<ValueType>,
    ret: ValueType,
}
struct Context<'a> {
    declarations: BTreeMap<String, &'a ast::Function>,
    unsupported_names: BTreeSet<String>,
    aliases: BTreeMap<String, Vec<String>>,
    ids: BTreeMap<String, ir::FunctionId>,
    pending: Vec<ast::Function>,
    signatures: Vec<Signature>,
}
impl<'a> Context<'a> {
    fn function(&mut self, name: &str, span: Span) -> Result<ir::FunctionId> {
        self.instance(name, &BTreeMap::new(), span)
    }
    fn instance(
        &mut self,
        name: &str,
        bindings: &BTreeMap<String, Type>,
        span: Span,
    ) -> Result<ir::FunctionId> {
        let key = if bindings.is_empty() {
            name.to_owned()
        } else {
            format!("{name}${bindings:?}")
        };
        if let Some(id) = self.ids.get(&key) {
            return Ok(*id);
        }
        let declaration = *self
            .declarations
            .get(name)
            .ok_or_else(|| LowerError::invalid(format!("unknown function `{name}`"), span))?;
        if declaration
            .generics
            .iter()
            .any(|g| !bindings.contains_key(&g.name))
        {
            return Err(LowerError::unsupported(
                "generic function needs concrete type arguments for bytecode",
                declaration.span,
            ));
        }
        if self.pending.len() >= 4096 {
            return Err(LowerError::invalid("too many function instances", span));
        }
        let mut f = super::specialize::function(declaration, bindings);
        f.name = key.clone();
        let mut params = Vec::new();
        for p in &f.params {
            if p.mutable {
                return Err(LowerError::unsupported(
                    "mut parameters are not supported by bytecode",
                    p.span,
                ));
            }
            params.push(value_type(&p.ty, p.span)?);
        }
        let ret = value_type(&f.return_type, f.span)?;
        let id = self.pending.len() as ir::FunctionId;
        self.ids.insert(key, id);
        self.pending.push(f);
        self.signatures.push(Signature { params, ret });
        Ok(id)
    }
    fn canonical(&self, path: &[String]) -> String {
        let mut expanded = path.to_vec();
        if let Some(alias) = path.first().and_then(|first| self.aliases.get(first)) {
            expanded = alias
                .iter()
                .cloned()
                .chain(path.iter().skip(1).cloned())
                .collect();
        }
        let name = expanded.join("::");
        name.strip_prefix("std::").unwrap_or(&name).to_owned()
    }
}
fn source_type(ty: &ValueType) -> Type {
    match ty {
        ValueType::Unit => Type::Unit,
        ValueType::Nullable(inner) => Type::Nullable(Box::new(source_type(inner))),
        ValueType::Bool => Type::named("bool"),
        ValueType::Char => Type::named("char"),
        ValueType::String => Type::named("string"),
        ValueType::Error => Type::named("Error"),
        ValueType::Int { bits, signed } => {
            Type::named(format!("{}{bits}", if *signed { "int" } else { "uint" }))
        }
        ValueType::Float { bits } => Type::named(format!("float{bits}")),
        ValueType::List { element } => Type::Named("List".into(), vec![source_type(element)]),
        ValueType::Array { element, len } => Type::Array(Box::new(source_type(element)), *len),
        ValueType::Slice { element } => Type::Slice(Box::new(source_type(element))),
    }
}
fn infer_instance(
    pattern: &Type,
    actual: &ValueType,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
    span: Span,
) -> Result<()> {
    match (pattern, actual) {
        (Type::Named(name, args), _) if args.is_empty() && names.contains(name) => {
            if let Some(existing) = bindings.get(name) {
                if value_type(existing, span)? != *actual {
                    return Err(LowerError::invalid(
                        "conflicting generic instance types",
                        span,
                    ));
                }
            } else {
                bindings.insert(name.clone(), source_type(actual));
            }
        }
        (Type::Nullable(inner), ValueType::Nullable(actual)) => {
            infer_instance(inner, actual, names, bindings, span)?
        }
        (Type::Nullable(inner), actual) => infer_instance(inner, actual, names, bindings, span)?,
        (Type::Named(name, args), ValueType::List { element })
            if name == "List" && args.len() == 1 =>
        {
            infer_instance(&args[0], element, names, bindings, span)?
        }
        (Type::Array(t, n), ValueType::Array { element, len }) if n == len => {
            infer_instance(t, element, names, bindings, span)?
        }
        (
            Type::Slice(t),
            ValueType::Slice { element }
            | ValueType::Array { element, .. }
            | ValueType::List { element },
        ) => infer_instance(t, element, names, bindings, span)?,
        _ => {}
    }
    Ok(())
}
fn valid_scalar_cast(source: &ValueType, target: &ValueType) -> bool {
    (source.is_numeric() && target.is_numeric())
        || matches!(
            (source, target),
            (ValueType::Char, ValueType::Int { .. })
                | (ValueType::Int { .. }, ValueType::Char)
                | (ValueType::Char, ValueType::Char)
        )
}
fn value_type(ty: &Type, span: Span) -> Result<ValueType> {
    Ok(match ty {
        Type::Unit => ValueType::Unit,
        Type::Nullable(inner) => ValueType::Nullable(Box::new(value_type(inner, span)?)),
        Type::Slice(t) => ValueType::Slice {
            element: Box::new(value_type(t, span)?),
        },
        Type::Array(t, len) => ValueType::Array {
            element: Box::new(value_type(t, span)?),
            len: *len,
        },
        Type::Named(n, args) if n == "List" && args.len() == 1 => ValueType::List {
            element: Box::new(value_type(&args[0], span)?),
        },
        Type::Named(n, args) if args.is_empty() => match n.as_str() {
            "int" | "int64" => ValueType::int(),
            "int8" => ValueType::Int {
                bits: 8,
                signed: true,
            },
            "int16" => ValueType::Int {
                bits: 16,
                signed: true,
            },
            "int32" => ValueType::Int {
                bits: 32,
                signed: true,
            },
            "uint8" => ValueType::Int {
                bits: 8,
                signed: false,
            },
            "uint16" => ValueType::Int {
                bits: 16,
                signed: false,
            },
            "uint32" => ValueType::Int {
                bits: 32,
                signed: false,
            },
            "uint64" => ValueType::Int {
                bits: 64,
                signed: false,
            },
            "float" | "float64" => ValueType::float(),
            "float32" => ValueType::Float { bits: 32 },
            "bool" => ValueType::Bool,
            "char" => ValueType::Char,
            "string" => ValueType::String,
            "Error" => ValueType::Error,
            _ => {
                return Err(LowerError::unsupported(
                    format!("type `{n}` is not supported by bytecode"),
                    span,
                ));
            }
        },
        Type::Infer => {
            return Err(LowerError::unsupported(
                "signature/element inference is not supported without a concrete type",
                span,
            ));
        }
        _ => {
            return Err(LowerError::unsupported(
                "generic or dynamic types are not supported by bytecode",
                span,
            ));
        }
    })
}
#[derive(Clone)]
struct Local {
    reg: Register,
    mutable: bool,
}
#[derive(Default)]
struct Scope {
    entry: Option<usize>,
    locals: BTreeMap<String, Local>,
    // Includes hidden iterator snapshots as well as named bindings.
    owned: Vec<Register>,
}
#[derive(Default)]
struct Loop {
    scope_depth: usize,
    breaks: Vec<usize>,
    continues: Vec<usize>,
    reachable_break: bool,
}
struct Builder<'a, 'b> {
    structured: bool,
    cx: &'b mut Context<'a>,
    registers: Vec<ValueType>,
    code: Vec<Instruction>,
    scopes: Vec<Scope>,
    loops: Vec<Loop>,
    ret: ValueType,
    preserve: BTreeSet<Register>,
    refinements: Vec<BTreeMap<Register, ValueType>>,
}
impl<'a, 'b> Builder<'a, 'b> {
    fn new(cx: &'b mut Context<'a>, f: &ast::Function, sig: Signature) -> Result<Self> {
        let mut scope = BTreeMap::new();
        for (i, p) in f.params.iter().enumerate() {
            if scope
                .insert(
                    p.name.clone(),
                    Local {
                        reg: i as Register,
                        // Ordinary parameters may reassign their own value.
                        // Parameter.mutable describes ref mode, not this local.
                        mutable: true,
                    },
                )
                .is_some()
            {
                return Err(LowerError::invalid("duplicate parameter", p.span));
            }
        }
        Ok(Self {
            structured: f.throws || control_body(&f.body),
            cx,
            registers: sig.params,
            code: Vec::new(),
            scopes: vec![Scope {
                entry: None,
                owned: scope.values().map(|local| local.reg).collect(),
                locals: scope,
            }],
            loops: Vec::new(),
            ret: sig.ret,
            refinements: Vec::new(),
            preserve: (0..f.params.len() as Register).collect(),
        })
    }
    fn build(mut self, f: &ast::Function) -> Result<ir::Function> {
        if f.throws {
            self.emit(Op::Throws, f.span);
        }
        let falls = self.block(&f.body, true)?;
        if self.ret == ValueType::Unit {
            // Also gives every exit jump a real instruction target.
            let src = self.constant(ValueType::Unit, Constant::Unit, f.span)?;
            self.release_scopes(0, Some(src), f.span);
            self.emit(Op::Return { src }, f.span);
        } else if falls {
            return Err(LowerError::invalid(
                format!(
                    "nonunit function `{}` may fall through without return",
                    f.name
                ),
                f.span,
            ));
        } else {
            // A closed unreachable sentinel keeps dead exit/short-circuit targets
            // structurally valid without inventing a nonunit return value.
            let target = self.pc();
            self.emit(Op::Jump { target }, f.span);
        }
        Ok(ir::Function {
            name: f.name.clone(),
            params: self.registers[..f.params.len()]
                .iter()
                .cloned()
                .map(|ty| ir::Parameter { ty, mutable: false })
                .collect(),
            return_type: self.ret,
            registers: self.registers,
            code: self.code,
            span: f.span,
            preserve: self.preserve.into_iter().collect(),
        })
    }
    fn alloc(&mut self, ty: ValueType, span: Span) -> Result<Register> {
        let reg = u32::try_from(self.registers.len())
            .map_err(|_| LowerError::invalid("too many registers", span))?;
        self.registers.push(ty);
        if self.structured {
            self.scopes
                .last_mut()
                .expect("allocation scope")
                .owned
                .push(reg);
        }
        Ok(reg)
    }
    fn ty(&self, reg: Register) -> &ValueType {
        &self.registers[reg as usize]
    }
    fn emit(&mut self, op: Op, span: Span) -> usize {
        let pc = self.code.len();
        self.code.push(Instruction { op, span });
        pc
    }
    fn pc(&self) -> u32 {
        self.code.len() as u32
    }
    fn jump(&mut self, span: Span) -> usize {
        self.emit(Op::Jump { target: 0 }, span)
    }
    fn patch_jump(&mut self, at: usize, target: u32) {
        self.code[at].op = if matches!(self.code[at].op, Op::Transfer { .. }) {
            Op::Transfer { target }
        } else {
            Op::Jump { target }
        };
    }
    fn branch(&mut self, condition: Register, span: Span) -> usize {
        self.emit(
            Op::Branch {
                condition,
                if_true: 0,
                if_false: 0,
            },
            span,
        )
    }
    fn patch_branch(&mut self, at: usize, if_true: u32, if_false: u32) {
        let Op::Branch { condition, .. } = self.code[at].op else {
            unreachable!("owned branch patch")
        };
        self.code[at].op = Op::Branch {
            condition,
            if_true,
            if_false,
        };
    }
    fn constant(&mut self, ty: ValueType, value: Constant, span: Span) -> Result<Register> {
        let dst = self.alloc(ty, span)?;
        self.emit(Op::Constant { dst, value }, span);
        Ok(dst)
    }
    fn copy(&mut self, src: Register, span: Span) -> Result<Register> {
        let dst = self.alloc(self.ty(src).clone(), span)?;
        self.emit(Op::Copy { dst, src }, span);
        Ok(dst)
    }
    fn lookup(&self, name: &str) -> Option<Local> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.locals.get(name))
            .cloned()
    }
    fn bind(&mut self, name: &str, reg: Register, mutable: bool, span: Span) -> Result<()> {
        if self
            .scopes
            .last()
            .expect("function scope")
            .locals
            .contains_key(name)
        {
            return Err(LowerError::invalid(
                format!("duplicate local `{name}`"),
                span,
            ));
        }
        // Catch bindings may be allocated before their handler; their lifetime
        // belongs to the catch, not the surrounding scope. All other bindings
        // already have the allocation's lexical owner in structured functions.
        for scope in &mut self.scopes {
            scope.owned.retain(|&r| r != reg);
        }
        let scope = self.scopes.last_mut().expect("function scope");
        scope.locals.insert(name.to_owned(), Local { reg, mutable });
        scope.owned.push(reg);
        self.preserve.insert(reg);
        Ok(())
    }
    fn coerce(
        &mut self,
        src: Register,
        expected: Option<&ValueType>,
        span: Span,
    ) -> Result<Register> {
        let Some(expected) = expected else {
            return Ok(src);
        };
        if self.ty(src) == expected {
            return Ok(src);
        }
        if let ValueType::Nullable(inner) = expected {
            let src = self.coerce(src, Some(inner), span)?;
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::Wrap { dst, src }, span);
            return Ok(dst);
        }
        if let (
            ValueType::Array { element: a, .. } | ValueType::List { element: a },
            ValueType::Slice { element: b },
        ) = (self.ty(src), expected)
            && a == b
        {
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::Cast { dst, src }, span);
            return Ok(dst);
        }
        Err(LowerError::invalid(
            format!(
                "type mismatch: expected {expected:?}, found {:?}",
                self.ty(src)
            ),
            span,
        ))
    }
    fn integer(&self, reg: Register, span: Span) -> Result<()> {
        if matches!(self.ty(reg), ValueType::Int { .. }) {
            Ok(())
        } else {
            Err(LowerError::invalid("integer operand required", span))
        }
    }
    fn binary(
        &mut self,
        op: BinaryOp,
        left: Register,
        right: Register,
        span: Span,
    ) -> Result<Register> {
        use BinaryOp::*;
        if self.ty(left) != self.ty(right) {
            return Err(LowerError::invalid(
                "binary operands have different types",
                span,
            ));
        }
        let ty = self.ty(left);
        let result = match op {
            Eq | Ne => ValueType::Bool,
            Lt | Le | Gt | Ge
                if ty.is_numeric() || matches!(ty, ValueType::String | ValueType::Char) =>
            {
                ValueType::Bool
            }
            And | Or if *ty == ValueType::Bool => ValueType::Bool,
            Add if *ty == ValueType::String => ty.clone(),
            Add | Sub | Mul | Div | Rem if ty.is_numeric() => ty.clone(),
            BitAnd | BitOr | BitXor | Shl | Shr if matches!(ty, ValueType::Int { .. }) => {
                ty.clone()
            }
            _ => return Err(LowerError::invalid("invalid binary operand type", span)),
        };
        let dst = self.alloc(result, span)?;
        self.emit(
            Op::Binary {
                dst,
                op,
                left,
                right,
            },
            span,
        );
        Ok(dst)
    }
    fn local_type(&self, local: &Local) -> &ValueType {
        self.refinements
            .iter()
            .rev()
            .find_map(|frame| frame.get(&local.reg))
            .unwrap_or(self.ty(local.reg))
    }
    fn unwrap(&mut self, src: Register, span: Span) -> Result<Register> {
        let ValueType::Nullable(inner) = self.ty(src) else {
            return Err(LowerError::invalid(
                "checked unwrap requires nullable",
                span,
            ));
        };
        let dst = self.alloc(*inner.clone(), span)?;
        self.emit(Op::Unwrap { dst, src }, span);
        Ok(dst)
    }
    fn local_read(&mut self, local: &Local, snapshot: bool, span: Span) -> Result<Register> {
        let target = self.local_type(local).clone();
        let mut reg = local.reg;
        while *self.ty(reg) != target {
            let ValueType::Nullable(inner) = self.ty(reg) else {
                return Err(LowerError::invalid("invalid local refinement", span));
            };
            if inner.is_reference() {
                let dst = self.alloc(*inner.clone(), span)?;
                self.emit(Op::UnwrapAlias { dst, src: reg }, span);
                reg = dst;
            } else {
                reg = self.unwrap(reg, span)?;
            }
        }
        if snapshot {
            self.copy(reg, span)
        } else {
            Ok(reg)
        }
    }
    // Refinements belong to binding registers, never spelling. Shadowing cannot
    // borrow a different binding's proof; all reads still use checked unwrap.
    fn refine(&self, e: &Expr, truth: bool) -> BTreeMap<Register, ValueType> {
        let mut out = BTreeMap::new();
        if let ExprKind::Binary { op, left, right } = &e.kind {
            if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && truth == (*op == BinaryOp::Ne) {
                let value = if matches!(right.kind, ExprKind::Null) {
                    Some(left)
                } else if matches!(left.kind, ExprKind::Null) {
                    Some(right)
                } else {
                    None
                };
                if let Some(value) = value
                    && let ExprKind::Path(path) = &value.kind
                    && let [name] = path.as_slice()
                    && let Some(local) = self.lookup(name)
                    && let ValueType::Nullable(inner) = self.local_type(&local)
                {
                    out.insert(local.reg, *inner.clone());
                }
            } else if *op == BinaryOp::And && truth {
                out.extend(self.refine(left, true));
                out.extend(self.refine(right, true));
            }
        }
        out
    }
    fn collection_hint(&self, values: &[Expr]) -> Option<ValueType> {
        let ty = values.iter().filter_map(|e| self.operand_hint(e)).next()?;
        Some(
            if values.iter().any(|e| matches!(e.kind, ExprKind::Null))
                && !matches!(ty, ValueType::Nullable(_))
            {
                ValueType::Nullable(Box::new(ty))
            } else {
                ty
            },
        )
    }
    fn operand_hint(&self, e: &Expr) -> Option<ValueType> {
        match &e.kind {
            ExprKind::Vec(values) => Some(ValueType::List {
                element: Box::new(self.collection_hint(values)?),
            }),
            ExprKind::Array(values) => Some(ValueType::Array {
                element: Box::new(self.collection_hint(values)?),
                len: values.len(),
            }),
            ExprKind::Coalesce { left, .. } => {
                let ValueType::Nullable(inner) = self.operand_hint(left)? else {
                    return None;
                };
                Some(*inner)
            }
            ExprKind::Int(_) => Some(ValueType::int()),
            ExprKind::Float(_) => Some(ValueType::float()),
            ExprKind::Bool(_) => Some(ValueType::Bool),
            ExprKind::Char(_) => Some(ValueType::Char),
            ExprKind::String(_) => Some(ValueType::String),
            ExprKind::Path(path) if path.len() == 1 => self
                .lookup(&path[0])
                .map(|local| self.local_type(&local).clone()),
            ExprKind::Cast { ty, .. } => value_type(ty, e.span).ok(),
            ExprKind::Unary { expr, .. } => self.operand_hint(expr),
            ExprKind::Binary { op, left, right } => {
                if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge
                        | BinaryOp::And
                        | BinaryOp::Or
                ) {
                    Some(ValueType::Bool)
                } else if crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right)
                } else {
                    self.operand_hint(left)
                }
            }
            ExprKind::Try(inner) => self.operand_hint(inner),
            ExprKind::Field { name, .. } if name == "message" => Some(ValueType::String),
            ExprKind::SafeField { name, .. } if name == "message" => {
                Some(ValueType::Nullable(Box::new(ValueType::String)))
            }
            ExprKind::Struct { name, .. } if self.cx.canonical(name) == "Error" => {
                Some(ValueType::Error)
            }
            ExprKind::Index { base, .. } => self.operand_hint(base)?.element().cloned(),
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                if let ExprKind::Field { base, name } = &callee.kind {
                    let ty = self.operand_hint(base);
                    match name.as_str() {
                        "message" => return Some(ValueType::String),
                        "len" => return Some(ValueType::int()),
                        "clone" => return ty,
                        "push" => return Some(ValueType::Unit),
                        "pop" | "get" => {
                            let ty = ty?;
                            let element = if ty == ValueType::String {
                                ValueType::Char
                            } else {
                                ty.element()?.clone()
                            };
                            return Some(ValueType::Nullable(Box::new(element)));
                        }
                        _ => {}
                    }
                }
                let path = self.call_path(callee)?;
                let canonical = self.cx.canonical(&path);
                if canonical == "Error" {
                    return Some(ValueType::Error);
                }
                if matches!(canonical.as_str(), "fs::readText" | "resource::readText") {
                    return Some(ValueType::String);
                }
                if path.len() == 1
                    && let Ok(ty) = value_type(&Type::named(&path[0]), e.span)
                    && ty.is_numeric()
                {
                    return Some(ty);
                }
                let declaration = self.cx.declarations.get(&self.cx.canonical(&path))?;
                let names = declaration
                    .generics
                    .iter()
                    .map(|g| g.name.clone())
                    .collect();
                let mut bindings: BTreeMap<_, _> = declaration
                    .generics
                    .iter()
                    .zip(type_args)
                    .map(|(g, ty)| (g.name.clone(), ty.clone()))
                    .collect();
                if let Ok(ty) = value_type(
                    &super::specialize::ty(&declaration.return_type, &bindings),
                    e.span,
                ) {
                    return Some(ty);
                }
                for (param, arg) in declaration.params.iter().zip(args) {
                    if let Some(actual) = self.operand_hint(&arg.value) {
                        infer_instance(&param.ty, &actual, &names, &mut bindings, e.span).ok()?;
                    }
                }
                value_type(
                    &super::specialize::ty(&declaration.return_type, &bindings),
                    e.span,
                )
                .ok()
            }
            _ => None,
        }
    }
    fn expr(&mut self, e: &Expr, expected: Option<&ValueType>) -> Result<Register> {
        let span = e.span;
        // A declared View aliases its receiver's backing, not an Array value
        // snapshot. In narrowed nullable receivers this still checks null first.
        if let Some(ty @ ValueType::Slice { element }) = expected
            && self
                .operand_hint(e)
                .is_some_and(|actual| actual.element() == Some(element.as_ref()))
        {
            let src = self.receiver(e)?;
            return self.coerce(src, Some(ty), span);
        }
        // Literal arithmetic executes at payload width, then wraps exactly once
        // per nullable layer. It must not introduce nullable arithmetic ops.
        if let Some(ty @ ValueType::Nullable(_)) = expected
            && (crate::check::numeric_literal_expr(e)
                || matches!(e.kind, ExprKind::Array(_) | ExprKind::Vec(_)))
        {
            let reg = self.expr(e, Some(ty.payload()))?;
            return self.coerce(reg, expected, span);
        }
        let reg = match &e.kind {
            ExprKind::Int(n) => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Int { .. }))
                    .cloned()
                    .unwrap_or_else(ValueType::int);
                self.int_literal(*n, ty, span)?
            }
            ExprKind::UInt(n) => {
                let ty = ValueType::Int {
                    bits: 64,
                    signed: false,
                };
                if expected.is_none() {
                    // Checked source may obtain context from a method/callable
                    // that this VM cannot represent yet. Do not misclassify that
                    // feature boundary as an invalid user program.
                    return Err(LowerError::unsupported(
                        "uint64 context depends on an unsupported VM expression",
                        span,
                    ));
                }
                if expected != Some(&ty) {
                    return Err(LowerError::invalid(
                        "large positive integer literal requires an explicit uint64 context",
                        span,
                    ));
                }
                self.constant(ty, Constant::Int(*n), span)?
            }
            ExprKind::Float(n) => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Float { .. }))
                    .cloned()
                    .unwrap_or_else(ValueType::float);
                self.constant(ty, Constant::Float(*n), span)?
            }
            ExprKind::Bool(b) => self.constant(ValueType::Bool, Constant::Bool(*b), span)?,
            ExprKind::Char(c) => self.constant(ValueType::Char, Constant::Char(*c), span)?,
            ExprKind::String(s) => {
                self.constant(ValueType::String, Constant::String(s.clone()), span)?
            }
            ExprKind::Unit => self.constant(ValueType::Unit, Constant::Unit, span)?,
            ExprKind::Null => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Nullable(_)))
                    .ok_or_else(|| {
                        LowerError::unsupported("null needs a concrete nullable context", span)
                    })?;
                self.constant(ty.clone(), Constant::Null, span)?
            }
            ExprKind::Coalesce { left, right } => {
                let l = self.expr(left, None)?;
                let ValueType::Nullable(inner) = self.ty(l) else {
                    return Err(LowerError::invalid(
                        "?? requires nullable left operand",
                        span,
                    ));
                };
                let ty = *inner.clone();
                let dst = self.alloc(ty.clone(), span)?;
                let condition = self.alloc(ValueType::Bool, span)?;
                self.emit(
                    Op::IsNull {
                        dst: condition,
                        src: l,
                    },
                    span,
                );
                let branch = self.branch(condition, span);
                let yes = self.pc();
                let r = self.expr(right, Some(&ty))?;
                self.emit(Op::Copy { dst, src: r }, span);
                let skip = self.jump(span);
                let no = self.pc();
                let value = self.unwrap(l, span)?;
                self.emit(Op::Copy { dst, src: value }, span);
                let end = self.pc();
                self.patch_branch(branch, yes, no);
                self.patch_jump(skip, end);
                dst
            }
            ExprKind::Path(path) => {
                if let [name] = path.as_slice()
                    && let Some(local) = self.lookup(name)
                {
                    // Snapshot value reads before later operands/arguments run.
                    self.local_read(&local, true, span)?
                } else if path
                    .iter()
                    .any(|p| matches!(p.as_str(), "None" | "Some" | "Ok" | "Err"))
                {
                    return Err(LowerError::unsupported(
                        "enum values are not supported by bytecode",
                        span,
                    ));
                } else if path
                    .first()
                    .is_some_and(|n| self.cx.unsupported_names.contains(n))
                {
                    return Err(LowerError::unsupported(
                        "enum/namespace values are not supported by bytecode",
                        span,
                    ));
                } else if self.cx.declarations.contains_key(&self.cx.canonical(path)) {
                    return Err(LowerError::unsupported(
                        "first-class functions are not supported by bytecode",
                        span,
                    ));
                } else {
                    return Err(LowerError::invalid(
                        format!("unknown scalar value `{}`", path.join("::")),
                        span,
                    ));
                }
            }
            ExprKind::Array(values) | ExprKind::Vec(values)
                if matches!(e.kind, ExprKind::Array(_))
                    || matches!(expected, Some(ValueType::Array { .. })) =>
            {
                let mut elem = expected
                    .and_then(ValueType::element)
                    .cloned()
                    .or_else(|| self.collection_hint(values));
                let mut regs = Vec::new();
                for value in values {
                    let r = self.expr(value, elem.as_ref())?;
                    if elem.is_none() {
                        elem = Some(self.ty(r).clone());
                    }
                    regs.push(r);
                }
                let elem = elem.ok_or_else(|| {
                    LowerError::unsupported(
                        "empty array needs an element type annotation for bytecode",
                        span,
                    )
                })?;
                let dst = self.alloc(
                    ValueType::Array {
                        element: Box::new(elem),
                        len: values.len(),
                    },
                    span,
                )?;
                self.emit(Op::Array { dst, values: regs }, span);
                dst
            }
            ExprKind::Vec(values) => {
                let mut element = expected
                    .and_then(ValueType::element)
                    .cloned()
                    .or_else(|| self.collection_hint(values));
                let mut registers = Vec::new();
                for value in values {
                    let r = self.expr(value, element.as_ref())?;
                    if element.is_none() {
                        element = Some(self.ty(r).clone());
                    }
                    registers.push(r);
                }
                let element = element.ok_or_else(|| {
                    LowerError::invalid("empty List needs a concrete element type", span)
                })?;
                let dst = self.alloc(
                    ValueType::List {
                        element: Box::new(element),
                    },
                    span,
                )?;
                self.emit(
                    Op::List {
                        dst,
                        values: registers,
                    },
                    span,
                );
                dst
            }
            ExprKind::Unary { op, expr } => {
                if *op == UnaryOp::Neg
                    && let ExprKind::Int(n) = expr.kind
                    && let Some(ty @ ValueType::Int { .. }) = expected
                {
                    let n = n
                        .checked_neg()
                        .ok_or_else(|| LowerError::invalid("negative literal overflow", span))?;
                    return self.int_literal(n, ty.clone(), span);
                }
                let src = self.expr(expr, expected.map(ValueType::payload))?;
                match op {
                    UnaryOp::Neg if self.ty(src).is_numeric() => {}
                    UnaryOp::Not if *self.ty(src) == ValueType::Bool => {}
                    _ => return Err(LowerError::invalid("invalid unary operand type", span)),
                }
                let dst = self.alloc(self.ty(src).clone(), span)?;
                self.emit(Op::Unary { dst, op: *op, src }, span);
                dst
            }
            ExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or),
                left,
                right,
            } => {
                let l = self.expr(left, Some(&ValueType::Bool))?;
                let dst = self.copy(l, span)?;
                let branch = self.branch(l, span);
                let rhs = self.pc();
                self.refinements
                    .push(self.refine(left, *op == BinaryOp::And));
                let r = self.expr(right, Some(&ValueType::Bool))?;
                self.refinements.pop();
                self.emit(Op::Copy { dst, src: r }, span);
                let end = self.pc();
                if *op == BinaryOp::And {
                    self.patch_branch(branch, rhs, end);
                } else {
                    self.patch_branch(branch, end, rhs);
                }
                dst
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinaryOp::Eq | BinaryOp::Ne)
                    && (matches!(left.kind, ExprKind::Null)
                        || matches!(right.kind, ExprKind::Null)) =>
            {
                let value = if matches!(left.kind, ExprKind::Null) {
                    right
                } else {
                    left
                };
                let src = if matches!(value.kind, ExprKind::Null) {
                    self.constant(
                        ValueType::Nullable(Box::new(ValueType::Unit)),
                        Constant::Null,
                        span,
                    )?
                } else {
                    self.expr(value, None)?
                };
                let dst = self.alloc(ValueType::Bool, span)?;
                self.emit(Op::IsNull { dst, src }, span);
                if *op == BinaryOp::Ne {
                    let result = self.alloc(ValueType::Bool, span)?;
                    self.emit(
                        Op::Unary {
                            dst: result,
                            op: UnaryOp::Not,
                            src: dst,
                        },
                        span,
                    );
                    result
                } else {
                    dst
                }
            }
            ExprKind::Binary { op, left, right } => {
                let hint = if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge
                ) {
                    None
                } else {
                    expected.map(ValueType::payload)
                };
                let rhs_hint = if !hint.is_some_and(ValueType::is_numeric)
                    && crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right)
                } else {
                    None
                };
                let l = self.expr(left, rhs_hint.as_ref().or(hint))?;
                let ty = self.ty(l).clone();
                let r = self.expr(right, Some(&ty))?;
                self.binary(*op, l, r, span)?
            }
            ExprKind::Cast { expr, ty } => {
                let ty = value_type(ty, span)?;
                if matches!(ty, ValueType::Array { .. }) {
                    self.expr(expr, Some(&ty))?
                } else {
                    let raw = ValueType::Int {
                        bits: 64,
                        signed: false,
                    };
                    let hint = matches!(expr.kind, ExprKind::UInt(_)).then_some(&raw);
                    let src = self.expr(expr, hint)?;
                    if !valid_scalar_cast(self.ty(src), &ty) {
                        return Err(LowerError::invalid("unsupported scalar conversion", span));
                    }
                    let dst = self.alloc(ty, span)?;
                    self.emit(Op::Cast { dst, src }, span);
                    dst
                }
            }
            ExprKind::Index { base, index } => self.index(base, index, span)?,
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                if args.iter().any(|arg| arg.mutable) {
                    return Err(LowerError::unsupported(
                        "mut call arguments are not supported by bytecode",
                        span,
                    ));
                }
                self.call(callee, type_args, args, span, expected)?
            }
            ExprKind::Struct { name, fields } if self.cx.canonical(name) == "Error" => {
                if fields.len() != 1 || fields[0].0 != "message" {
                    return Err(LowerError::invalid(
                        "standard Error requires message string",
                        span,
                    ));
                }
                let message = self.expr(&fields[0].1, Some(&ValueType::String))?;
                let dst = self.alloc(ValueType::Error, span)?;
                self.emit(Op::ErrorNew { dst, message }, span);
                dst
            }
            ExprKind::SafeField { base, name } if name == "message" => {
                let src = self.expr(base, None)?;
                let dst = self.alloc(ValueType::Nullable(Box::new(ValueType::String)), span)?;
                if let ValueType::Nullable(inner) = self.ty(src) {
                    if **inner != ValueType::Error {
                        return Err(LowerError::unsupported(
                            "custom safe field requires reference layout",
                            span,
                        ));
                    }
                    let null = self.alloc(ValueType::Bool, span)?;
                    self.emit(Op::IsNull { dst: null, src }, span);
                    let branch = self.branch(null, span);
                    let yes = self.pc();
                    self.emit(
                        Op::Constant {
                            dst,
                            value: Constant::Null,
                        },
                        span,
                    );
                    let skip = self.jump(span);
                    let no = self.pc();
                    let payload = self.alloc(ValueType::Error, span)?;
                    self.emit(Op::Unwrap { dst: payload, src }, span);
                    let message = self.alloc(ValueType::String, span)?;
                    self.emit(
                        Op::ErrorMessage {
                            dst: message,
                            src: payload,
                        },
                        span,
                    );
                    self.emit(Op::Wrap { dst, src: message }, span);
                    let end = self.pc();
                    self.patch_branch(branch, yes, no);
                    self.patch_jump(skip, end);
                } else {
                    let message = self.alloc(ValueType::String, span)?;
                    self.emit(Op::ErrorMessage { dst: message, src }, span);
                    self.emit(Op::Wrap { dst, src: message }, span);
                }
                dst
            }
            ExprKind::Try(inner) => self.expr(inner, expected)?,
            ExprKind::Field { base, name } if name == "message" => {
                let src = self.expr(base, Some(&ValueType::Error))?;
                let dst = self.alloc(ValueType::String, span)?;
                self.emit(Op::ErrorMessage { dst, src }, span);
                dst
            }
            ExprKind::Array(_)
            | ExprKind::Struct { .. }
            | ExprKind::Closure { .. }
            | ExprKind::Spawn(_)
            | ExprKind::SafeField { .. }
            | ExprKind::Field { .. }
            | ExprKind::Range { .. } => {
                return Err(LowerError::unsupported(
                    "expression feature is not supported by bytecode",
                    span,
                ));
            }
        };
        self.coerce(reg, expected, span)
    }
    fn int_literal(&mut self, n: i64, ty: ValueType, span: Span) -> Result<Register> {
        let ValueType::Int { bits, signed } = ty else {
            unreachable!("integer literal type")
        };
        let fits = if signed {
            bits == 64 || (n >= -(1_i64 << (bits - 1)) && n < (1_i64 << (bits - 1)))
        } else {
            n >= 0 && (bits == 64 || (n as u64) < (1_u64 << bits))
        };
        if !fits {
            return Err(LowerError::invalid(
                "integer literal does not fit expected type",
                span,
            ));
        }
        self.constant(ty, Constant::Int(n as u64), span)
    }
    // Array receivers must not be Copy'd: slicing and updates refer to backing.
    fn receiver(&mut self, e: &Expr) -> Result<Register> {
        if let ExprKind::Path(path) = &e.kind
            && let [name] = path.as_slice()
            && let Some(local) = self.lookup(name)
        {
            return self.local_read(&local, false, e.span);
        }
        let r = self.expr(e, None)?;
        if matches!(e.kind, ExprKind::Index { .. }) && matches!(self.ty(r), ValueType::Array { .. })
        {
            return Err(LowerError::unsupported(
                "nested array backing projections require a reference opcode",
                e.span,
            ));
        }
        Ok(r)
    }
    fn index(&mut self, base: &Expr, index: &Expr, span: Span) -> Result<Register> {
        let base = self.receiver(base)?;
        let elem = if *self.ty(base) == ValueType::String {
            ValueType::Char
        } else {
            self.ty(base).element().cloned().ok_or_else(|| {
                LowerError::invalid("index base must be an array, slice or string", span)
            })?
        };
        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &index.kind
        {
            if *self.ty(base) == ValueType::String {
                return Err(LowerError::unsupported(
                    "string slicing is not supported",
                    span,
                ));
            }
            if *inclusive && end.is_none() {
                return Err(LowerError::invalid(
                    "inclusive slice needs an end",
                    index.span,
                ));
            }
            let start = start.as_ref().map(|e| self.bound(e)).transpose()?;
            let end = end.as_ref().map(|e| self.bound(e)).transpose()?;
            let dst = self.alloc(
                ValueType::Slice {
                    element: Box::new(elem),
                },
                span,
            )?;
            self.emit(
                Op::Slice {
                    dst,
                    base,
                    start,
                    end,
                    inclusive: *inclusive,
                },
                span,
            );
            Ok(dst)
        } else {
            let index = self.expr(index, None)?;
            self.integer(index, span)?;
            let dst = self.alloc(elem, span)?;
            self.emit(Op::Index { dst, base, index }, span);
            Ok(dst)
        }
    }
    fn bound(&mut self, e: &Expr) -> Result<Register> {
        let src = self.expr(e, None)?;
        self.integer(src, e.span)?;
        if *self.ty(src) == ValueType::int() {
            return Ok(src);
        }
        let dst = self.alloc(ValueType::int(), e.span)?;
        // Reference range endpoints use signed i64, including u64 bit patterns.
        self.emit(Op::Cast { dst, src }, e.span);
        Ok(dst)
    }
    fn call_path(&self, e: &Expr) -> Option<Vec<String>> {
        match &e.kind {
            ExprKind::Path(path) if !path.is_empty() && self.lookup(&path[0]).is_none() => {
                Some(path.clone())
            }
            ExprKind::Field { base, name } => {
                let mut path = self.call_path(base)?;
                path.push(name.clone());
                Some(path)
            }
            _ => None,
        }
    }
    fn call(
        &mut self,
        callee: &Expr,
        type_args: &[Type],
        args: &[ast::Argument],
        span: Span,
        expected: Option<&ValueType>,
    ) -> Result<Register> {
        if let Some(path) = self.call_path(callee) {
            let name = self.cx.canonical(&path);
            if let Some(declaration) = self.cx.declarations.get(&name) {
                if !declaration.generics.is_empty() {
                    return self.generic_call(&name, type_args, args, span);
                }
            }
            if !type_args.is_empty() {
                return Err(LowerError::invalid("unexpected type arguments", span));
            }
            if path.len() == 1
                && matches!(
                    path[0].as_str(),
                    "int"
                        | "int8"
                        | "int16"
                        | "int32"
                        | "int64"
                        | "uint8"
                        | "uint16"
                        | "uint32"
                        | "uint64"
                        | "float"
                        | "float32"
                        | "float64"
                        | "char"
                )
            {
                if args.len() != 1 {
                    return Err(LowerError::invalid(
                        "numeric conversion expects one argument",
                        span,
                    ));
                }
                let raw = ValueType::Int {
                    bits: 64,
                    signed: false,
                };
                let hint = matches!(args[0].value.kind, ExprKind::UInt(_)).then_some(&raw);
                let src = self.expr(&args[0].value, hint)?;
                let ty = value_type(&Type::named(&path[0]), span)?;
                if !valid_scalar_cast(self.ty(src), &ty) {
                    return Err(LowerError::invalid("unsupported scalar conversion", span));
                }
                let dst = self.alloc(ty, span)?;
                self.emit(Op::Cast { dst, src }, span);
                return Ok(dst);
            }
            // The reference path resolver gives declared functions priority
            // over prelude builtins; never silently replace a user function.
            if self.cx.declarations.contains_key(&name) {
                let function = self.cx.function(&name, span)?;
                let sig = self.cx.signatures[function as usize].clone();
                if sig.params.len() != args.len() {
                    return Err(LowerError::invalid("wrong number of call arguments", span));
                }
                let mut regs = Vec::new();
                for (arg, ty) in args.iter().zip(&sig.params) {
                    regs.push(self.expr(&arg.value, Some(ty))?);
                }
                let dst = self.alloc(sig.ret, span)?;
                self.emit(
                    Op::Call {
                        dst,
                        function,
                        args: regs,
                    },
                    span,
                );
                return Ok(dst);
            }
            if matches!(
                name.as_str(),
                "Error" | "fs::readText" | "resource::readText"
            ) {
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "builtin requires one non-ref string argument",
                        span,
                    ));
                }
                let key = self.expr(&args[0].value, Some(&ValueType::String))?;
                let dst = self.alloc(
                    if name == "Error" {
                        ValueType::Error
                    } else {
                        ValueType::String
                    },
                    span,
                )?;
                self.emit(
                    if name == "Error" {
                        Op::ErrorNew { dst, message: key }
                    } else {
                        Op::ReadText {
                            dst,
                            key,
                            resource: name == "resource::readText",
                        }
                    },
                    span,
                );
                return Ok(dst);
            }
            if name == "panic" {
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "panic requires one non-ref argument",
                        span,
                    ));
                }
                let message = self.expr(&args[0].value, None)?;
                // Formatting is typed and performed once by the VM.
                self.emit(Op::Panic { src: message }, span);
                // Panic has bottom type: the following register is never read
                // on a reachable edge but retains its surrounding typed context.
                return self.alloc(expected.cloned().unwrap_or(ValueType::Unit), span);
            }
            if let Some(builtin) = Builtin::from_name(&name) {
                return self.builtin(builtin, args, span);
            }
            if name == "len" {
                if args.len() != 1 {
                    return Err(LowerError::invalid("len requires one argument", span));
                }
                let base = self.expr(&args[0].value, None)?;
                return self.len(base, span);
            }
            let first = name.split("::").next().unwrap_or("");
            if self.cx.unsupported_names.contains(first)
                || matches!(first, "fs" | "resource" | "task" | "List" | "weak" | "Weak")
                || matches!(
                    name.as_str(),
                    "clone" | "panic" | "Some" | "None" | "Ok" | "Err"
                )
            {
                return Err(LowerError::unsupported(
                    format!("call `{name}` is not supported by bytecode"),
                    span,
                ));
            }
            return Err(LowerError::invalid(
                format!("unknown function `{name}`"),
                span,
            ));
        }
        if let ExprKind::Field { base, name } = &callee.kind
            && name == "message"
        {
            if !type_args.is_empty() || !args.is_empty() {
                return Err(LowerError::invalid("message takes no arguments", span));
            }
            let src = self.expr(base, Some(&ValueType::Error))?;
            let dst = self.alloc(ValueType::String, span)?;
            self.emit(Op::ErrorMessage { dst, src }, span);
            return Ok(dst);
        }
        if let ExprKind::Field { base, name } = &callee.kind
            && name == "len"
        {
            if !args.is_empty() {
                return Err(LowerError::invalid("len takes no method arguments", span));
            }
            let base = self.receiver(base)?;
            return self.len(base, span);
        }
        if let ExprKind::Field { base, name } = &callee.kind {
            if name == "pop" || name == "get" {
                if args.len() != usize::from(name == "get") {
                    return Err(LowerError::invalid(
                        "wrong collection method argument count",
                        span,
                    ));
                }
                let base = self.receiver(base)?;
                // Capture the receiver handle before argument effects without
                // making a by-value Array copy (the reference receiver aliases).
                let captured = self.alloc(self.ty(base).clone(), span)?;
                self.emit(
                    Op::Alias {
                        dst: captured,
                        src: base,
                    },
                    span,
                );
                let element = if *self.ty(base) == ValueType::String && name == "get" {
                    ValueType::Char
                } else {
                    self.ty(base)
                        .element()
                        .cloned()
                        .ok_or_else(|| LowerError::invalid("method needs collection", span))?
                };
                if name == "pop" && !matches!(self.ty(base), ValueType::List { .. }) {
                    return Err(LowerError::invalid("pop requires List", span));
                }
                let dst = self.alloc(ValueType::Nullable(Box::new(element)), span)?;
                if name == "pop" {
                    self.emit(
                        Op::Pop {
                            dst,
                            base: captured,
                        },
                        span,
                    );
                } else {
                    let index = self.expr(&args[0].value, None)?;
                    self.integer(index, span)?;
                    self.emit(
                        Op::Get {
                            dst,
                            base: captured,
                            index,
                        },
                        span,
                    );
                }
                return Ok(dst);
            }
            if name == "push" {
                if args.len() != 1 {
                    return Err(LowerError::invalid("push takes one argument", span));
                }
                let base = self.receiver(base)?;
                let ValueType::List { element } = self.ty(base) else {
                    return Err(LowerError::invalid("push requires List", span));
                };
                let element = *element.clone();
                let value = self.expr(&args[0].value, Some(&element))?;
                let dst = self.alloc(ValueType::Unit, span)?;
                self.emit(Op::Push { dst, base, value }, span);
                return Ok(dst);
            }
            if name == "clone" {
                if !args.is_empty() {
                    return Err(LowerError::invalid("clone takes no arguments", span));
                }
                let src = self.receiver(base)?;
                if self.ty(src).element().is_none() {
                    return Err(LowerError::invalid("clone requires collection", span));
                }
                let dst = self.alloc(self.ty(src).clone(), span)?;
                self.emit(Op::Clone { dst, src }, span);
                return Ok(dst);
            }
        }
        Err(LowerError::unsupported(
            "method/indirect calls are not supported by bytecode",
            span,
        ))
    }
    fn generic_call(
        &mut self,
        name: &str,
        type_args: &[Type],
        args: &[ast::Argument],
        span: Span,
    ) -> Result<Register> {
        let declaration = self.cx.declarations[name].clone();
        if args.len() != declaration.params.len()
            || (!type_args.is_empty() && type_args.len() != declaration.generics.len())
        {
            return Err(LowerError::invalid(
                "generic call argument count mismatch",
                span,
            ));
        }
        let names: BTreeSet<_> = declaration
            .generics
            .iter()
            .map(|g| g.name.clone())
            .collect();
        let mut bindings = BTreeMap::new();
        for (generic, t) in declaration.generics.iter().zip(type_args) {
            let concrete = value_type(t, span)?;
            bindings.insert(generic.name.clone(), source_type(&concrete));
        }
        // Resolve contextual arguments (notably null and empty collections)
        // from later type evidence without executing or reordering any operand.
        // Follow the checker's pending-argument ordering using type hints only.
        let mut pending: Vec<_> = declaration.params.iter().zip(args).collect();
        while !pending.is_empty() {
            let index = pending
                .iter()
                .position(|(parameter, argument)| {
                    value_type(
                        &super::specialize::ty(&parameter.ty, &bindings),
                        argument.value.span,
                    )
                    .is_ok()
                        || self.operand_hint(&argument.value).is_some()
                })
                .ok_or_else(|| {
                    LowerError::unsupported(
                        "generic argument context depends on an unsupported expression",
                        span,
                    )
                })?;
            let (parameter, argument) = pending.remove(index);
            let actual = value_type(
                &super::specialize::ty(&parameter.ty, &bindings),
                argument.value.span,
            )
            .ok()
            .or_else(|| self.operand_hint(&argument.value))
            .ok_or_else(|| {
                LowerError::unsupported(
                    "generic argument needs concrete context",
                    argument.value.span,
                )
            })?;
            let unbound = names
                .iter()
                .filter(|name| !bindings.contains_key(*name))
                .cloned()
                .collect();
            infer_instance(
                &parameter.ty,
                &actual,
                &unbound,
                &mut bindings,
                argument.value.span,
            )?;
        }
        let mut registers = Vec::new();
        for (parameter, argument) in declaration.params.iter().zip(args) {
            let hint = value_type(
                &super::specialize::ty(&parameter.ty, &bindings),
                argument.value.span,
            )
            .ok();
            let register = self.expr(&argument.value, hint.as_ref())?;
            infer_instance(
                &parameter.ty,
                self.ty(register),
                &names,
                &mut bindings,
                span,
            )?;
            registers.push(register);
        }
        let function = self.cx.instance(name, &bindings, span)?;
        let signature = self.cx.signatures[function as usize].clone();
        let registers = registers
            .into_iter()
            .zip(&signature.params)
            .map(|(r, ty)| self.coerce(r, Some(ty), span))
            .collect::<Result<Vec<_>>>()?;
        let dst = self.alloc(signature.ret, span)?;
        self.emit(
            Op::Call {
                dst,
                function,
                args: registers,
            },
            span,
        );
        Ok(dst)
    }
    fn len(&mut self, base: Register, span: Span) -> Result<Register> {
        if self.ty(base).element().is_none() && *self.ty(base) != ValueType::String {
            return Err(LowerError::invalid(
                "len requires an array, slice or string",
                span,
            ));
        }
        let dst = self.alloc(ValueType::int(), span)?;
        self.emit(Op::Len { dst, base }, span);
        Ok(dst)
    }
    fn builtin(
        &mut self,
        builtin: Builtin,
        args: &[ast::Argument],
        span: Span,
    ) -> Result<Register> {
        if args.len() != builtin.signature().arity() {
            return Err(LowerError::invalid(
                "wrong number of builtin arguments",
                span,
            ));
        }
        if args.iter().any(|arg| arg.mutable) {
            return Err(LowerError::invalid(
                "builtin does not accept ref arguments",
                span,
            ));
        }
        let mut regs = Vec::new();
        let mut types = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            let hint = builtin.argument_hint(index, types.first());
            let literal = match hint {
                Some(ValueType::Float { bits })
                    if matches!(
                        builtin.signature(),
                        crate::stdlib::Signature::NumericSame(_)
                    ) =>
                {
                    crate::stdlib::float_literal(&arg.value, bits)
                }
                _ => None,
            };
            let reg = self.expr(literal.as_ref().unwrap_or(&arg.value), hint.as_ref())?;
            // Some aggregate constructors return before expr's final coercion.
            // Still require an actual View register at the builtin boundary.
            let reg = self.coerce(reg, hint.as_ref(), arg.value.span)?;
            types.push(self.ty(reg).clone());
            regs.push(reg);
        }
        let result = builtin
            .result_type(&types)
            .map_err(|message| LowerError::invalid(message, span))?;
        let dst = self.alloc(result, span)?;
        self.emit(
            Op::Builtin {
                dst,
                builtin,
                args: regs,
            },
            span,
        );
        Ok(dst)
    }
    fn release_scopes(&mut self, depth: usize, keep: Option<Register>, span: Span) {
        if self.structured {
            return;
        }
        let mut registers: Vec<_> = self.scopes[depth..]
            .iter()
            .flat_map(|scope| scope.owned.iter().copied())
            .filter(|&reg| Some(reg) != keep && self.ty(reg).is_reference())
            .collect();
        // Register allocation order is binding creation order. Release innermost
        // and newest owners first, independent of BTreeMap name ordering.
        registers.sort_unstable_by(|a, b| b.cmp(a));
        registers.dedup();
        for src in registers {
            self.emit(Op::Drop { src }, span);
        }
    }
    fn push_scope(&mut self, mut scope: Scope, span: Span) {
        if self.structured {
            scope.entry = Some(self.emit(
                Op::ScopeEnter {
                    end: 0,
                    owned: vec![],
                },
                span,
            ));
        }
        self.scopes.push(scope);
    }
    fn pop_scope(&mut self, span: Span) {
        let scope = self.scopes.pop().expect("owned lexical scope");
        if let Some(entry) = scope.entry {
            let end = self.emit(Op::ScopeExit, span) as u32;
            let mut owned = scope.owned;
            owned.sort_unstable();
            owned.dedup();
            self.code[entry].op = Op::ScopeEnter { end, owned };
        }
    }
    fn block(&mut self, body: &[Stmt], active: bool) -> Result<bool> {
        self.push_scope(
            Scope::default(),
            body.first().map(|s| s.span).unwrap_or_default(),
        );
        let mut falls = true;
        for stmt in body {
            let next = self.stmt(stmt, active && falls)?;
            falls &= next;
        }
        if falls {
            self.release_scopes(self.scopes.len() - 1, None, Span::default());
        }
        self.pop_scope(Span::default());
        Ok(falls)
    }
    fn stmt(&mut self, s: &Stmt, active: bool) -> Result<bool> {
        let span = s.span;
        match &s.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let expected = ty
                    .as_ref()
                    .filter(|t| **t != Type::Infer)
                    .map(|t| value_type(t, span))
                    .transpose()?;
                let src = self.expr(value, expected.as_ref())?;
                let reg = self.copy(src, span)?;
                // The existing checker conservatively invalidates the previous
                // binding's refinement on shadow declaration. Identify that
                // binding before installing the new one, then invalidate by ID.
                if let Some(shadowed) = self.lookup(name) {
                    for frame in &mut self.refinements {
                        frame.remove(&shadowed.reg);
                    }
                }
                self.bind(name, reg, *mutable, span)?;
                self.preserve.insert(reg);
            }
            StmtKind::Assign { target, op, value } => {
                self.assign(target, *op, value, span)?;
            }
            StmtKind::Expr(e) => {
                self.expr(e, None)?;
            }
            StmtKind::Return(e) => {
                let ty = self.ret.clone();
                let src = if let Some(e) = e {
                    self.expr(e, Some(&ty))?
                } else {
                    let src = self.constant(ValueType::Unit, Constant::Unit, span)?;
                    self.coerce(src, Some(&ty), span)?
                };
                self.release_scopes(0, Some(src), span);
                self.emit(Op::Return { src }, span);
                return Ok(false);
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let c = self.expr(condition, Some(&ValueType::Bool))?;
                let branch = self.branch(c, span);
                let yes = self.pc();
                self.refinements.push(self.refine(condition, true));
                let then_falls = self.block(then_body, active)?;
                self.refinements.pop();
                let skip = then_falls.then(|| self.jump(span));
                let no = self.pc();
                self.refinements.push(self.refine(condition, false));
                let else_falls = self.block(else_body, active)?;
                self.refinements.pop();
                let end = self.pc();
                self.patch_branch(branch, yes, no);
                if let Some(skip) = skip {
                    self.patch_jump(skip, end);
                }
                return Ok(then_falls || else_falls);
            }
            StmtKind::While { condition, body } => {
                let start = self.pc();
                let c = self.expr(condition, Some(&ValueType::Bool))?;
                let branch = self.branch(c, span);
                let yes = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.refinements.push(self.refine(condition, true));
                self.block(body, active)?;
                self.refinements.pop();
                self.emit(Op::Jump { target: start }, span);
                let end = self.pc();
                self.patch_branch(branch, yes, end);
                self.finish_loop(start, end);
            }
            StmtKind::Loop(body) => {
                let start = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.block(body, active)?;
                self.emit(Op::Jump { target: start }, span);
                let end = self.pc();
                let has_break = self.finish_loop(start, end);
                return Ok(has_break);
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                self.push_scope(Scope::default(), span);
                if let Some(init) = init {
                    self.stmt(init, active)?;
                }
                let condition_pc = self.pc();
                let branch = if let Some(condition) = condition {
                    let value = self.expr(condition, Some(&ValueType::Bool))?;
                    Some(self.branch(value, span))
                } else {
                    None
                };
                let body_pc = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.refinements.push(
                    condition
                        .as_ref()
                        .map(|e| self.refine(e, true))
                        .unwrap_or_default(),
                );
                self.block(body, active)?;
                self.refinements.pop();
                let step_pc = self.pc();
                if let Some(step) = step {
                    self.stmt(step, active)?;
                }
                self.emit(
                    Op::Jump {
                        target: condition_pc,
                    },
                    span,
                );
                let exit = self.pc();
                if let Some(branch) = branch {
                    self.patch_branch(branch, body_pc, exit);
                }
                let reachable_break = self.finish_loop(step_pc, exit);
                self.release_scopes(self.scopes.len() - 1, None, span);
                self.pop_scope(span);
                return Ok(condition.is_some() || reachable_break);
            }
            StmtKind::For {
                name,
                iterable,
                body,
            } => {
                self.for_loop(name, iterable, body, active, span)?;
            }
            StmtKind::Break | StmtKind::Continue => {
                if self.loops.is_empty() {
                    return Err(LowerError::invalid("break/continue outside a loop", span));
                }
                let depth = self.loops.last().unwrap().scope_depth;
                self.release_scopes(depth, None, span);
                let jump = if self.structured {
                    self.emit(Op::Transfer { target: 0 }, span)
                } else {
                    self.jump(span)
                };
                let frame = self.loops.last_mut().unwrap();
                if matches!(s.kind, StmtKind::Break) {
                    frame.breaks.push(jump);
                    frame.reachable_break |= active;
                } else {
                    frame.continues.push(jump);
                }
                return Ok(false);
            }
            StmtKind::Block(body) => return self.block(body, active),
            StmtKind::Match { value, arms } => {
                return self.switch(value, arms, active, span);
            }
            StmtKind::Throw(value) => {
                let src = self.expr(value, Some(&ValueType::Error))?;
                self.emit(Op::Throw { src }, value.span);
                return Ok(false);
            }
            StmtKind::TryCatch {
                body,
                error,
                catch_body,
            } => {
                let reg = self.alloc(ValueType::Error, span)?;
                let handler = self.emit(
                    Op::HandlerEnter {
                        end: 0,
                        target: 0,
                        error: reg,
                    },
                    span,
                );
                let yes = self.block(body, active)?;
                let end = self.emit(Op::HandlerExit, span) as u32;
                let skip = self.jump(span);
                let target = self.pc();
                self.push_scope(Scope::default(), span);
                self.bind(error, reg, false, span)?;
                let no = self.block(catch_body, active)?;
                self.pop_scope(span);
                let join = self.pc();
                self.patch_jump(skip, join);
                self.code[handler].op = Op::HandlerEnter {
                    end,
                    target,
                    error: reg,
                };
                return Ok(yes || no);
            }
            StmtKind::Defer(body) => {
                let first_register = self.registers.len() as Register;
                let at = self.emit(
                    Op::Defer {
                        end: 0,
                        captures: vec![],
                    },
                    span,
                );
                self.block(body, true)?;
                let end = self.emit(Op::CleanupEnd, span) as u32;
                let mut captures = BTreeSet::new();
                for i in &self.code[at + 1..end as usize] {
                    super::verify::reads(&i.op, |r| {
                        if r < first_register {
                            captures.insert(r);
                        }
                    });
                    if let Some(r) = super::verify::destination(&i.op) {
                        if r < first_register {
                            captures.insert(r);
                        }
                    }
                }
                self.preserve.extend(captures.iter().copied());
                self.code[at].op = Op::Defer {
                    end,
                    captures: captures.into_iter().collect(),
                };
            }
            StmtKind::Scope(_) => {
                return Err(LowerError::unsupported(
                    "structured concurrency requires the reference engine",
                    span,
                ));
            }
        }
        Ok(true)
    }
    fn switch(
        &mut self,
        value: &Expr,
        arms: &[ast::MatchArm],
        active: bool,
        span: Span,
    ) -> Result<bool> {
        // expr produces a value snapshot (including by-value Array Copy).
        // Own it for the whole decision chain, not the surrounding block:
        // arm exits and nearest-loop transfers must release it as well.
        self.push_scope(Scope::default(), span);
        let value = self.expr(value, None)?;
        let ty = self.ty(value).clone();
        self.scopes.last_mut().unwrap().owned.push(value);
        self.preserve.insert(value);
        let mut open = true;
        let mut bools = [false; 2];
        let mut ints = BTreeSet::new();
        let mut strings = BTreeSet::new();
        let mut exits = Vec::new();
        let mut falls = false;
        for arm in arms {
            // None is an unconditional match. An impossible/duplicate arm is
            // still lowered and validated, but cannot affect active breaks or
            // the switch's fallthrough result.
            let mut possible = open;
            let constant = match &arm.pattern {
                ast::Pattern::Wildcard | ast::Pattern::Binding(_) => None,
                ast::Pattern::Bool(n) if ty == ValueType::Bool => {
                    possible &= !bools[usize::from(*n)];
                    bools[usize::from(*n)] = true;
                    if bools.iter().all(|seen| *seen) {
                        None // The only remaining bool value: no partial exit.
                    } else {
                        Some(Constant::Bool(*n))
                    }
                }
                ast::Pattern::Int(n) if matches!(ty, ValueType::Int { .. }) => {
                    let ValueType::Int { bits, signed } = ty else {
                        unreachable!()
                    };
                    // Check the mathematical range BEFORE constructing the
                    // typed constant; VM constants intentionally wrap to width.
                    let in_range = if signed {
                        let bound = 1i128 << (bits - 1);
                        (-bound..bound).contains(&i128::from(*n))
                    } else {
                        *n >= 0 && u128::from(*n as u64) < (1u128 << bits)
                    };
                    possible &= in_range && ints.insert(*n);
                    Some(Constant::Int(*n as u64))
                }
                ast::Pattern::String(n) if ty == ValueType::String => {
                    possible &= strings.insert(n.clone());
                    Some(Constant::String(n.clone()))
                }
                ast::Pattern::Variant(..) => {
                    return Err(LowerError::unsupported(
                        "enum patterns are not supported by bytecode",
                        arm.span,
                    ));
                }
                _ => return Err(LowerError::invalid("pattern/value type mismatch", arm.span)),
            };
            let mut branch = None;
            let mut skip = None;
            if !possible {
                skip = Some(self.jump(arm.span));
            } else if let Some(constant) = constant {
                let case = self.constant(ty.clone(), constant, arm.span)?;
                let equal = self.binary(BinaryOp::Eq, value, case, arm.span)?;
                branch = Some(self.branch(equal, arm.span));
            } else {
                open = false;
            }
            let yes = self.pc();
            self.push_scope(Scope::default(), arm.span);
            if let ast::Pattern::Binding(name) = &arm.pattern {
                if name != "_" {
                    let binding = self.copy(value, arm.span)?;
                    self.bind(name, binding, false, arm.span)?;
                }
            }
            let arm_falls = self.block(&arm.body, active && possible)?;
            if arm_falls {
                self.release_scopes(self.scopes.len() - 1, None, arm.span);
            }
            self.pop_scope(arm.span);
            if arm_falls {
                exits.push(self.jump(arm.span));
            }
            falls |= possible && arm_falls;
            let no = self.pc();
            if let Some(branch) = branch {
                self.patch_branch(branch, yes, no);
            }
            if let Some(skip) = skip {
                self.patch_jump(skip, no);
            }
        }
        if open {
            self.emit(
                Op::Trap {
                    message: "non-exhaustive match: no arm matched".into(),
                },
                span,
            );
        }
        let end = self.pc();
        for exit in exits {
            self.patch_jump(exit, end);
        }
        // A join target exists even when all arms terminate (dead jumps are
        // structurally checked). Terminals themselves tear down the frame or
        // release the appropriate lexical scopes before their loop jump.
        self.release_scopes(self.scopes.len() - 1, None, span);
        self.pop_scope(Span::default());
        Ok(falls)
    }
    fn finish_loop(&mut self, next: u32, end: u32) -> bool {
        let frame = self.loops.pop().expect("owned loop");
        for jump in frame.breaks {
            self.patch_jump(jump, end);
        }
        for jump in frame.continues {
            self.patch_jump(jump, next);
        }
        frame.reachable_break
    }
    fn assign(
        &mut self,
        target: &Expr,
        op: Option<BinaryOp>,
        value: &Expr,
        span: Span,
    ) -> Result<()> {
        match &target.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                let local = self
                    .lookup(&path[0])
                    .ok_or_else(|| LowerError::invalid("unknown assignment target", target.span))?;
                if !local.mutable {
                    return Err(LowerError::invalid(
                        "assignment needs a var binding",
                        target.span,
                    ));
                }
                let old = op.map(|_| self.copy(local.reg, target.span)).transpose()?;
                let ty = self.ty(local.reg).clone();
                let mut src = self.expr(value, Some(&ty))?;
                if let (Some(op), Some(old)) = (op, old) {
                    src = self.binary(op, old, src, span)?;
                }
                let storage = self.ty(local.reg).clone();
                src = self.coerce(src, Some(&storage), span)?;
                for frame in &mut self.refinements {
                    frame.remove(&local.reg);
                }
                self.emit(
                    Op::Copy {
                        dst: local.reg,
                        src,
                    },
                    span,
                );
            }
            ExprKind::Field { base, name } if name == "message" => {
                // Error is a value layout. Projected writes replace its message
                // in the original place, never mutate another value-copy.
                let (old, place) = match &base.kind {
                    ExprKind::Path(path) if path.len() == 1 => {
                        let local = self
                            .lookup(&path[0])
                            .ok_or_else(|| LowerError::invalid("unknown Error place", span))?;
                        if self.ty(local.reg).payload() != &ValueType::Error {
                            return Err(LowerError::unsupported("custom Error field layout", span));
                        }
                        let old = self.expr(base, Some(&ValueType::Error))?;
                        (old, (Some(local.reg), None))
                    }
                    ExprKind::Index { base, index } => {
                        let base = self.receiver(base)?;
                        if self.ty(base).element() != Some(&ValueType::Error) {
                            return Err(LowerError::unsupported(
                                "custom Error element layout",
                                span,
                            ));
                        }
                        let index = self.expr(index, None)?;
                        let old = self.alloc(ValueType::Error, span)?;
                        self.emit(
                            Op::Index {
                                dst: old,
                                base,
                                index,
                            },
                            span,
                        );
                        (old, (None, Some((base, index))))
                    }
                    _ => {
                        return Err(LowerError::unsupported(
                            "custom Error projection layout",
                            span,
                        ));
                    }
                };
                let message = if let Some(op) = op {
                    let old_message = self.alloc(ValueType::String, span)?;
                    self.emit(
                        Op::ErrorMessage {
                            dst: old_message,
                            src: old,
                        },
                        span,
                    );
                    let right = self.expr(value, Some(&ValueType::String))?;
                    self.binary(op, old_message, right, span)?
                } else {
                    self.expr(value, Some(&ValueType::String))?
                };
                let new = self.alloc(ValueType::Error, span)?;
                self.emit(Op::ErrorNew { dst: new, message }, span);
                if let Some(dst) = place.0 {
                    let storage = self.ty(dst).clone();
                    let src = self.coerce(new, Some(&storage), span)?;
                    self.emit(Op::Copy { dst, src }, span);
                } else if let Some((base, index)) = place.1 {
                    self.emit(
                        Op::StoreIndex {
                            base,
                            index,
                            value: new,
                        },
                        span,
                    );
                }
            }
            ExprKind::Index { base, index } => {
                let base = self.receiver(base)?;
                let ty = self.ty(base).element().cloned().ok_or_else(|| {
                    LowerError::invalid("index storage must be a mutable collection", target.span)
                })?;
                if matches!(index.kind, ExprKind::Range { .. }) {
                    return Err(LowerError::unsupported(
                        "slice-view assignment is not supported by bytecode",
                        target.span,
                    ));
                }
                let index = self.expr(index, None)?;
                self.integer(index, span)?;
                // Check place bounds before RHS effects, even for plain assignment.
                let old = self.alloc(ty.clone(), target.span)?;
                self.emit(
                    Op::Index {
                        dst: old,
                        base,
                        index,
                    },
                    target.span,
                );
                let mut src = self.expr(value, Some(&ty))?;
                if let Some(op) = op {
                    src = self.binary(op, old, src, span)?;
                }
                self.emit(
                    Op::StoreIndex {
                        base,
                        index,
                        value: src,
                    },
                    span,
                );
            }
            _ => {
                return Err(LowerError::unsupported(
                    "assignment projection is not supported by bytecode",
                    target.span,
                ));
            }
        }
        Ok(())
    }
    fn for_loop(
        &mut self,
        name: &str,
        iterable: &Expr,
        body: &[Stmt],
        active: bool,
        span: Span,
    ) -> Result<()> {
        self.push_scope(Scope::default(), span);
        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &iterable.kind
        {
            let Some(end) = end else {
                return Err(LowerError::unsupported(
                    "unbounded for ranges are not supported by bytecode",
                    iterable.span,
                ));
            };
            let first = if let Some(start) = start {
                self.bound(start)?
            } else {
                self.constant(ValueType::int(), Constant::Int(0), span)?
            };
            let end_reg = self.bound(end)?;
            let counter = self.copy(first, span)?;
            self.bind(name, counter, false, span)?;
            let one = self.constant(ValueType::int(), Constant::Int(1), span)?;
            let start_pc = self.pc();
            let cmp = self.binary(
                if *inclusive {
                    BinaryOp::Le
                } else {
                    BinaryOp::Lt
                },
                counter,
                end_reg,
                span,
            )?;
            let branch = self.branch(cmp, span);
            let yes = self.pc();
            self.loops.push(Loop {
                scope_depth: self.scopes.len(),
                ..Loop::default()
            });
            self.block(body, active)?;
            let next = self.pc();
            // Inclusive i64::MAX must stop without a wrapping increment.
            let done_branch = if *inclusive {
                let done = self.binary(BinaryOp::Eq, counter, end_reg, span)?;
                Some(self.branch(done, span))
            } else {
                None
            };
            let increment = self.pc();
            let added = self.binary(BinaryOp::Add, counter, one, span)?;
            self.emit(
                Op::Copy {
                    dst: counter,
                    src: added,
                },
                span,
            );
            self.emit(Op::Jump { target: start_pc }, span);
            let exit = self.pc();
            self.patch_branch(branch, yes, exit);
            if let Some(done) = done_branch {
                self.patch_branch(done, exit, increment);
            }
            self.finish_loop(next, exit);
        } else {
            let mut base = self.expr(iterable, None)?;
            let elem = self.ty(base).element().cloned().ok_or_else(|| {
                LowerError::invalid("for needs finite range or collection", iterable.span)
            })?;
            if matches!(
                self.ty(base),
                ValueType::List { .. } | ValueType::Slice { .. }
            ) {
                let snapshot = self.alloc(
                    ValueType::Slice {
                        element: Box::new(elem.clone()),
                    },
                    span,
                )?;
                self.emit(
                    Op::Snapshot {
                        dst: snapshot,
                        src: base,
                    },
                    span,
                );
                base = snapshot;
            }
            // The snapshot belongs to the iterator scope, including zero-trip
            // loops, break exits and early returns. It survives body continues.
            self.scopes.last_mut().unwrap().owned.push(base);
            self.preserve.insert(base);
            // expr(path) Copy'd the array, including its value elements.
            let len = self.len(base, span)?;
            let counter = self.constant(ValueType::int(), Constant::Int(0), span)?;
            let one = self.constant(ValueType::int(), Constant::Int(1), span)?;
            let item = self.alloc(elem, span)?;
            self.bind(name, item, false, span)?;
            let start = self.pc();
            let cmp = self.binary(BinaryOp::Lt, counter, len, span)?;
            let branch = self.branch(cmp, span);
            let yes = self.pc();
            self.emit(
                Op::Index {
                    dst: item,
                    base,
                    index: counter,
                },
                span,
            );
            self.loops.push(Loop {
                scope_depth: self.scopes.len(),
                ..Loop::default()
            });
            self.block(body, active)?;
            let next = self.pc();
            let added = self.binary(BinaryOp::Add, counter, one, span)?;
            self.emit(
                Op::Copy {
                    dst: counter,
                    src: added,
                },
                span,
            );
            self.emit(Op::Jump { target: start }, span);
            let exit = self.pc();
            self.patch_branch(branch, yes, exit);
            self.finish_loop(next, exit);
        }
        self.release_scopes(self.scopes.len() - 1, None, span);
        self.pop_scope(span);
        Ok(())
    }
}

fn control_body(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Throw(_) | StmtKind::TryCatch { .. } | StmtKind::Defer(_) => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => control_body(then_body) || control_body(else_body),
        StmtKind::CFor { body, .. }
        | StmtKind::While { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Loop(body)
        | StmtKind::Block(body)
        | StmtKind::Scope(body) => control_body(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| control_body(&a.body)),
        _ => false,
    })
}
