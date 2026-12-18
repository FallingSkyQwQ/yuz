use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Diagnostic>;
#[derive(Clone)]
struct Binding {
    ty: Type,
    mutable: bool,
}
struct Checker<'a> {
    functions: BTreeMap<String, &'a Function>,
    structs: BTreeMap<String, &'a StructDef>,
    enums: BTreeMap<String, &'a EnumDef>,
    methods: BTreeMap<(String, String), &'a Function>,
    interfaces: BTreeMap<String, &'a InterfaceDef>,
    implementations: BTreeSet<(String, String)>,
    aliases: BTreeMap<String, String>,
    scopes: Vec<BTreeMap<String, Binding>>,
    ret: Type,
    generics: BTreeSet<String>,
    generic_bounds: BTreeMap<String, Vec<Type>>,
    unstable: BTreeSet<String>,
    loops: usize,
    task_scopes: usize,
    throws: bool,
    catch_depth: usize,
    error_calls: usize,
    infer_return: bool,
    refinements: Vec<BTreeMap<String, Type>>,
}
fn err(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(message, span)
}
fn name(ty: &Type) -> &str {
    match ty {
        Type::Named(n, _) => n,
        Type::Dyn(n) => n,
        Type::Slice(_) => "slice",
        Type::Array(_, _) => "array",
        Type::Unit => "()",
        Type::Infer => "_",
        Type::Nullable(_) => "nullable",
    }
}
fn norm(ty: &Type) -> Type {
    match ty {
        Type::Named(n, args) => Type::Named(
            match n.as_str() {
                "int" | "int64" => "i64",
                "int8" => "i8",
                "int16" => "i16",
                "int32" => "i32",
                "uint8" => "u8",
                "uint16" => "u16",
                "uint32" => "u32",
                "uint64" => "u64",
                "float32" => "f32",
                "float64" => "f64",
                "float" => "f64",
                _ => n,
            }
            .to_string(),
            args.iter().map(norm).collect(),
        ),
        Type::Slice(t) => Type::Slice(Box::new(norm(t))),
        Type::Array(t, n) => Type::Array(Box::new(norm(t)), *n),
        Type::Nullable(t) => Type::Nullable(Box::new(norm(t))),
        t => t.clone(),
    }
}
fn compatible(a: &Type, b: &Type) -> bool {
    let (a, b) = (norm(a), norm(b));
    match (&a, &b) {
        (Type::Infer, _) | (_, Type::Infer) => true,
        (Type::Nullable(_), Type::Named(n, _)) if n == "__null" => true,
        (Type::Nullable(e), Type::Nullable(a)) => compatible(e, a),
        (Type::Nullable(e), a) => compatible(e, a),
        (Type::Named(an, aa), Type::Named(bn, ba)) => {
            an == bn && aa.len() == ba.len() && aa.iter().zip(ba).all(|(a, b)| compatible(a, b))
        }
        (Type::Slice(a), Type::Slice(b)) => compatible(a, b),
        (Type::Array(a, n), Type::Array(b, m)) => n == m && compatible(a, b),
        (Type::Slice(a), Type::Array(b, _)) => compatible(a, b),
        (Type::Slice(a), Type::Named(n, args)) if n == "List" && args.len() == 1 => {
            compatible(a, &args[0])
        }
        _ => a == b,
    }
}
fn integer(t: &Type) -> bool {
    matches!(
        name(&norm(t)),
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
    )
}
fn numeric(t: &Type) -> bool {
    integer(t) || matches!(name(&norm(t)), "f32" | "f64")
}
// Nullable annotations give literals a concrete value type, not nullable operands.
fn non_nullable(mut ty: &Type) -> &Type {
    while let Type::Nullable(inner) = ty {
        ty = inner;
    }
    ty
}
fn known_type(ty: &Type) -> bool {
    match ty {
        Type::Infer => false,
        Type::Named(_, args) => args.iter().all(known_type),
        Type::Slice(inner) | Type::Array(inner, _) | Type::Nullable(inner) => known_type(inner),
        _ => true,
    }
}
// A nested literal made only of empty collections cannot supply an element type.
fn needs_element_context(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Array(values) | ExprKind::Vec(values) => values.iter().all(needs_element_context),
        _ => false,
    }
}
fn numeric_literal_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr,
        } => numeric_literal_expr(expr),
        ExprKind::Binary { op, left, right }
            if matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Rem
                    | BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::BitXor
                    | BinaryOp::Shl
                    | BinaryOp::Shr
            ) =>
        {
            numeric_literal_expr(left) && numeric_literal_expr(right)
        }
        _ => false,
    }
}
fn element(t: &Type) -> Option<Type> {
    match t {
        Type::Slice(t) | Type::Array(t, _) => Some(*t.clone()),
        Type::Named(n, a) if n == "List" && a.len() == 1 => Some(a[0].clone()),
        _ => None,
    }
}
fn subst(t: &Type, bindings: &BTreeMap<String, Type>) -> Type {
    match t {
        Type::Named(n, a) if a.is_empty() && bindings.contains_key(n) => bindings[n].clone(),
        Type::Named(n, a) => Type::Named(n.clone(), a.iter().map(|t| subst(t, bindings)).collect()),
        Type::Slice(t) => Type::Slice(Box::new(subst(t, bindings))),
        Type::Array(t, n) => Type::Array(Box::new(subst(t, bindings)), *n),
        Type::Nullable(t) => Type::Nullable(Box::new(subst(t, bindings))),
        t => t.clone(),
    }
}
pub fn check(program: &Program) -> Result<()> {
    let mut c = Checker {
        functions: BTreeMap::new(),
        structs: BTreeMap::new(),
        enums: BTreeMap::new(),
        methods: BTreeMap::new(),
        interfaces: BTreeMap::new(),
        implementations: BTreeSet::new(),
        aliases: BTreeMap::new(),
        scopes: vec![],
        ret: Type::Unit,
        generics: BTreeSet::new(),
        generic_bounds: BTreeMap::new(),
        unstable: BTreeSet::new(),
        loops: 0,
        task_scopes: 0,
        throws: false,
        catch_depth: 0,
        error_calls: 0,
        infer_return: false,
        refinements: vec![],
    };
    let mut names = BTreeSet::new();
    for item in &program.items {
        let declared = match item {
            Item::Function(f) => Some((&f.name, f.span)),
            Item::Struct(s) => Some((&s.name, s.span)),
            Item::Enum(e) => Some((&e.name, e.span)),
            Item::Interface(i) => Some((&i.name, i.span)),
            _ => None,
        };
        if let Some((n, s)) = declared
            && !names.insert(n.clone())
        {
            return Err(err(format!("duplicate declaration `{n}`"), s));
        }
        match item {
            Item::Function(f) => {
                c.functions.insert(f.name.clone(), f);
            }
            Item::Struct(s) => {
                c.structs.insert(s.name.clone(), s);
            }
            Item::Enum(e) => {
                c.enums.insert(e.name.clone(), e);
            }
            Item::Interface(i) => {
                c.interfaces.insert(i.name.clone(), i);
            }
            Item::Use(u) => {
                if let Some(last) = u.path.last() {
                    let alias = u.alias.as_ref().unwrap_or(last).clone();
                    if c.aliases.insert(alias.clone(), u.path.join("::")).is_some() {
                        return Err(err(format!("duplicate import `{alias}`"), u.span));
                    }
                }
            }
            _ => {}
        }
    }
    for item in &program.items {
        if let Item::Impl(i) = item {
            let target = name(&i.target).to_string();
            if !c.structs.contains_key(&target) {
                return Err(err(
                    format!("unknown implementation target `{target}`"),
                    i.span,
                ));
            }
            if let Some(interface) = &i.interface {
                let interface_name = name(interface).to_string();
                let declaration = c.interfaces.get(&interface_name);
                if declaration.is_none() && interface_name != "Error" {
                    return Err(err(format!("unknown interface `{interface_name}`"), i.span));
                }
                if !c
                    .implementations
                    .insert((interface_name.clone(), target.clone()))
                {
                    return Err(err("duplicate interface implementation", i.span));
                }
                if interface_name == "Error" {
                    let method = c
                        .methods
                        .get(&(target.clone(), "message".into()))
                        .ok_or_else(|| err("Error requires message() string", i.span))?;
                    if method.params.len() != 1
                        || !compatible(&Type::named("string"), &method.return_type)
                        || method.throws
                    {
                        return Err(err("Error requires message() string", method.span));
                    }
                }
                for required in declaration.map(|i| i.methods.as_slice()).unwrap_or(&[]) {
                    let method = i
                        .methods
                        .iter()
                        .find(|m| m.name == required.name)
                        .or_else(|| {
                            c.methods
                                .get(&(target.clone(), required.name.clone()))
                                .copied()
                        })
                        .ok_or_else(|| {
                            err(
                                format!("missing interface method `{}`", required.name),
                                i.span,
                            )
                        })?;
                    if method.params.len() != required.params.len()
                        || (method.throws && !required.throws)
                        || !compatible(&method.return_type, &required.return_type)
                        || method.params.iter().zip(&required.params).any(|(a, b)| {
                            a.mutable != b.mutable
                                || (a.name != "this" && !compatible(&a.ty, &b.ty))
                        })
                    {
                        return Err(err(
                            format!("signature mismatch for interface method `{}`", method.name),
                            method.span,
                        ));
                    }
                }
            }
            for m in &i.methods {
                if c.methods
                    .insert((target.clone(), m.name.clone()), m)
                    .is_some()
                {
                    return Err(err(
                        format!("duplicate method `{target}::{}`", m.name),
                        m.span,
                    ));
                }
            }
        }
    }
    for item in &program.items {
        match item {
            Item::Struct(s) => {
                c.generics = s.generics.iter().map(|g| g.name.clone()).collect();
                let mut fields = BTreeSet::new();
                for f in &s.fields {
                    if !fields.insert(&f.name) {
                        return Err(err("duplicate struct field", f.span));
                    }
                    c.valid_type(&f.ty, f.span)?;
                }
            }
            Item::Enum(e) => {
                c.generics = e.generics.iter().map(|g| g.name.clone()).collect();
                let mut variants = BTreeSet::new();
                for v in &e.variants {
                    if !variants.insert(&v.name) {
                        return Err(err("duplicate enum variant", v.span));
                    }
                    for t in &v.payload {
                        c.valid_type(t, v.span)?;
                    }
                }
            }
            Item::Function(f) => c.function(f, None)?,
            Item::Impl(i) => {
                for f in &i.methods {
                    c.function(f, Some(&i.target))?;
                }
            }
            Item::Interface(i) => {
                c.generics = i.generics.iter().map(|g| g.name.clone()).collect();
                for f in &i.methods {
                    for p in &f.params {
                        if p.name != "this" {
                            c.valid_type(&p.ty, p.span)?;
                        }
                    }
                    c.valid_type(&f.return_type, f.span)?;
                }
            }
            Item::Use(_) => {}
        }
    }
    Ok(())
}
impl Checker<'_> {
    fn addressable(&self, e: &Expr) -> Result<()> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => {
                self.lookup(&p[0], e.span)?;
            }
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.addressable(base)?
            }
            _ => return Err(err("temporary storage cannot be modified", e.span)),
        }
        Ok(())
    }
    fn failure(&self, span: Span, call: bool) -> Result<()> {
        if call && self.error_calls == 0 && self.catch_depth == 0 {
            return Err(err("fallible call requires try or try/catch", span));
        }
        if !self.throws && self.catch_depth == 0 {
            return Err(err("error propagation requires throws", span));
        }
        Ok(())
    }
    fn field_type(&self, t: &Type, field: &str, span: Span) -> Result<Type> {
        let d = self
            .structs
            .get(name(t))
            .ok_or_else(|| err("field access requires a non-null struct", span))?;
        let f = d
            .fields
            .iter()
            .find(|f| f.name == field)
            .ok_or_else(|| err("unknown field", span))?;
        let args = if let Type::Named(_, args) = t {
            args.clone()
        } else {
            vec![]
        };
        let bindings = d
            .generics
            .iter()
            .zip(args)
            .map(|(g, t)| (g.name.clone(), t))
            .collect();
        Ok(subst(&f.ty, &bindings))
    }
    fn refine(&self, e: &Expr, truth: bool) -> BTreeMap<String, Type> {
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
                if let Some(value) = value {
                    if let ExprKind::Path(p) = &value.kind {
                        if p.len() == 1 && !self.unstable.contains(&p[0]) {
                            if let Ok(Binding {
                                ty: Type::Nullable(t),
                                ..
                            }) = self.lookup(&p[0], value.span)
                            {
                                out.insert(p[0].clone(), *t);
                            }
                        }
                    }
                }
            } else if *op == BinaryOp::And && truth {
                out.extend(self.refine(left, true));
                out.extend(self.refine(right, true));
            }
        }
        out
    }
    fn closure(
        &mut self,
        params: &[Parameter],
        ret: &Type,
        throws: bool,
        body: &[Stmt],
        hint: Option<&Type>,
        span: Span,
    ) -> Result<Type> {
        let hints = if let Some(Type::Named(n, a)) = hint {
            if n == "__closure" { a.clone() } else { vec![] }
        } else {
            vec![]
        };
        let saved = (
            self.ret.clone(),
            self.throws,
            self.catch_depth,
            self.error_calls,
            self.infer_return,
            self.loops,
            self.refinements.clone(),
        );
        self.ret = if *ret == Type::Infer {
            hints.last().cloned().unwrap_or(Type::Infer)
        } else {
            ret.clone()
        };
        self.infer_return = self.ret == Type::Infer;
        self.throws = true;
        self.catch_depth = 0;
        self.error_calls = 0;
        self.loops = 0;
        self.refinements.clear();
        self.scopes.push(BTreeMap::new());
        let mut types = vec![];
        for (i, p) in params.iter().enumerate() {
            let t = if p.ty == Type::Infer {
                hints
                    .get(i)
                    .filter(|_| i + 1 < hints.len())
                    .cloned()
                    .ok_or_else(|| err("anonymous parameter needs a type context", p.span))?
            } else {
                self.valid_type(&p.ty, p.span)?;
                p.ty.clone()
            };
            types.push(t.clone());
            self.scopes.last_mut().unwrap().insert(
                p.name.clone(),
                Binding {
                    ty: t,
                    mutable: true,
                },
            );
        }
        self.block(body)?;
        if self.ret == Type::Infer {
            self.ret = Type::Unit;
        }
        if self.ret != Type::Unit && !returns(body) {
            return Err(err("anonymous function must return on every path", span));
        }
        types.push(self.ret.clone());
        self.scopes.pop();
        (
            self.ret,
            self.throws,
            self.catch_depth,
            self.error_calls,
            self.infer_return,
            self.loops,
            self.refinements,
        ) = saved;
        Ok(Type::Named(
            if throws || body_fallible(body) {
                "__closureThrows"
            } else {
                "__closure"
            }
            .into(),
            types,
        ))
    }

    fn valid_type(&self, t: &Type, s: Span) -> Result<()> {
        match t {
            Type::Named(n, a) => {
                let arity = match n.as_str() {
                    "List" | "Task" | "Weak" => Some(1),
                    "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32"
                    | "uint64" | "int" | "float" | "float32" | "float64" | "bool" | "string"
                    | "char" | "Error" => Some(0),
                    _ => self
                        .structs
                        .get(n)
                        .map(|s| s.generics.len())
                        .or_else(|| self.enums.get(n).map(|e| e.generics.len()))
                        .or_else(|| self.interfaces.get(n).map(|i| i.generics.len()))
                        .or_else(|| {
                            if self.generics.contains(n) {
                                Some(0)
                            } else {
                                None
                            }
                        }),
                };
                let count = arity.ok_or_else(|| err(format!("unknown type `{n}`"), s))?;
                if a.len() != count {
                    return Err(err(format!("type `{n}` expects {count} type arguments"), s));
                }
                if n == "Weak"
                    && a.len() == 1
                    && !matches!(&a[0], Type::Slice(_) | Type::Named(_, _))
                {
                    return Err(err("Weak target must be a managed value", s));
                }
                if n == "Weak" && matches!(&a[0],Type::Named(n,_)if n!="List") {
                    return Err(err("Weak target must be List or View", s));
                }
                for a in a {
                    self.valid_type(a, s)?;
                }
            }
            Type::Slice(t) | Type::Array(t, _) | Type::Nullable(t) => self.valid_type(t, s)?,
            Type::Dyn(n) => {
                if !self.interfaces.contains_key(n) {
                    return Err(err(format!("unknown interface `{n}`"), s));
                }
            }
            Type::Unit | Type::Infer => {}
        }
        Ok(())
    }
    fn function(&mut self, f: &Function, receiver: Option<&Type>) -> Result<()> {
        self.scopes = vec![BTreeMap::new()];
        self.generics = f.generics.iter().map(|g| g.name.clone()).collect();
        self.generic_bounds = f
            .generics
            .iter()
            .map(|g| (g.name.clone(), g.bounds.clone()))
            .collect();
        self.unstable = unstable_names(&f.body);
        self.ret = f.return_type.clone();
        self.throws = f.throws;
        self.catch_depth = 0;
        self.error_calls = 0;
        self.infer_return = false;
        self.refinements.clear();
        self.loops = 0;
        self.task_scopes = 0;
        self.valid_type(&self.ret, f.span)?;
        for p in &f.params {
            let ty = if p.name == "this" {
                receiver
                    .cloned()
                    .ok_or_else(|| err("self is only valid in methods", p.span))?
            } else {
                self.valid_type(&p.ty, p.span)?;
                p.ty.clone()
            };
            if self.scopes[0]
                .insert(
                    p.name.clone(),
                    Binding {
                        ty,
                        mutable: p.name != "this",
                    },
                )
                .is_some()
            {
                return Err(err("duplicate parameter", p.span));
            }
        }
        self.block(&f.body)?;
        if self.ret != Type::Unit && !returns(&f.body) {
            return Err(err(
                format!(
                    "function `{}` must explicitly return a value on every path",
                    f.name
                ),
                f.span,
            ));
        }
        Ok(())
    }
    fn lookup(&self, n: &str, s: Span) -> Result<Binding> {
        self.scopes
            .iter()
            .rev()
            .find_map(|frame| frame.get(n))
            .cloned()
            .ok_or_else(|| err(format!("unknown binding `{n}`"), s))
    }
    fn require(&self, expected: &Type, actual: &Type, s: Span) -> Result<()> {
        if compatible(expected, actual) {
            return Ok(());
        }
        if let Type::Named(i, _) | Type::Dyn(i) = expected
            && self
                .implementations
                .contains(&(i.clone(), name(actual).to_string()))
        {
            return Ok(());
        }
        Err(err(format!("expected {expected:?}, found {actual:?}"), s))
    }
    fn place(&self, e: &Expr) -> Result<()> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => {
                if !self.lookup(&p[0], e.span)?.mutable {
                    return Err(err(
                        format!("cannot reassign const binding `{}`", p[0]),
                        e.span,
                    ));
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.addressable(base)?
            }
            _ => {
                return Err(err(
                    "modification requires a var binding or mutable parameter",
                    e.span,
                ));
            }
        }
        Ok(())
    }
    fn block(&mut self, body: &[Stmt]) -> Result<()> {
        self.scopes.push(BTreeMap::new());
        for stmt in body {
            self.stmt(stmt)?;
        }
        self.scopes.pop();
        Ok(())
    }
    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match &s.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                if let Some(t) = ty {
                    self.valid_type(t, s.span)?;
                }
                let actual = self.expr(value, ty.as_ref())?;
                let inferred = ty.clone().unwrap_or(actual.clone());
                if matches!(&inferred,Type::Named(n,_) if n=="__null") {
                    return Err(err("null requires an explicit nullable type", value.span));
                }
                self.require(&inferred, &actual, value.span)?;
                for r in &mut self.refinements {
                    r.remove(name);
                }
                let frame = self.scopes.last_mut().unwrap();
                if frame.contains_key(name) {
                    return Err(err(
                        format!("duplicate binding `{name}` in the same scope"),
                        s.span,
                    ));
                }
                frame.insert(
                    name.clone(),
                    Binding {
                        ty: inferred,
                        mutable: *mutable,
                    },
                );
            }
            StmtKind::Assign { target, op, value } => {
                self.place(target)?;
                let ty = if let ExprKind::Path(p) = &target.kind {
                    if p.len() == 1 {
                        self.lookup(&p[0], target.span)?.ty
                    } else {
                        self.expr(target, None)?
                    }
                } else {
                    self.expr(target, None)?
                };
                let rhs = self.expr(value, Some(&ty))?;
                self.require(&ty, &rhs, s.span)?;
                if let Some(op) = op {
                    self.binary(*op, &ty, &rhs, s.span)?;
                }
                if let ExprKind::Path(p) = &target.kind {
                    if p.len() == 1 {
                        for r in &mut self.refinements {
                            r.remove(&p[0]);
                        }
                    }
                }
            }
            StmtKind::Expr(e) => {
                self.expr(e, None)?;
            }
            StmtKind::Return(e) => {
                let expected = self.ret.clone();
                let actual = if let Some(e) = e {
                    self.expr(e, Some(&expected))?
                } else {
                    Type::Unit
                };
                if self.infer_return && self.ret == Type::Infer {
                    self.ret = actual.clone();
                }
                self.require(&self.ret, &actual, s.span)?;
            }
            StmtKind::Throw(value) => {
                self.failure(s.span, false)?;
                let t = self.expr(value, Some(&Type::named("Error")))?;
                self.require(&Type::named("Error"), &t, value.span)?;
            }
            StmtKind::TryCatch {
                body,
                error,
                catch_body,
            } => {
                self.catch_depth += 1;
                self.block(body)?;
                self.catch_depth -= 1;
                self.scopes.push(BTreeMap::from([(
                    error.clone(),
                    Binding {
                        ty: Type::named("Error"),
                        mutable: false,
                    },
                )]));
                self.block(catch_body)?;
                self.scopes.pop();
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let t = self.expr(condition, Some(&Type::named("bool")))?;
                self.require(&Type::named("bool"), &t, condition.span)?;
                self.refinements.push(self.refine(condition, true));
                self.block(then_body)?;
                self.refinements.pop();
                self.refinements.push(self.refine(condition, false));
                self.block(else_body)?;
                self.refinements.pop();
            }
            StmtKind::While { condition, body } => {
                let t = self.expr(condition, Some(&Type::named("bool")))?;
                self.require(&Type::named("bool"), &t, condition.span)?;
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
            }
            StmtKind::Loop(body) => {
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
            }
            StmtKind::For {
                name,
                iterable,
                body,
            } => {
                let ty = self.expr(iterable, None)?;
                let ty = element(&ty)
                    .or_else(|| {
                        if name_is(&ty, "Range") {
                            Some(Type::named("int"))
                        } else {
                            None
                        }
                    })
                    .ok_or_else(|| {
                        err("for requires an array, slice, Vec or range", iterable.span)
                    })?;
                self.scopes.push(BTreeMap::from([(
                    name.clone(),
                    Binding { ty, mutable: false },
                )]));
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
                self.scopes.pop();
            }
            StmtKind::Break | StmtKind::Continue => {
                if self.loops == 0 {
                    return Err(err("break/continue outside a loop", s.span));
                }
            }
            StmtKind::Block(body) => self.block(body)?,
            StmtKind::Defer(body) => {
                if contains_control(body) {
                    return Err(err("defer cannot return, break or continue", s.span));
                }
                self.block(body)?;
            }
            StmtKind::Scope(body) => {
                self.task_scopes += 1;
                self.block(body)?;
                self.task_scopes -= 1;
            }
            StmtKind::Match { value, arms } => {
                let ty = self.expr(value, None)?;
                let mut covered = BTreeSet::new();
                let mut wildcard = false;
                for arm in arms {
                    self.scopes.push(BTreeMap::new());
                    self.pattern(&arm.pattern, &ty, arm.span, &mut covered, &mut wildcard)?;
                    self.block(&arm.body)?;
                    self.scopes.pop();
                }
                let expected = match &ty {
                    Type::Named(n, _) if n == "bool" => {
                        Some(vec!["true".to_string(), "false".to_string()])
                    }
                    Type::Named(n, _) => self
                        .enums
                        .get(n)
                        .map(|e| e.variants.iter().map(|v| v.name.clone()).collect()),
                    _ => None,
                };
                if !wildcard
                    && expected
                        .map(|vs| vs.iter().any(|v| !covered.contains(v)))
                        .unwrap_or(false)
                {
                    return Err(err(
                        "non-exhaustive match; cover every variant or add _",
                        s.span,
                    ));
                }
            }
        }
        Ok(())
    }
    fn pattern(
        &mut self,
        p: &Pattern,
        ty: &Type,
        s: Span,
        covered: &mut BTreeSet<String>,
        wildcard: &mut bool,
    ) -> Result<()> {
        match p {
            Pattern::Wildcard => *wildcard = true,
            Pattern::Binding(n) => {
                *wildcard = true;
                self.scopes.last_mut().unwrap().insert(
                    n.clone(),
                    Binding {
                        ty: ty.clone(),
                        mutable: false,
                    },
                );
            }
            Pattern::Bool(b) => {
                self.require(&Type::named("bool"), ty, s)?;
                covered.insert(b.to_string());
            }
            Pattern::Int(_) => {
                if !integer(ty) {
                    return Err(err("integer pattern on a non-integer value", s));
                }
            }
            Pattern::String(_) => self.require(&Type::named("string"), ty, s)?,
            Pattern::Variant(path, args) => {
                let variant = path.last().ok_or_else(|| err("empty variant path", s))?;
                let (n, types) = match ty {
                    Type::Named(n, a) => (n, a),
                    _ => return Err(err("variant pattern requires an enum", s)),
                };
                let payload: Vec<Type> = {
                    let e = self
                        .enums
                        .get(n)
                        .ok_or_else(|| err("unknown enum variant", s))?;
                    let v = e
                        .variants
                        .iter()
                        .find(|v| &v.name == variant)
                        .ok_or_else(|| err("unknown enum variant", s))?;
                    let bindings = e
                        .generics
                        .iter()
                        .zip(types)
                        .map(|(g, t)| (g.name.clone(), t.clone()))
                        .collect();
                    v.payload.iter().map(|t| subst(t, &bindings)).collect()
                };
                if args.len() != payload.len() {
                    return Err(err("wrong enum pattern payload count", s));
                }
                if args
                    .iter()
                    .all(|p| matches!(p, Pattern::Wildcard | Pattern::Binding(_)))
                {
                    covered.insert(variant.clone());
                }
                for (p, t) in args.iter().zip(payload) {
                    let mut dummy = BTreeSet::new();
                    let mut dw = false;
                    self.pattern(p, &t, s, &mut dummy, &mut dw)?;
                }
            }
        }
        Ok(())
    }
    fn expr(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Type> {
        let t = match &e.kind {
            ExprKind::Int(value) => {
                if let Some(t) = expected.map(non_nullable).filter(|t| integer(t)) {
                    if !literal_fits(*value, t) {
                        return Err(err(
                            format!("integer literal does not fit {}", name(t)),
                            e.span,
                        ));
                    }
                    t.clone()
                } else {
                    Type::named("int")
                }
            }
            ExprKind::Float(_) => expected
                .map(non_nullable)
                .filter(|t| matches!(name(&norm(t)), "f32" | "f64"))
                .cloned()
                .unwrap_or_else(|| Type::named("float")),
            ExprKind::Bool(_) => Type::named("bool"),
            ExprKind::String(_) => Type::named("string"),
            ExprKind::Char(_) => Type::named("char"),
            ExprKind::Unit => Type::Unit,
            ExprKind::Null => expected
                .filter(|t| matches!(t, Type::Nullable(_)))
                .cloned()
                .unwrap_or_else(|| Type::named("__null")),
            ExprKind::Path(p) => {
                if p.len() == 1 {
                    self.refinements
                        .iter()
                        .rev()
                        .find_map(|f| f.get(&p[0]))
                        .cloned()
                        .unwrap_or(self.lookup(&p[0], e.span)?.ty)
                } else if let Some(en) = self.enums.get(&p[0]) {
                    if en
                        .variants
                        .iter()
                        .any(|v| Some(&v.name) == p.last() && v.payload.is_empty())
                    {
                        Type::Named(en.name.clone(), vec![])
                    } else {
                        return Err(err("unknown enum constant", e.span));
                    }
                } else {
                    return Err(err(format!("unknown value `{}`", p.join("::")), e.span));
                }
            }
            ExprKind::Array(values) | ExprKind::Vec(values) => {
                let hint = expected
                    .map(non_nullable)
                    .and_then(element)
                    .filter(known_type);
                let mut ty = hint.unwrap_or(Type::Infer);
                let inferred_at =
                    if ty == Type::Infer {
                        // A nonempty sibling can give preceding empty literals a real context.
                        let index = values.iter().position(|v| !needs_element_context(v))
                        .ok_or_else(|| err(
                            "empty collection literal requires a known element type context",
                            e.span,
                        ))?;
                        ty = self.expr(&values[index], None)?;
                        Some(index)
                    } else {
                        None
                    };
                for (index, v) in values.iter().enumerate() {
                    if inferred_at == Some(index) {
                        continue;
                    }
                    let actual = self.expr(v, if ty == Type::Infer { None } else { Some(&ty) })?;
                    if ty == Type::Infer {
                        ty = actual.clone();
                    }
                    self.require(&ty, &actual, v.span)?;
                }
                if matches!(&e.kind, ExprKind::Array(_)) {
                    Type::Array(Box::new(ty), values.len())
                } else {
                    Type::Named("List".into(), vec![ty])
                }
            }
            ExprKind::Struct { name: path, fields } => {
                let n = path.join("::");
                let definition = *self
                    .structs
                    .get(&n)
                    .ok_or_else(|| err(format!("unknown struct `{n}`"), e.span))?;
                let mut provided = BTreeSet::new();
                for (n, v) in fields {
                    if !provided.insert(n) {
                        return Err(err("duplicate constructed field", v.span));
                    }
                    let field = definition
                        .fields
                        .iter()
                        .find(|f| &f.name == n)
                        .ok_or_else(|| err(format!("unknown field `{n}`"), v.span))?;
                    let actual = self.expr(v, Some(&field.ty))?;
                    self.require(&field.ty, &actual, v.span)?;
                }
                if provided.len() != definition.fields.len() {
                    return Err(err("struct construction must provide all fields", e.span));
                }
                Type::Named(n, vec![])
            }
            ExprKind::Unary { op, expr } => {
                if *op == UnaryOp::Neg
                    && let (ExprKind::Int(v), Some(t)) = (
                        &expr.kind,
                        expected.map(non_nullable).filter(|t| integer(t)),
                    )
                {
                    if let Some(negative) = v.checked_neg()
                        && literal_fits(negative, t)
                    {
                        return Ok(t.clone());
                    }
                    return Err(err(
                        "negative integer literal does not fit expected type",
                        e.span,
                    ));
                }
                let t = self.expr(expr, expected)?;
                match op {
                    UnaryOp::Not => self.require(&Type::named("bool"), &t, e.span)?,
                    UnaryOp::Neg => {
                        if !numeric(&t) {
                            return Err(err("negation requires a number", e.span));
                        }
                    }
                }
                t
            }
            ExprKind::Binary { op, left, right } => {
                // A typed right operand also supplies context to a literal-only left expression.
                // Do not reorder logical operands: their refinements are intentionally left-to-right.
                if numeric_literal_expr(left)
                    && !numeric_literal_expr(right)
                    && !expected.is_some_and(|t| numeric(non_nullable(t)))
                    && !matches!(op, BinaryOp::And | BinaryOp::Or)
                {
                    let rt = self.expr(right, None)?;
                    let lt = self.expr(left, Some(&rt))?;
                    return self.binary(*op, &lt, &rt, e.span);
                }
                let lt = self.expr(left, expected)?;
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    self.refinements
                        .push(self.refine(left, *op == BinaryOp::And));
                }
                let rt = self.expr(right, Some(&lt))?;
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    self.refinements.pop();
                }
                self.binary(*op, &lt, &rt, e.span)?
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => self.call(callee, type_args, args, e.span)?,
            ExprKind::Field { base, name: field } => {
                if let Some(path) = field_chain(e) {
                    let enum_name = path[..path.len() - 1].join("::");
                    if let Some(en) = self.enums.get(&enum_name) {
                        if en
                            .variants
                            .iter()
                            .any(|v| Some(&v.name) == path.last() && v.payload.is_empty())
                        {
                            return Ok(Type::Named(en.name.clone(), vec![]));
                        }
                    }
                }
                let t = self.expr(base, None)?;
                self.field_type(&t, field, e.span)?
            }
            ExprKind::Index { base, index } => {
                let base = self.expr(base, None)?;
                let index_ty = self.expr(index, None)?;
                let elem =
                    element(&base).ok_or_else(|| err("indexing requires a collection", e.span))?;
                if name_is(&index_ty, "Range") {
                    Type::Slice(Box::new(elem))
                } else if integer(&index_ty) {
                    elem
                } else {
                    return Err(err("index requires an integer or range", index.span));
                }
            }
            ExprKind::Range { start, end, .. } => {
                for part in [start, end].into_iter().flatten() {
                    let t = self.expr(part, None)?;
                    if !integer(&t) {
                        return Err(err("range endpoints require integers", part.span));
                    }
                }
                Type::named("Range")
            }
            ExprKind::Try(value) => {
                self.failure(e.span, false)?;
                self.error_calls += 1;
                let result = self.expr(value, expected);
                self.error_calls -= 1;
                result?
            }
            ExprKind::SafeField { base, name } => {
                let t = self.expr(base, None)?;
                let t = if let Type::Nullable(t) = t { *t } else { t };
                let field = self.field_type(&t, name, e.span)?;
                if matches!(field, Type::Nullable(_)) {
                    field
                } else {
                    Type::Nullable(Box::new(field))
                }
            }
            ExprKind::Coalesce { left, right } => {
                let t = self.expr(left, None)?;
                let Type::Nullable(inner) = t else {
                    return Err(err("?? requires nullable left operand", left.span));
                };
                let actual = self.expr(right, Some(&inner))?;
                self.require(&inner, &actual, right.span)?;
                *inner
            }
            ExprKind::Cast { expr, ty } => {
                self.valid_type(ty, e.span)?;
                let actual = self.expr(expr, Some(ty))?;
                if numeric(&actual) && numeric(ty) {
                } else if let Some(target) = element(ty) {
                    let source = element(&actual)
                        .ok_or_else(|| err("collection conversion requires collection", e.span))?;
                    self.require(&target, &source, e.span)?;
                    if let (Type::Array(_, n), ExprKind::Vec(v) | ExprKind::Array(v)) =
                        (ty, &expr.kind)
                    {
                        if *n != v.len() {
                            return Err(err("fixed array length mismatch", e.span));
                        }
                    }
                } else {
                    self.require(ty, &actual, e.span)?;
                }
                ty.clone()
            }
            ExprKind::Closure {
                params,
                return_type,
                throws,
                body,
            } => self.closure(params, return_type, *throws, body, expected, e.span)?,
            ExprKind::Spawn(body) => {
                let t = self.closure(&[], &Type::Infer, false, body, None, e.span)?;
                let Type::Named(n, a) = t else { unreachable!() };
                if n == "__closureThrows"
                    && !self.throws
                    && !(self.task_scopes > 0 && self.catch_depth > 0)
                {
                    return Err(err("owner of fallible tasks requires throws", e.span));
                }
                Type::Named(
                    if n == "__closureThrows" {
                        "__taskThrows"
                    } else {
                        "Task"
                    }
                    .into(),
                    vec![a.last().cloned().unwrap_or(Type::Unit)],
                )
            }
        };
        Ok(t)
    }
    fn binary(&self, op: BinaryOp, a: &Type, b: &Type, s: Span) -> Result<Type> {
        if matches!(op, BinaryOp::Eq | BinaryOp::Ne)
            && ((matches!(a, Type::Nullable(_)) && name(b) == "__null")
                || (matches!(b, Type::Nullable(_)) && name(a) == "__null"))
        {
            return Ok(Type::named("bool"));
        }
        self.require(a, b, s)?;
        match op {
            BinaryOp::And | BinaryOp::Or => {
                self.require(&Type::named("bool"), a, s)?;
                Ok(Type::named("bool"))
            }
            BinaryOp::Eq | BinaryOp::Ne => Ok(Type::named("bool")),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                if !numeric(a) && !name_is(a, "string") {
                    return Err(err("ordering requires numeric or string values", s));
                }
                Ok(Type::named("bool"))
            }
            BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr => {
                if !integer(a) {
                    return Err(err("bit operations require integers", s));
                }
                Ok(a.clone())
            }
            BinaryOp::Add if name_is(a, "string") => Ok(a.clone()),
            _ => {
                if !numeric(a) {
                    return Err(err("arithmetic requires numbers", s));
                }
                Ok(a.clone())
            }
        }
    }
    fn canonical(&self, path: &[String]) -> String {
        let mut path = path.to_vec();
        if let Some(first) = path.first()
            && let Some(alias) = self.aliases.get(first)
        {
            let mut expanded: Vec<String> = alias.split("::").map(str::to_string).collect();
            expanded.extend(path.into_iter().skip(1));
            path = expanded;
        }
        path.join("::")
            .trim_start_matches("std::")
            .replace('.', "::")
    }
    fn call(
        &mut self,
        callee: &Expr,
        type_args: &[Type],
        args: &[Argument],
        span: Span,
    ) -> Result<Type> {
        if let Some(path) = field_chain(callee) {
            if path.len() > 1 && self.lookup(&path[0], callee.span).is_err() {
                return self.path_call(&path, type_args, args, span);
            }
        }
        if let ExprKind::Field { base, name: method } = &callee.kind {
            if let ExprKind::Path(p) = &base.kind
                && p.len() == 1
                && self.lookup(&p[0], base.span).is_err()
            {
                let path = vec![p[0].clone(), method.clone()];
                return self.path_call(&path, type_args, args, span);
            }
            let receiver = self.expr(base, None)?;
            if let Type::Named(n, types) = &receiver {
                if n == "Weak" && types.len() == 1 {
                    match method.as_str() {
                        "get" => {
                            arity(args, 0, span)?;
                            return Ok(Type::Nullable(Box::new(types[0].clone())));
                        }
                        "clone" => {
                            arity(args, 0, span)?;
                            return Ok(receiver.clone());
                        }
                        _ => {}
                    }
                }
            }

            if let Some(elem) = element(&receiver) {
                match method.as_str() {
                    "len" => {
                        arity(args, 0, span)?;
                        return Ok(Type::named("int"));
                    }
                    "map" | "filter" => {
                        arity(args, 1, span)?;
                        let hint = Type::Named(
                            "__closure".into(),
                            vec![
                                elem.clone(),
                                if method == "filter" {
                                    Type::named("bool")
                                } else {
                                    Type::Infer
                                },
                            ],
                        );
                        let t = self.expr(&args[0].value, Some(&hint))?;
                        let Type::Named(n, a) = t else {
                            return Err(err("map/filter requires a function", span));
                        };
                        if !matches!(n.as_str(), "__closure" | "__closureThrows") || a.len() != 2 {
                            return Err(err("map/filter requires one argument", span));
                        }
                        self.require(&elem, &a[0], span)?;
                        if n == "__closureThrows" {
                            self.failure(span, true)?;
                        }
                        if method == "filter" {
                            self.require(&Type::named("bool"), &a[1], span)?;
                            return Ok(Type::Named("List".into(), vec![elem]));
                        }
                        return Ok(Type::Named("List".into(), vec![a[1].clone()]));
                    }
                    "clone" => {
                        arity(args, 0, span)?;
                        return Ok(receiver);
                    }
                    "push" => {
                        if name(&receiver) != "List" {
                            return Err(err("push requires Vec", span));
                        }
                        arity(args, 1, span)?;
                        let actual = self.expr(&args[0].value, Some(&elem))?;
                        self.require(&elem, &actual, span)?;
                        return Ok(Type::Unit);
                    }
                    _ => {}
                }
            }
            if name_is(&receiver, "string") && method == "len" {
                arity(args, 0, span)?;
                return Ok(Type::named("int"));
            }
            if name(&receiver) == "Error" && method == "message" {
                arity(args, 0, span)?;
                return Ok(Type::named("string"));
            }
            if matches!(name(&receiver), "Task" | "__taskThrows") && method == "wait" {
                arity(args, 0, span)?;
                if name(&receiver) == "__taskThrows" {
                    self.failure(span, true)?;
                }
                if let Type::Named(_, a) = receiver {
                    return Ok(a[0].clone());
                }
            }
            let f = self
                .methods
                .get(&(name(&receiver).to_string(), method.clone()))
                .copied()
                .or_else(|| {
                    self.interfaces
                        .get(name(&receiver))
                        .and_then(|i| i.methods.iter().find(|f| f.name == *method))
                })
                .or_else(|| {
                    self.generic_bounds.get(name(&receiver)).and_then(|bounds| {
                        bounds.iter().find_map(|b| {
                            self.interfaces
                                .get(name(b))
                                .and_then(|i| i.methods.iter().find(|f| f.name == *method))
                        })
                    })
                })
                .ok_or_else(|| err(format!("unknown method `{method}`"), span))?;
            let has_self = f.params.first().is_some_and(|p| p.name == "this");
            if f.throws {
                self.failure(span, true)?;
            }
            return self.arguments(f, args, usize::from(has_self), type_args, span);
        }
        if let ExprKind::Path(p) = &callee.kind {
            return self.path_call(p, type_args, args, span);
        }
        let closure = self.expr(callee, None)?;
        if let Type::Named(n, types) = closure
            && matches!(n.as_str(), "__closure" | "__closureThrows")
            && !types.is_empty()
        {
            arity(args, types.len() - 1, span)?;
            for (a, t) in args.iter().zip(&types[..types.len() - 1]) {
                let actual = self.expr(&a.value, Some(t))?;
                self.require(t, &actual, span)?;
            }
            if n == "__closureThrows" {
                self.failure(span, true)?;
            }
            return Ok(types.last().unwrap().clone());
        }
        Err(err("expression is not callable", span))
    }
    fn path_call(
        &mut self,
        path: &[String],
        type_args: &[Type],
        args: &[Argument],
        span: Span,
    ) -> Result<Type> {
        let canonical = self.canonical(path);
        if path.len() == 1 {
            let t = Type::named(&path[0]);
            if numeric(&t) || name(&t) == "char" {
                arity(args, 1, span)?;
                let actual = self.expr(&args[0].value, None)?;
                if !numeric(&actual) && name(&actual) != "char" {
                    return Err(err("numeric conversion requires a number", span));
                }
                return Ok(t);
            }
        }

        if let Some(f) = self.functions.get(&canonical).copied() {
            if f.throws {
                self.failure(span, true)?;
            }
            return self.arguments(f, args, 0, type_args, span);
        }
        match canonical.as_str() {
            "weak" => {
                arity(args, 1, span)?;
                let target = self.expr(&args[0].value, None)?;
                if !(matches!(&target, Type::Slice(_))
                    || matches!(&target,Type::Named(n,_) if matches!(n.as_str(),"List"|"__closure"|"__closureThrows")))
                {
                    return Err(err(
                        "weak requires List, View, or an anonymous function",
                        span,
                    ));
                }
                return Ok(Type::Named("Weak".into(), vec![target]));
            }
            "io::println" | "io::print" => {
                arity(args, 1, span)?;
                self.expr(&args[0].value, None)?;
                return Ok(Type::Unit);
            }
            "assert" => {
                arity(args, 1, span)?;
                let t = self.expr(&args[0].value, Some(&Type::named("bool")))?;
                self.require(&Type::named("bool"), &t, span)?;
                return Ok(Type::Unit);
            }
            "assert_eq" => {
                arity(args, 2, span)?;
                let a = self.expr(&args[0].value, None)?;
                let b = self.expr(&args[1].value, Some(&a))?;
                self.require(&a, &b, span)?;
                return Ok(Type::Unit);
            }
            "math::sqrt" | "math::abs" => {
                arity(args, 1, span)?;
                let t = self.expr(&args[0].value, None)?;
                if !numeric(&t) {
                    return Err(err("math function requires numeric input", span));
                }
                return Ok(if canonical.ends_with("sqrt") {
                    Type::named("float")
                } else {
                    t
                });
            }
            "fs::readText" | "resource::readText" => {
                arity(args, 1, span)?;
                self.failure(span, true)?;
                let t = self.expr(&args[0].value, Some(&Type::named("string")))?;
                self.require(&Type::named("string"), &t, span)?;
                return Ok(Type::named("string"));
            }
            "Error" => {
                arity(args, 1, span)?;
                let t = self.expr(&args[0].value, Some(&Type::named("string")))?;
                self.require(&Type::named("string"), &t, span)?;
                return Ok(Type::named("Error"));
            }
            "panic" => {
                arity(args, 1, span)?;
                self.expr(&args[0].value, None)?;
                return Ok(Type::Infer);
            }
            _ => {}
        }
        if path.len() == 2 {
            if let Some(e) = self.enums.get(&path[0]).copied()
                && let Some(v) = e.variants.iter().find(|v| v.name == path[1])
            {
                arity(args, v.payload.len(), span)?;
                for (a, t) in args.iter().zip(&v.payload) {
                    let actual = self.expr(&a.value, Some(t))?;
                    self.require(t, &actual, span)?;
                }
                return Ok(Type::Named(e.name.clone(), type_args.to_vec()));
            }
            if let Some(f) = self
                .methods
                .get(&(path[0].clone(), path[1].clone()))
                .copied()
            {
                if f.throws {
                    self.failure(span, true)?;
                }
                return self.arguments(f, args, 0, type_args, span);
            }
        }
        if let Some(f) = self.functions.get(&canonical).copied() {
            if f.throws {
                self.failure(span, true)?;
            }
            return self.arguments(f, args, 0, type_args, span);
        }
        if path.len() == 1
            && let Ok(binding) = self.lookup(&path[0], span)
            && let Type::Named(n, types) = self
                .refinements
                .iter()
                .rev()
                .find_map(|r| r.get(&path[0]))
                .cloned()
                .unwrap_or(binding.ty)
            && matches!(n.as_str(), "__closure" | "__closureThrows")
            && !types.is_empty()
        {
            arity(args, types.len() - 1, span)?;
            for (a, t) in args.iter().zip(&types[..types.len() - 1]) {
                let actual = self.expr(&a.value, Some(t))?;
                self.require(t, &actual, span)?;
            }
            if n == "__closureThrows" {
                self.failure(span, true)?;
            }
            return Ok(types.last().unwrap().clone());
        }
        Err(err(format!("unknown function `{canonical}`"), span))
    }
    fn arguments(
        &mut self,
        f: &Function,
        args: &[Argument],
        skip: usize,
        type_args: &[Type],
        span: Span,
    ) -> Result<Type> {
        arity(args, f.params.len() - skip, span)?;
        if !type_args.is_empty() && type_args.len() != f.generics.len() {
            return Err(err("wrong number of generic arguments", span));
        }
        let mut bindings: BTreeMap<String, Type> = f
            .generics
            .iter()
            .zip(type_args)
            .map(|(g, t)| (g.name.clone(), t.clone()))
            .collect();
        let generic_names: BTreeSet<String> = f.generics.iter().map(|g| g.name.clone()).collect();
        for (p, a) in f.params[skip..].iter().zip(args) {
            if p.mutable != a.mutable {
                return Err(err(
                    format!(
                        "parameter `{}` {} explicit ref",
                        p.name,
                        if p.mutable {
                            "requires"
                        } else {
                            "does not accept"
                        }
                    ),
                    a.value.span,
                ));
            }
            if a.mutable {
                self.place(&a.value)?;
            }
            // An unbound callee generic is an inference hole, not a usable element context.
            // Keep real caller generics supplied through type arguments or earlier arguments.
            let mut hint_bindings = bindings.clone();
            for g in &f.generics {
                hint_bindings.entry(g.name.clone()).or_insert(Type::Infer);
            }
            let hint = subst(&p.ty, &hint_bindings);
            let actual = self.expr(
                &a.value,
                if hint == Type::Infer {
                    None
                } else {
                    Some(&hint)
                },
            )?;
            if let Type::Named(n, as_) = &p.ty
                && as_.is_empty()
                && f.generics.iter().any(|g| &g.name == n)
            {
                if let Some(existing) = bindings.get(n) {
                    self.require(existing, &actual, a.value.span)?;
                } else {
                    bindings.insert(n.clone(), actual.clone());
                }
            }
            unify(&p.ty, &actual, &generic_names, &mut bindings, a.value.span)?;
            self.require(&subst(&p.ty, &bindings), &actual, a.value.span)?;
        }
        for g in &f.generics {
            if let Some(t) = bindings.get(&g.name) {
                for b in &g.bounds {
                    if !self
                        .implementations
                        .contains(&(name(b).to_string(), name(t).to_string()))
                    {
                        return Err(err(
                            format!("type `{}` does not implement `{}`", name(t), name(b)),
                            span,
                        ));
                    }
                }
            }
        }
        Ok(subst(&f.return_type, &bindings))
    }
}
fn arity(args: &[Argument], count: usize, span: Span) -> Result<()> {
    if args.len() != count {
        Err(err(
            format!("expected {count} arguments, found {}", args.len()),
            span,
        ))
    } else {
        Ok(())
    }
}
fn name_is(t: &Type, n: &str) -> bool {
    name(t) == n
}
fn returns(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) | StmtKind::Throw(_) => true,
        StmtKind::TryCatch {
            body, catch_body, ..
        } => returns(body) && returns(catch_body),
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => !else_body.is_empty() && returns(then_body) && returns(else_body),
        StmtKind::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|a| returns(&a.body)),
        StmtKind::Block(b) | StmtKind::Scope(b) => returns(b),
        _ => false,
    })
}
fn contains_control(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => contains_control(then_body) || contains_control(else_body),
        StmtKind::While { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Loop(body)
        | StmtKind::Block(body)
        | StmtKind::Scope(body)
        | StmtKind::Defer(body) => contains_control(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| contains_control(&a.body)),
        _ => false,
    })
}

fn literal_fits(value: i64, ty: &Type) -> bool {
    match name(&norm(ty)) {
        "i8" => i8::try_from(value).is_ok(),
        "i16" => i16::try_from(value).is_ok(),
        "i32" => i32::try_from(value).is_ok(),
        "u8" => u8::try_from(value).is_ok(),
        "u16" => u16::try_from(value).is_ok(),
        "u32" => u32::try_from(value).is_ok(),
        "u64" => value >= 0,
        _ => true,
    }
}
fn unify(
    pattern: &Type,
    actual: &Type,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
    span: Span,
) -> Result<()> {
    match (pattern, actual) {
        (Type::Named(n, a), t) if a.is_empty() && names.contains(n) => {
            if let Some(existing) = bindings.get(n) {
                if !compatible(existing, t) {
                    return Err(err(
                        format!("inconsistent inference for generic `{n}`"),
                        span,
                    ));
                }
            } else {
                bindings.insert(n.clone(), t.clone());
            }
        }
        (Type::Named(n, a), Type::Named(m, b)) if n == m && a.len() == b.len() => {
            for (a, b) in a.iter().zip(b) {
                unify(a, b, names, bindings, span)?;
            }
        }
        (Type::Nullable(a), Type::Nullable(b)) => unify(a, b, names, bindings, span)?,
        (Type::Slice(a), Type::Slice(b) | Type::Array(b, _))
        | (Type::Array(a, _), Type::Array(b, _)) => unify(a, b, names, bindings, span)?,
        (Type::Slice(a), Type::Named(n, b)) if n == "List" && b.len() == 1 => {
            unify(a, &b[0], names, bindings, span)?
        }
        _ => {}
    }
    Ok(())
}
fn body_fallible(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Throw(_) => true,
        StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Return(Some(value)) => {
            expr_fallible(value)
        }
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => body_fallible(then_body) || body_fallible(else_body),
        StmtKind::TryCatch { catch_body, .. } => body_fallible(catch_body),
        StmtKind::While { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Loop(body)
        | StmtKind::Block(body)
        | StmtKind::Scope(body)
        | StmtKind::Defer(body) => body_fallible(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| body_fallible(&a.body)),
        _ => false,
    })
}
fn expr_fallible(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Try(_) => true,
        ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
            expr_fallible(left) || expr_fallible(right)
        }
        ExprKind::Call { callee, args, .. } => {
            expr_fallible(callee) || args.iter().any(|a| expr_fallible(&a.value))
        }
        _ => false,
    }
}
fn unstable_names(body: &[Stmt]) -> BTreeSet<String> {
    fn expr(e: &Expr, capture: bool, out: &mut BTreeSet<String>) {
        match &e.kind {
            ExprKind::Path(p) if capture && p.len() == 1 => {
                out.insert(p[0].clone());
            }
            ExprKind::Closure { body, .. } | ExprKind::Spawn(body) => walk(body, true, out),
            ExprKind::Call { callee, args, .. } => {
                expr(callee, capture, out);
                for a in args {
                    expr(&a.value, capture || a.mutable, out);
                }
            }
            ExprKind::Field { base, .. }
            | ExprKind::SafeField { base, .. }
            | ExprKind::Unary { expr: base, .. }
            | ExprKind::Try(base)
            | ExprKind::Cast { expr: base, .. } => expr(base, capture, out),
            ExprKind::Index { base, index } => {
                expr(base, capture, out);
                expr(index, capture, out);
            }
            ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
                expr(left, capture, out);
                expr(right, capture, out);
            }
            ExprKind::Array(v) | ExprKind::Vec(v) => {
                for v in v {
                    expr(v, capture, out);
                }
            }
            ExprKind::Struct { fields, .. } => {
                for (_, v) in fields {
                    expr(v, capture, out);
                }
            }
            ExprKind::Range { start, end, .. } => {
                for e in [start, end].into_iter().flatten() {
                    expr(e, capture, out);
                }
            }
            _ => {}
        }
    }
    fn walk(body: &[Stmt], capture: bool, out: &mut BTreeSet<String>) {
        for s in body {
            match &s.kind {
                StmtKind::Let { value, .. }
                | StmtKind::Expr(value)
                | StmtKind::Return(Some(value))
                | StmtKind::Throw(value) => expr(value, capture, out),
                StmtKind::Assign { target, value, .. } => {
                    expr(target, capture, out);
                    expr(value, capture, out);
                }
                StmtKind::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    expr(condition, capture, out);
                    walk(then_body, capture, out);
                    walk(else_body, capture, out);
                }
                StmtKind::While { condition, body } => {
                    expr(condition, capture, out);
                    walk(body, capture, out);
                }
                StmtKind::For { iterable, body, .. } => {
                    expr(iterable, capture, out);
                    walk(body, capture, out);
                }
                StmtKind::Loop(b)
                | StmtKind::Block(b)
                | StmtKind::Scope(b)
                | StmtKind::Defer(b) => walk(b, capture, out),
                StmtKind::TryCatch {
                    body, catch_body, ..
                } => {
                    walk(body, capture, out);
                    walk(catch_body, capture, out);
                }
                StmtKind::Match { value, arms } => {
                    expr(value, capture, out);
                    for a in arms {
                        walk(&a.body, capture, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk(body, false, &mut out);
    out
}

fn field_chain(e: &Expr) -> Option<Vec<String>> {
    match &e.kind {
        ExprKind::Path(p) => Some(p.clone()),
        ExprKind::Field { base, name } => {
            let mut p = field_chain(base)?;
            p.push(name.clone());
            Some(p)
        }
        _ => None,
    }
}
