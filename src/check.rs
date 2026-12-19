use crate::ast::*;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Diagnostic>;
// The borrowed AST stays alive and unmoved for the entire check. Diagnostic
// spans are not identities: imported/synthetic statements can share a span.
type StatementKey = *const Stmt;
#[derive(Clone)]
struct Binding {
    ty: Type,
    mutable: bool,
    // Provenance is not part of the structural callable type. Runtime still guards unknown origins.
    named_callable: bool,
}
struct Checker<'a> {
    functions: BTreeMap<String, &'a Function>,
    structs: BTreeMap<String, &'a StructDef>,
    enums: BTreeMap<String, &'a EnumDef>,
    methods: BTreeMap<(String, String), &'a Function>,
    interfaces: BTreeMap<String, &'a InterfaceDef>,
    implementations: Vec<&'a ImplDef>,
    method_owners: BTreeMap<(String, String), &'a ImplDef>,
    aliases: BTreeMap<String, String>,
    scopes: Vec<BTreeMap<String, Binding>>,
    ret: Type,
    generics: BTreeSet<String>,
    generic_bounds: BTreeMap<String, Vec<Type>>,
    unstable: BTreeSet<String>,
    loops: usize,
    // Catch depth at each parallel entry: only those catches cover its exit.
    task_scopes: Vec<usize>,
    throws: bool,
    catch_depth: usize,
    error_calls: usize,
    infer_return: bool,
    refinements: Vec<BTreeMap<String, Type>>,
    exhaustive_matches: BTreeSet<StatementKey>,
    unhandled_error: bool,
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
        Type::Function(_) => "function",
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
        Type::Function(f) => Type::Function(f.map_types(norm)),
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
            an == bn && aa.len() == ba.len() && aa.iter().zip(ba).all(|(a, b)| norm(a) == norm(b))
        }
        (Type::Function(expected), Type::Function(actual)) => {
            expected.params.len() == actual.params.len()
                && expected
                    .params
                    .iter()
                    .zip(&actual.params)
                    .all(|(e, a)| e.mutable == a.mutable && norm(&e.ty) == norm(&a.ty))
                && compatible(&expected.return_type, &actual.return_type)
                && (expected.throws || !actual.throws)
        }
        (Type::Slice(a), Type::Slice(b)) => same_storage(a, b),
        (Type::Array(a, n), Type::Array(b, m)) => n == m && same_storage(a, b),
        (Type::Slice(a), Type::Array(b, _)) => same_storage(a, b),
        (Type::Slice(a), Type::Named(n, args)) if n == "List" && args.len() == 1 => {
            same_storage(a, &args[0])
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
        Type::Function(f) => {
            f.params.iter().all(|p| known_type(&p.ty)) && known_type(&f.return_type)
        }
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
pub(crate) fn numeric_literal_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::UInt(_) | ExprKind::Float(_) => true,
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
fn inference_known(ty: &Type) -> bool {
    match ty {
        Type::Infer => false,
        Type::Named(n, args) => n != "__null" && args.iter().all(inference_known),
        Type::Function(f) => {
            f.params.iter().all(|p| inference_known(&p.ty)) && inference_known(&f.return_type)
        }
        Type::Slice(t) | Type::Array(t, _) | Type::Nullable(t) => inference_known(t),
        _ => true,
    }
}
fn same_storage(a: &Type, b: &Type) -> bool {
    inference_known(a) && inference_known(b) && norm(a) == norm(b)
}
fn match_instance(
    pattern: &Type,
    actual: &Type,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
) -> bool {
    let (pattern, actual) = (norm(pattern), norm(actual));
    match (&pattern, &actual) {
        (Type::Named(n, args), actual) if args.is_empty() && names.contains(n) => {
            if !inference_known(actual) {
                return false;
            }
            if let Some(bound) = bindings.get(n) {
                same_storage(bound, actual)
            } else {
                bindings.insert(n.clone(), actual.clone());
                true
            }
        }
        (Type::Named(n, a), Type::Named(m, b)) => {
            n == m
                && a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(a, b)| match_instance(a, b, names, bindings))
        }
        (Type::Nullable(a), Type::Nullable(b)) | (Type::Slice(a), Type::Slice(b)) => {
            match_instance(a, b, names, bindings)
        }
        (Type::Array(a, n), Type::Array(b, m)) => n == m && match_instance(a, b, names, bindings),
        (Type::Function(a), Type::Function(b)) => {
            a.throws == b.throws
                && a.params.len() == b.params.len()
                && a.params.iter().zip(&b.params).all(|(a, b)| {
                    a.mutable == b.mutable && match_instance(&a.ty, &b.ty, names, bindings)
                })
                && match_instance(&a.return_type, &b.return_type, names, bindings)
        }
        _ => same_storage(&pattern, &actual),
    }
}
fn specialize(function: &Function, bindings: &BTreeMap<String, Type>) -> Function {
    let mut function = function.clone();
    for param in &mut function.params {
        param.ty = subst(&param.ty, bindings);
    }
    function.return_type = subst(&function.return_type, bindings);
    for generic in &mut function.generics {
        generic.bounds = generic.bounds.iter().map(|t| subst(t, bindings)).collect();
    }
    function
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
        Type::Function(f) => Type::Function(f.map_types(|t| subst(t, bindings))),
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
        implementations: vec![],
        method_owners: BTreeMap::new(),
        aliases: BTreeMap::new(),
        scopes: vec![],
        ret: Type::Unit,
        generics: BTreeSet::new(),
        generic_bounds: BTreeMap::new(),
        unstable: BTreeSet::new(),
        loops: 0,
        task_scopes: vec![],
        throws: false,
        catch_depth: 0,
        error_calls: 0,
        infer_return: false,
        refinements: vec![],
        exhaustive_matches: BTreeSet::new(),
        unhandled_error: false,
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
    // Collect all methods and concrete implementation templates before validating bodies.
    for item in &program.items {
        if let Item::Impl(i) = item {
            let target = name(&i.target).to_string();
            if !c.structs.contains_key(&target) {
                return Err(err(
                    format!("unknown implementation target `{target}`"),
                    i.span,
                ));
            }
            for method in &i.methods {
                let key = (target.clone(), method.name.clone());
                if c.methods.insert(key.clone(), method).is_some() {
                    return Err(err(
                        format!("duplicate method `{target}::{}`", method.name),
                        method.span,
                    ));
                }
                c.method_owners.insert(key, i);
            }
            if let Some(interface) = &i.interface {
                if c.implementations.iter().any(|existing| {
                    norm(&existing.target) == norm(&i.target)
                        && existing
                            .interface
                            .as_ref()
                            .is_some_and(|t| norm(t) == norm(interface))
                }) {
                    return Err(err("duplicate interface implementation", i.span));
                }
                c.implementations.push(i);
            }
        }
    }
    for item in &program.items {
        match item {
            Item::Struct(s) => {
                c.install_generics(&s.generics, &[], s.span)?;
                let mut fields = BTreeSet::new();
                for field in &s.fields {
                    if !fields.insert(&field.name) {
                        return Err(err("duplicate struct field", field.span));
                    }
                    c.valid_type(&field.ty, field.span)?;
                }
            }
            Item::Enum(e) => {
                c.install_generics(&e.generics, &[], e.span)?;
                let mut variants = BTreeSet::new();
                for variant in &e.variants {
                    if !variants.insert(&variant.name) {
                        return Err(err("duplicate enum variant", variant.span));
                    }
                    for ty in &variant.payload {
                        c.valid_type(ty, variant.span)?;
                    }
                }
            }
            Item::Function(f) => c.function(f, None, &[])?,
            Item::Impl(i) => {
                c.install_generics(&i.generics, &[], i.span)?;
                c.valid_type(&i.target, i.span)?;
                if let Some(interface) = &i.interface {
                    c.valid_bound(interface, i.span)?;
                    c.check_implementation(i)?;
                }
                for method in &i.methods {
                    c.function(method, Some(&i.target), &i.generics)?;
                }
            }
            Item::Interface(i) => {
                c.install_generics(&i.generics, &[], i.span)?;
                let mut methods = BTreeSet::new();
                for method in &i.methods {
                    if !methods.insert(&method.name) {
                        return Err(err("duplicate interface method", method.span));
                    }
                    c.install_generics(&i.generics, &method.generics, method.span)?;
                    for param in &method.params {
                        if param.name != "this" {
                            c.valid_type(&param.ty, param.span)?;
                            if !known_type(&param.ty) {
                                return Err(err(
                                    "interface parameter needs an explicit type",
                                    param.span,
                                ));
                            }
                        }
                    }
                    c.valid_type(&method.return_type, method.span)?;
                    if !known_type(&method.return_type) {
                        return Err(err("interface return needs an explicit type", method.span));
                    }
                }
            }
            Item::Use(_) => {}
        }
    }
    Ok(())
}
impl Checker<'_> {
    fn enum_constant_type(
        &self,
        declaration: &EnumDef,
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Type> {
        let args = if let Some(Type::Named(n, args)) = expected.map(non_nullable)
            && n == &declaration.name
        {
            args.clone()
        } else {
            vec![]
        };
        let bindings = declaration
            .generics
            .iter()
            .zip(&args)
            .map(|(g, t)| (g.name.clone(), t.clone()))
            .collect();
        self.finish_generics(&declaration.generics, &bindings, span)?;
        let ty = Type::Named(declaration.name.clone(), args);
        self.valid_type(&ty, span)?;
        Ok(ty)
    }
    fn value_function(&self, path: &[String]) -> Option<Function> {
        let canonical = self.canonical(path);
        if let Some(f) = self.functions.get(&canonical) {
            return Some((*f).clone());
        }
        let (owner, method) = canonical.rsplit_once("::")?;
        let key = (owner.to_owned(), method.to_owned());
        let mut function = (*self.methods.get(&key)?).clone();
        let implementation = self.method_owners[&key];
        function
            .generics
            .splice(0..0, implementation.generics.clone());
        if let Some(receiver) = function.params.first_mut() {
            receiver.ty = implementation.target.clone();
        }
        Some(function)
    }
    fn named_callable(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => self
                .lookup(&p[0], e.span)
                .map(|b| b.named_callable)
                .unwrap_or_else(|_| self.value_function(p).is_some()),
            ExprKind::Path(p) => self.value_function(p).is_some(),
            ExprKind::Field { .. } => field_chain(e).is_some_and(|p| {
                if self.lookup(&p[0], e.span).is_err() {
                    return self.value_function(&p).is_some();
                }
                p.len() == 2
                    && self.lookup(&p[0], e.span).is_ok_and(|binding| {
                        self.field_type(&binding.ty, &p[1], e.span).is_err()
                            && self.specialize_method(&binding.ty, &p[1], e.span).is_ok()
                    })
            }),
            ExprKind::Cast { expr, .. } => self.named_callable(expr),
            _ => false,
        }
    }
    fn function_value(
        &self,
        function: &Function,
        expected: Option<&Type>,
        span: Span,
    ) -> Result<Type> {
        let mut bindings = BTreeMap::new();
        if !function.generics.is_empty() {
            let Some(Type::Function(hint)) = expected.map(non_nullable) else {
                return Err(err(
                    "generic function value requires a function type context",
                    span,
                ));
            };
            if function.params.len() != hint.params.len() {
                return Err(err("function parameter count mismatch", span));
            }
            for (p, h) in function.params.iter().zip(&hint.params) {
                if known_type(&h.ty) {
                    let names = function
                        .generics
                        .iter()
                        .filter(|g| !bindings.contains_key(&g.name))
                        .map(|g| g.name.clone())
                        .collect();
                    self.infer(&p.ty, &h.ty, &names, &mut bindings, span)?;
                }
            }
            if known_type(&hint.return_type) {
                let names = function
                    .generics
                    .iter()
                    .filter(|g| !bindings.contains_key(&g.name))
                    .map(|g| g.name.clone())
                    .collect();
                self.infer(
                    &function.return_type,
                    &hint.return_type,
                    &names,
                    &mut bindings,
                    span,
                )?;
            }
            self.finish_generics(&function.generics, &bindings, span)?;
        }
        let signature = Type::Function(FunctionType::from_function(&specialize(
            function, &bindings,
        )));
        if let Some(expected) = expected.map(non_nullable) {
            // map's unknown result is contextual inference, not a declared parameter type.
            if let Type::Function(hint) = expected {
                let Type::Function(actual) = &signature else {
                    unreachable!()
                };
                if hint.params.len() != actual.params.len()
                    || hint.params.iter().zip(&actual.params).any(|(h, a)| {
                        h.mutable != a.mutable || known_type(&h.ty) && !same_storage(&h.ty, &a.ty)
                    })
                    || !compatible(&hint.return_type, &actual.return_type)
                    || !hint.throws && actual.throws
                {
                    return Err(err(
                        format!("expected {expected:?}, found {signature:?}"),
                        span,
                    ));
                }
            }
        }
        Ok(signature)
    }
    fn needs_context(&self, expression: &Expr) -> bool {
        match &expression.kind {
            ExprKind::Null => true,
            ExprKind::Closure { params, .. } => params.iter().any(|p| !known_type(&p.ty)),
            ExprKind::Field { .. } => field_chain(expression).is_some_and(|p| {
                if self.lookup(&p[0], expression.span).is_err() {
                    return self
                        .value_function(&p)
                        .is_some_and(|f| !f.generics.is_empty());
                }
                p.len() == 2
                    && self.lookup(&p[0], expression.span).is_ok_and(|b| {
                        self.specialize_method(&b.ty, &p[1], expression.span)
                            .is_ok_and(|f| !f.generics.is_empty())
                    })
            }),
            ExprKind::Path(p) => {
                self.lookup(&p[0], expression.span).is_err()
                    && self
                        .functions
                        .get(&self.canonical(p))
                        .is_some_and(|f| !f.generics.is_empty())
            }
            ExprKind::Array(values) | ExprKind::Vec(values) => {
                values.iter().all(|v| self.needs_context(v))
            }
            ExprKind::Struct { name, fields } => {
                self.structs.get(&name.join("::")).is_some_and(|d| {
                    !d.generics.is_empty() && fields.iter().all(|(_, v)| self.needs_context(v))
                })
            }
            _ => false,
        }
    }
    fn hint(
        &self,
        pattern: &Type,
        generics: &[GenericParam],
        bindings: &BTreeMap<String, Type>,
    ) -> Type {
        let mut bindings = bindings.clone();
        for generic in generics {
            bindings.entry(generic.name.clone()).or_insert(Type::Infer);
        }
        subst(pattern, &bindings)
    }
    fn valid_type_arguments(
        &self,
        type_args: &[Type],
        args: &[Argument],
        span: Span,
    ) -> Result<()> {
        for argument in type_args {
            self.valid_type(argument, span)?;
            if !inference_known(argument) {
                return Err(err(
                    if args.iter().any(|a| needs_element_context(&a.value)) {
                        "empty collection literal requires a known element type context; explicit type argument must be fully specified"
                    } else {
                        "explicit type argument must be fully specified"
                    },
                    span,
                ));
            }
        }
        Ok(())
    }
    fn is_interface(&self, ty: &Type) -> bool {
        matches!(ty, Type::Named(n, _) if self.interfaces.contains_key(n) || n == "Error")
    }
    fn valid_bound(&self, bound: &Type, span: Span) -> Result<()> {
        if !self.is_interface(bound) {
            return Err(err(
                format!("bound must name an interface, found {bound:?}"),
                span,
            ));
        }
        if !known_type(bound) {
            return Err(err("interface bound must have known type arguments", span));
        }
        self.valid_type(bound, span)
    }
    fn install_generics(
        &mut self,
        owner: &[GenericParam],
        local: &[GenericParam],
        span: Span,
    ) -> Result<()> {
        self.generics.clear();
        self.generic_bounds.clear();
        for generic in owner.iter().chain(local) {
            if !self.generics.insert(generic.name.clone()) {
                return Err(err(
                    format!("duplicate generic parameter `{}`", generic.name),
                    span,
                ));
            }
            self.generic_bounds
                .insert(generic.name.clone(), generic.bounds.clone());
        }
        for generic in owner.iter().chain(local) {
            for bound in &generic.bounds {
                self.valid_bound(bound, span)?;
            }
        }
        Ok(())
    }
    fn finish_generics(
        &self,
        generics: &[GenericParam],
        bindings: &BTreeMap<String, Type>,
        span: Span,
    ) -> Result<()> {
        for generic in generics {
            let ty = bindings
                .get(&generic.name)
                .filter(|t| inference_known(t))
                .ok_or_else(|| {
                    err(
                        format!(
                            "cannot infer generic parameter `{}` completely",
                            generic.name
                        ),
                        span,
                    )
                })?;
            for bound in &generic.bounds {
                let bound = subst(bound, bindings);
                if !self.satisfies(ty, &bound) {
                    return Err(err(
                        format!("type `{ty:?}` does not implement `{bound:?}`"),
                        span,
                    ));
                }
            }
        }
        Ok(())
    }
    fn satisfies(&self, actual: &Type, interface: &Type) -> bool {
        self.satisfies_at(actual, interface, 0)
    }
    fn satisfies_at(&self, actual: &Type, interface: &Type, depth: usize) -> bool {
        if depth > 32 || !inference_known(actual) || !inference_known(interface) {
            return false;
        }
        if norm(actual) == norm(interface) {
            return true;
        }
        if let Type::Named(n, args) = actual
            && args.is_empty()
            && self
                .generic_bounds
                .get(n)
                .is_some_and(|bounds| bounds.iter().any(|b| norm(b) == norm(interface)))
        {
            return true;
        }
        self.implementations.iter().any(|implementation| {
            let names = implementation
                .generics
                .iter()
                .map(|g| g.name.clone())
                .collect();
            let mut bindings = BTreeMap::new();
            if !match_instance(&implementation.target, actual, &names, &mut bindings) {
                return false;
            }
            let implemented = subst(implementation.interface.as_ref().unwrap(), &bindings);
            norm(&implemented) == norm(interface)
                && implementation.generics.iter().all(|g| {
                    bindings.get(&g.name).is_some_and(|t| {
                        g.bounds
                            .iter()
                            .all(|b| self.satisfies_at(t, &subst(b, &bindings), depth + 1))
                    })
                })
        })
    }
    fn interface_instances(&self, actual: &Type) -> Vec<Type> {
        let mut instances = vec![];
        if self.is_interface(actual) {
            instances.push(actual.clone());
        }
        if let Type::Named(n, args) = actual
            && args.is_empty()
        {
            for bound in self.generic_bounds.get(n).into_iter().flatten() {
                if !instances.iter().any(|t| norm(t) == norm(bound)) {
                    instances.push(bound.clone());
                }
            }
        }
        for implementation in &self.implementations {
            let names = implementation
                .generics
                .iter()
                .map(|g| g.name.clone())
                .collect();
            let mut bindings = BTreeMap::new();
            if match_instance(&implementation.target, actual, &names, &mut bindings) {
                let interface = subst(implementation.interface.as_ref().unwrap(), &bindings);
                if self.satisfies(actual, &interface)
                    && !instances.iter().any(|t| norm(t) == norm(&interface))
                {
                    instances.push(interface);
                }
            }
        }
        instances
    }
    fn infer(
        &self,
        pattern: &Type,
        actual: &Type,
        names: &BTreeSet<String>,
        bindings: &mut BTreeMap<String, Type>,
        span: Span,
    ) -> Result<()> {
        if self.is_interface(pattern) && name(pattern) != name(actual) {
            let mut candidates = vec![];
            for instance in self
                .interface_instances(actual)
                .into_iter()
                .filter(|t| name(t) == name(pattern))
            {
                let mut inferred = bindings.clone();
                unify(pattern, &instance, names, &mut inferred, span)?;
                if norm(&subst(pattern, &inferred)) == norm(&instance) {
                    candidates.push(inferred);
                }
            }
            if candidates.len() > 1 {
                return Err(err("ambiguous generic interface inference", span));
            }
            if let Some(inferred) = candidates.pop() {
                *bindings = inferred;
                return Ok(());
            }
        }
        unify(pattern, actual, names, bindings, span)
    }
    fn check_implementation(&self, implementation: &ImplDef) -> Result<()> {
        let interface = implementation.interface.as_ref().unwrap();
        if name(interface) == "Error" {
            let method = self
                .methods
                .get(&(name(&implementation.target).into(), "message".into()))
                .ok_or_else(|| err("Error requires message() string", implementation.span))?;
            if method.params.len() != 1
                || !method.generics.is_empty()
                || !same_storage(&method.return_type, &Type::named("string"))
                || method.throws
            {
                return Err(err("Error requires message() string", method.span));
            }
            return Ok(());
        }
        let declaration = self.interfaces.get(name(interface)).unwrap();
        let Type::Named(_, args) = interface else {
            unreachable!()
        };
        let mut required_bindings: BTreeMap<_, _> = declaration
            .generics
            .iter()
            .zip(args)
            .map(|(g, t)| (g.name.clone(), t.clone()))
            .collect();
        required_bindings.insert("Self".into(), implementation.target.clone());
        for required in &declaration.methods {
            let method = self
                .methods
                .get(&(name(&implementation.target).into(), required.name.clone()))
                .ok_or_else(|| {
                    err(
                        format!("missing interface method `{}`", required.name),
                        implementation.span,
                    )
                })?;
            let mut actual_bindings =
                BTreeMap::from([("Self".into(), implementation.target.clone())]);
            let mut required_bindings = required_bindings.clone();
            for (index, generic) in method.generics.iter().enumerate() {
                actual_bindings
                    .insert(generic.name.clone(), Type::named(format!("$method{index}")));
            }
            for (index, generic) in required.generics.iter().enumerate() {
                required_bindings
                    .insert(generic.name.clone(), Type::named(format!("$method{index}")));
            }
            let result = subst(&method.return_type, &actual_bindings);
            let expected = subst(&required.return_type, &required_bindings);
            if method.generics.len() != required.generics.len()
                || method.params.len() != required.params.len()
                || (method.throws && !required.throws)
                || !known_type(&result)
                || !known_type(&expected)
                || !compatible(&expected, &result)
                || method.params.iter().zip(&required.params).any(|(a, b)| {
                    a.mutable != b.mutable
                        || !same_storage(
                            &subst(&a.ty, &actual_bindings),
                            &subst(&b.ty, &required_bindings),
                        )
                })
                || method
                    .generics
                    .iter()
                    .zip(&required.generics)
                    .any(|(a, b)| {
                        let a: Vec<_> = a
                            .bounds
                            .iter()
                            .map(|t| norm(&subst(t, &actual_bindings)))
                            .collect();
                        let b: Vec<_> = b
                            .bounds
                            .iter()
                            .map(|t| norm(&subst(t, &required_bindings)))
                            .collect();
                        a.len() != b.len()
                            || a.iter().any(|bound| !b.contains(bound))
                            || b.iter().any(|bound| !a.contains(bound))
                    })
            {
                return Err(err(
                    format!("signature mismatch for interface method `{}`", method.name),
                    method.span,
                ));
            }
        }
        Ok(())
    }
    fn specialize_method(&self, receiver: &Type, method: &str, span: Span) -> Result<Function> {
        if let Some(function) = self.methods.get(&(name(receiver).into(), method.into())) {
            let owner = self.method_owners[&(name(receiver).into(), method.into())];
            let Type::Named(_, args) = receiver else {
                return Err(err("method needs a concrete receiver type", span));
            };
            if args.len() != owner.generics.len() {
                return Err(err("receiver generic arguments must be complete", span));
            }
            let mut bindings: BTreeMap<_, _> = owner
                .generics
                .iter()
                .zip(args)
                .map(|(g, t)| (g.name.clone(), t.clone()))
                .collect();
            bindings.insert("Self".into(), receiver.clone());
            return Ok(specialize(function, &bindings));
        }
        let mut methods = vec![];
        for interface in self.interface_instances(receiver) {
            if let Some(declaration) = self.interfaces.get(name(&interface))
                && let Some(function) = declaration.methods.iter().find(|f| f.name == method)
            {
                let Type::Named(_, args) = interface else {
                    continue;
                };
                let mut bindings: BTreeMap<_, _> = declaration
                    .generics
                    .iter()
                    .zip(args)
                    .map(|(g, t)| (g.name.clone(), t))
                    .collect();
                bindings.insert("Self".into(), receiver.clone());
                methods.push(specialize(function, &bindings));
            }
        }
        if methods.len() > 1 {
            return Err(err(format!("ambiguous bound method `{method}`"), span));
        }
        methods
            .pop()
            .ok_or_else(|| err(format!("unknown method `{method}`"), span))
    }
    fn storage_type(&self, expression: &Expr) -> Result<Type> {
        match &expression.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                Ok(self.lookup(&path[0], expression.span)?.ty)
            }
            ExprKind::Field { base, name } => self.field_type(
                non_nullable(&self.storage_type(base)?),
                name,
                expression.span,
            ),
            ExprKind::Index { base, index } => {
                let ty = self.storage_type(base)?;
                let element = element(&ty).ok_or_else(|| {
                    err(
                        "ref projection requires collection storage",
                        expression.span,
                    )
                })?;
                if matches!(index.kind, ExprKind::Range { .. }) {
                    Ok(Type::Slice(Box::new(element)))
                } else {
                    Ok(element)
                }
            }
            _ => Err(err("ref requires addressable storage", expression.span)),
        }
    }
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
    fn failure(&mut self, span: Span, call: bool) -> Result<()> {
        if call && self.error_calls == 0 && self.catch_depth == 0 {
            return Err(err("fallible call requires try or try/catch", span));
        }
        if !self.throws && self.catch_depth == 0 {
            return Err(err("error propagation requires throws", span));
        }
        // Record effects while checking every expression, rather than rescanning
        // a subset of the syntax after the body has been checked.
        if self.catch_depth == 0 {
            self.unhandled_error = true;
        }
        Ok(())
    }
    fn field_type(&self, t: &Type, field: &str, span: Span) -> Result<Type> {
        if matches!(t, Type::Named(n, args) if n == "Error" && args.is_empty())
            && field == "message"
        {
            return Ok(Type::named("string"));
        }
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
        let hint = hint.map(non_nullable);
        let hints = if let Some(Type::Function(f)) = hint {
            Some(f)
        } else {
            None
        };
        if let Some(hint) = hints {
            if hint.params.len() != params.len() {
                return Err(err("anonymous function parameter count mismatch", span));
            }
            for (p, h) in params.iter().zip(&hint.params) {
                if p.mutable != h.mutable {
                    return Err(err(
                        "anonymous parameter ref mode does not match function type",
                        p.span,
                    ));
                }
            }
        }
        let saved = (
            self.ret.clone(),
            self.throws,
            self.catch_depth,
            self.error_calls,
            self.infer_return,
            self.loops,
            self.refinements.clone(),
            self.task_scopes.clone(),
            self.unhandled_error,
            self.unstable.clone(),
        );
        self.ret = if *ret == Type::Infer {
            hints
                .map(|f| (*f.return_type).clone())
                .unwrap_or(Type::Infer)
        } else {
            ret.clone()
        };
        self.infer_return = self.ret == Type::Infer;
        self.throws = true;
        self.catch_depth = 0;
        self.error_calls = 0;
        self.loops = 0;
        self.refinements.clear();
        // A new function owns its own tasks and cannot inherit the caller's group.
        self.task_scopes.clear();
        self.unhandled_error = false;
        self.unstable
            .extend(params.iter().filter(|p| p.mutable).map(|p| p.name.clone()));
        self.scopes.push(BTreeMap::new());
        let mut types = vec![];
        for (i, p) in params.iter().enumerate() {
            let t = if p.ty == Type::Infer {
                hints
                    .and_then(|f| f.params.get(i))
                    .map(|p| p.ty.clone())
                    .filter(known_type)
                    .ok_or_else(|| err("anonymous parameter needs a type context", p.span))?
            } else {
                self.valid_type(&p.ty, p.span)?;
                p.ty.clone()
            };
            types.push(t.clone());
            self.scopes.last_mut().unwrap().insert(
                p.name.clone(),
                Binding {
                    named_callable: false,
                    ty: t,
                    mutable: true,
                },
            );
        }
        self.block(body)?;
        if self.ret == Type::Infer {
            self.ret = Type::Unit;
        }
        if self.ret != Type::Unit && !returns(body, &self.exhaustive_matches) {
            return Err(err("anonymous function must return on every path", span));
        }
        let return_type = self.ret.clone();
        let fallible = throws || self.unhandled_error;
        self.scopes.pop();
        (
            self.ret,
            self.throws,
            self.catch_depth,
            self.error_calls,
            self.infer_return,
            self.loops,
            self.refinements,
            self.task_scopes,
            self.unhandled_error,
            self.unstable,
        ) = saved;
        Ok(Type::Function(FunctionType {
            params: params
                .iter()
                .zip(types)
                .map(|(p, ty)| FunctionParameter {
                    ty,
                    mutable: p.mutable,
                })
                .collect(),
            return_type: Box::new(return_type),
            throws: fallible,
        }))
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
                    && !matches!(
                        &a[0],
                        Type::Slice(_) | Type::Named(_, _) | Type::Function(_)
                    )
                {
                    return Err(err("Weak target must be a managed value", s));
                }
                if n == "Weak" && matches!(&a[0],Type::Named(n,_)if n!="List") {
                    return Err(err("Weak target must be List or View", s));
                }
                for a in a {
                    self.valid_type(a, s)?;
                }
                let generics = self
                    .structs
                    .get(n)
                    .map(|d| &d.generics)
                    .or_else(|| self.enums.get(n).map(|d| &d.generics))
                    .or_else(|| self.interfaces.get(n).map(|d| &d.generics));
                if let Some(generics) = generics {
                    let bindings = generics
                        .iter()
                        .zip(a)
                        .map(|(g, t)| (g.name.clone(), t.clone()))
                        .collect();
                    self.finish_generics(generics, &bindings, s)?;
                }
            }
            Type::Slice(t) | Type::Array(t, _) | Type::Nullable(t) => self.valid_type(t, s)?,
            Type::Dyn(n) => {
                if !self.interfaces.contains_key(n) {
                    return Err(err(format!("unknown interface `{n}`"), s));
                }
            }
            Type::Function(f) => {
                for p in &f.params {
                    self.valid_type(&p.ty, s)?;
                }
                self.valid_type(&f.return_type, s)?;
            }
            Type::Unit | Type::Infer => {}
        }
        Ok(())
    }
    fn function(
        &mut self,
        f: &Function,
        receiver: Option<&Type>,
        owner: &[GenericParam],
    ) -> Result<()> {
        self.scopes = vec![BTreeMap::new()];
        self.install_generics(owner, &f.generics, f.span)?;
        self.unstable = unstable_names(&f.body);
        self.unstable.extend(
            f.params
                .iter()
                .filter(|p| p.mutable)
                .map(|p| p.name.clone()),
        );
        self.ret = f.return_type.clone();
        self.throws = f.throws;
        self.catch_depth = 0;
        self.error_calls = 0;
        self.infer_return = false;
        self.refinements.clear();
        self.loops = 0;
        self.task_scopes.clear();
        self.exhaustive_matches.clear();
        self.unhandled_error = false;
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
                        named_callable: false,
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
        if self.ret != Type::Unit && !returns(&f.body, &self.exhaustive_matches) {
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
        if let Type::Nullable(inner) = expected {
            let actual = if let Type::Nullable(inner) = actual {
                &**inner
            } else {
                actual
            };
            return self.require(inner, actual, s);
        }
        if self.is_interface(expected) && self.satisfies(actual, expected) {
            return Ok(());
        }
        Err(err(format!("expected {expected:?}, found {actual:?}"), s))
    }
    fn place(&mut self, e: &Expr) -> Result<()> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => {
                if !self.lookup(&p[0], e.span)?.mutable {
                    return Err(err(
                        format!("cannot reassign const binding `{}`", p[0]),
                        e.span,
                    ));
                }
            }
            ExprKind::Index { base, .. } => {
                if name_is(&self.expr(base, None)?, "string") {
                    return Err(err(
                        "string index projections are immutable; cannot write or pass ref",
                        e.span,
                    ));
                }
                self.addressable(base)?;
            }
            ExprKind::Field { base, .. } => self.addressable(base)?,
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
                let named_callable = self.named_callable(value);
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
                        named_callable,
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
                        let named = self.named_callable(value);
                        if let Some(binding) =
                            self.scopes.iter_mut().rev().find_map(|s| s.get_mut(&p[0]))
                        {
                            binding.named_callable |= named;
                        }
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
                        named_callable: false,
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
                self.refinements.push(self.refine(condition, true));
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
                self.refinements.pop();
            }
            StmtKind::Loop(body) => {
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                self.scopes.push(BTreeMap::new());
                if let Some(init) = init {
                    if !matches!(
                        init.kind,
                        StmtKind::Let { .. } | StmtKind::Assign { .. } | StmtKind::Expr(_)
                    ) {
                        return Err(err(
                            "for initializer must be a binding, assignment or expression",
                            init.span,
                        ));
                    }
                    self.stmt(init)?;
                }
                if let Some(condition) = condition {
                    let ty = self.expr(condition, Some(&Type::named("bool")))?;
                    self.require(&Type::named("bool"), &ty, condition.span)?;
                }
                self.refinements.push(
                    condition
                        .as_ref()
                        .map(|e| self.refine(e, true))
                        .unwrap_or_default(),
                );
                self.loops += 1;
                self.block(body)?;
                self.loops -= 1;
                self.refinements.pop();
                if let Some(step) = step {
                    if !matches!(step.kind, StmtKind::Assign { .. } | StmtKind::Expr(_)) {
                        return Err(err(
                            "for step must be an assignment or expression",
                            step.span,
                        ));
                    }
                    self.stmt(step)?;
                }
                self.scopes.pop();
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
                    Binding {
                        ty,
                        mutable: false,
                        named_callable: false,
                    },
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
                self.task_scopes.push(self.catch_depth);
                self.block(body)?;
                self.task_scopes.pop();
            }
            StmtKind::Match { value, arms } => {
                self.exhaustive_matches.remove(&statement_key(s));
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
                let exhaustive = wildcard
                    || expected
                        .as_ref()
                        .is_some_and(|vs| vs.iter().all(|v| covered.contains(v)));
                if !exhaustive && expected.is_some() {
                    return Err(err(
                        "non-exhaustive match; cover every variant or add _",
                        s.span,
                    ));
                }
                if exhaustive {
                    self.exhaustive_matches.insert(statement_key(s));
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
                        named_callable: false,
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
            ExprKind::UInt(_) => {
                if let Some(t) = expected.map(non_nullable)
                    && name(&norm(t)) == "u64"
                {
                    t.clone()
                } else {
                    return Err(err(
                        "large positive integer literal requires an explicit uint64 context",
                        e.span,
                    ));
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
                if p.len() == 1
                    && let Ok(binding) = self.lookup(&p[0], e.span)
                {
                    self.refinements
                        .iter()
                        .rev()
                        .find_map(|f| f.get(&p[0]))
                        .cloned()
                        .unwrap_or(binding.ty)
                } else if let Some(function) = self.value_function(p) {
                    self.function_value(&function, expected, e.span)?
                } else if let Some(en) = self.enums.get(&p[..p.len() - 1].join("::")) {
                    if en
                        .variants
                        .iter()
                        .any(|v| Some(&v.name) == p.last() && v.payload.is_empty())
                    {
                        self.enum_constant_type(en, expected, e.span)?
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
                let mut bindings = BTreeMap::new();
                if let Some(Type::Named(context, args)) = expected.map(non_nullable)
                    && context == &n
                {
                    if inference_known(expected.unwrap()) {
                        self.valid_type(expected.unwrap(), e.span)?;
                    }
                    bindings.extend(
                        definition
                            .generics
                            .iter()
                            .zip(args)
                            .filter(|(_, t)| inference_known(t))
                            .map(|(g, t)| (g.name.clone(), t.clone())),
                    );
                }
                let names: BTreeSet<_> =
                    definition.generics.iter().map(|g| g.name.clone()).collect();
                let mut provided = BTreeSet::new();
                let mut pending = vec![];
                for (n, value) in fields {
                    if !provided.insert(n) {
                        return Err(err("duplicate constructed field", value.span));
                    }
                    let field = definition
                        .fields
                        .iter()
                        .find(|f| &f.name == n)
                        .ok_or_else(|| err(format!("unknown field `{n}`"), value.span))?;
                    pending.push((field, value));
                }
                if provided.len() != definition.fields.len() {
                    return Err(err("struct construction must provide all fields", e.span));
                }
                while !pending.is_empty() {
                    let index = pending
                        .iter()
                        .position(|(field, value)| {
                            known_type(&self.hint(&field.ty, &definition.generics, &bindings))
                                || !self.needs_context(value)
                        })
                        .unwrap_or(0);
                    let (field, value) = pending.remove(index);
                    let hint = self.hint(&field.ty, &definition.generics, &bindings);
                    let actual = self.expr(
                        value,
                        if hint == Type::Infer {
                            None
                        } else {
                            Some(&hint)
                        },
                    )?;
                    let unbound = names
                        .iter()
                        .filter(|n| !bindings.contains_key(*n))
                        .cloned()
                        .collect();
                    self.infer(&field.ty, &actual, &unbound, &mut bindings, value.span)?;
                    self.require(&subst(&field.ty, &bindings), &actual, value.span)?;
                }
                self.finish_generics(&definition.generics, &bindings, e.span)?;
                Type::Named(
                    n,
                    definition
                        .generics
                        .iter()
                        .map(|g| bindings[&g.name].clone())
                        .collect(),
                )
            }
            ExprKind::Unary { op, expr } => {
                if *op == UnaryOp::Neg && matches!(expr.kind, ExprKind::UInt(_)) {
                    return Err(err(
                        "negative integer literal is out of int64 range",
                        e.span,
                    ));
                }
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
                            return self.enum_constant_type(en, expected, e.span);
                        }
                    }
                }
                if let Some(path) = field_chain(e) {
                    if self.lookup(&path[0], e.span).is_err()
                        && let Some(f) = self.value_function(&path)
                    {
                        return self.function_value(&f, expected, e.span);
                    }
                }
                let t = self.expr(base, None)?;
                match self.field_type(&t, field, e.span) {
                    Ok(field_ty) => field_ty,
                    Err(field_error) => {
                        let Ok(mut function) = self.specialize_method(&t, field, e.span) else {
                            return Err(field_error);
                        };
                        if function.params.first().is_some_and(|p| p.name == "this") {
                            function.params.remove(0);
                        }
                        self.function_value(&function, expected, e.span)?
                    }
                }
            }
            ExprKind::Index { base, index } => {
                let base = self.expr(base, None)?;
                let index_ty = self.expr(index, None)?;
                if name_is(&base, "string") {
                    if integer(&index_ty) {
                        return Ok(Type::named("char"));
                    }
                    return Err(err(
                        if name_is(&index_ty, "Range") {
                            "string range slicing is not supported"
                        } else {
                            "string index requires an integer"
                        },
                        index.span,
                    ));
                }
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
                let raw = Type::named("uint64");
                let hint = if numeric(ty) && matches!(expr.kind, ExprKind::UInt(_)) {
                    &raw
                } else {
                    ty
                };
                let actual = self.expr(expr, Some(hint))?;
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
                let Type::Function(f) = t else { unreachable!() };
                if f.throws {
                    let exit_caught = self.task_scopes.last().is_some_and(|depth| *depth > 0);
                    if !exit_caught {
                        if !self.throws {
                            return Err(err("owner of fallible tasks requires throws", e.span));
                        }
                        // A catch around spawn alone does not handle the later
                        // group exit (or an owner without a parallel group).
                        self.unhandled_error = true;
                    }
                }
                Type::Named(
                    if f.throws { "__taskThrows" } else { "Task" }.into(),
                    vec![*f.return_type],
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
                if !numeric(a) && !name_is(a, "string") && !name_is(a, "char") {
                    return Err(err("ordering requires numeric, string or char values", s));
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
        self.valid_type_arguments(type_args, args, span)?;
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
            if !type_args.is_empty()
                && (element(&receiver).is_some()
                    || matches!(
                        name(&receiver),
                        "Weak" | "Task" | "__taskThrows" | "string" | "Error"
                    ))
            {
                return Err(err("method does not accept generic arguments", span));
            }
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
                        if args[0].mutable {
                            return Err(err(
                                "map/filter does not accept ref callback arguments",
                                span,
                            ));
                        }
                        let hint = Type::Function(FunctionType {
                            params: vec![FunctionParameter {
                                ty: elem.clone(),
                                mutable: false,
                            }],
                            return_type: Box::new(if method == "filter" {
                                Type::named("bool")
                            } else {
                                Type::Infer
                            }),
                            throws: true,
                        });
                        let t = self.expr(&args[0].value, Some(&hint))?;
                        let Type::Function(f) = t else {
                            return Err(err("map/filter requires a function", span));
                        };
                        if f.params.len() != 1 {
                            return Err(err("map/filter requires one argument", span));
                        }
                        if f.params[0].mutable || !same_storage(&elem, &f.params[0].ty) {
                            return Err(err(
                                "map/filter callback parameter type/ref mode must match element type",
                                span,
                            ));
                        }
                        if f.throws {
                            self.failure(span, true)?;
                        }
                        if method == "filter" {
                            self.require(&Type::named("bool"), &f.return_type, span)?;
                            return Ok(Type::Named("List".into(), vec![elem]));
                        }
                        return Ok(Type::Named("List".into(), vec![*f.return_type]));
                    }
                    "clone" => {
                        arity(args, 0, span)?;
                        return Ok(receiver);
                    }
                    "pop" => {
                        if name(&receiver) != "List" {
                            return Err(err("pop requires List", span));
                        }
                        arity(args, 0, span)?;
                        return Ok(Type::Nullable(Box::new(elem)));
                    }
                    "get" => {
                        arity(args, 1, span)?;
                        if args[0].mutable {
                            return Err(err("get does not accept ref arguments", span));
                        }
                        let index = self.expr(&args[0].value, None)?;
                        if !integer(&index) {
                            return Err(err("get index must be an integer", span));
                        }
                        return Ok(Type::Nullable(Box::new(elem)));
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
            if name_is(&receiver, "string") && method == "get" {
                arity(args, 1, span)?;
                if args[0].mutable {
                    return Err(err("get does not accept ref arguments", span));
                }
                let index = self.expr(&args[0].value, None)?;
                if !integer(&index) {
                    return Err(err("get index must be an integer", span));
                }
                return Ok(Type::Nullable(Box::new(Type::named("char"))));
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
            if let Ok(field_ty) = self.field_type(&receiver, method, span) {
                return self.callable_arguments(&field_ty, args, type_args, span);
            }
            let f = self.specialize_method(&receiver, method, span)?;
            let has_self = f.params.first().is_some_and(|p| p.name == "this");
            if f.throws {
                self.failure(span, true)?;
            }
            return self.arguments(&f, args, usize::from(has_self), type_args, span);
        }
        if let ExprKind::Path(p) = &callee.kind {
            return self.path_call(p, type_args, args, span);
        }
        let callable = self.expr(callee, None)?;
        self.callable_arguments(&callable, args, type_args, span)
    }
    fn callable_arguments(
        &mut self,
        ty: &Type,
        args: &[Argument],
        type_args: &[Type],
        span: Span,
    ) -> Result<Type> {
        let Type::Function(signature) = ty else {
            return Err(err("expression is not callable", span));
        };
        if !type_args.is_empty() {
            return Err(err(
                "function value does not accept generic arguments",
                span,
            ));
        }
        if signature.throws {
            self.failure(span, true)?;
        }
        // Reuse the same strict argument path for every callable, including ref storage invariance.
        let function = Function {
            name: "<callable>".into(),
            public: false,
            generics: vec![],
            params: signature
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| Parameter {
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    mutable: p.mutable,
                    span,
                })
                .collect(),
            return_type: (*signature.return_type).clone(),
            throws: signature.throws,
            body: vec![],
            span,
        };
        self.arguments(&function, args, 0, type_args, span)
    }
    fn path_call(
        &mut self,
        path: &[String],
        type_args: &[Type],
        args: &[Argument],
        span: Span,
    ) -> Result<Type> {
        // A lexical value always wins, even when it is not callable.
        if path.len() == 1 && self.lookup(&path[0], span).is_ok() {
            let value = Expr {
                kind: ExprKind::Path(path.to_vec()),
                span,
            };
            let ty = self.expr(&value, None)?;
            return self.callable_arguments(&ty, args, type_args, span);
        }
        let canonical = self.canonical(path);
        if path.len() == 1 {
            let t = Type::named(&path[0]);
            if numeric(&t) || name(&t) == "char" {
                if !type_args.is_empty() {
                    return Err(err(
                        "numeric conversion does not accept generic arguments",
                        span,
                    ));
                }
                arity(args, 1, span)?;
                // A conversion consumes the original unsigned magnitude, not a
                // literal contextualized to (and range-checked against) its target.
                let raw = Type::named("uint64");
                let hint = matches!(args[0].value.kind, ExprKind::UInt(_)).then_some(&raw);
                let actual = self.expr(&args[0].value, hint)?;
                let allowed = (numeric(&t) && numeric(&actual))
                    || (integer(&t) && name_is(&actual, "char"))
                    || (name_is(&t, "char") && (integer(&actual) || name_is(&actual, "char")));
                if !allowed {
                    return Err(err(
                        "scalar conversion requires numbers, or integers/char for char conversion",
                        span,
                    ));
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
        if !type_args.is_empty() && crate::stdlib::is_standard_callable(&canonical) {
            return Err(err("builtin does not accept generic arguments", span));
        }
        if crate::stdlib::is_standard_callable(&canonical) && args.iter().any(|arg| arg.mutable) {
            return Err(err("builtin does not accept ref arguments", span));
        }
        if let Some(builtin) = crate::stdlib::Builtin::from_name(&canonical) {
            return self.standard_builtin(builtin, args, span);
        }
        match canonical.as_str() {
            "weak" => {
                arity(args, 1, span)?;
                let target = self.expr(&args[0].value, None)?;
                if !(matches!(&target, Type::Slice(_))
                    || matches!(&target, Type::Function(_)) && !self.named_callable(&args[0].value)
                    || matches!(&target,Type::Named(n,_) if n == "List"))
                {
                    return Err(err(
                        "weak requires List, View, or an anonymous function",
                        span,
                    ));
                }
                return Ok(Type::Named("Weak".into(), vec![target]));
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
                let constructor = Function {
                    name: v.name.clone(),
                    public: false,
                    generics: e.generics.clone(),
                    params: v
                        .payload
                        .iter()
                        .enumerate()
                        .map(|(index, ty)| Parameter {
                            name: format!("value{index}"),
                            ty: ty.clone(),
                            mutable: false,
                            span,
                        })
                        .collect(),
                    return_type: Type::Named(
                        e.name.clone(),
                        e.generics.iter().map(|g| Type::named(&g.name)).collect(),
                    ),
                    throws: false,
                    body: vec![],
                    span,
                };
                return self.arguments(&constructor, args, 0, type_args, span);
            }
            if let Some(f) = self
                .methods
                .get(&(path[0].clone(), path[1].clone()))
                .copied()
            {
                if f.throws {
                    self.failure(span, true)?;
                }
                let owner = self.method_owners[&(path[0].clone(), path[1].clone())];
                let mut function = f.clone();
                function.generics.splice(0..0, owner.generics.clone());
                if let Some(receiver) = function.params.first_mut() {
                    receiver.ty = owner.target.clone();
                }
                return self.arguments(&function, args, 0, type_args, span);
            }
        }
        if let Some(f) = self.functions.get(&canonical).copied() {
            if f.throws {
                self.failure(span, true)?;
            }
            return self.arguments(f, args, 0, type_args, span);
        }
        Err(err(format!("unknown function `{canonical}`"), span))
    }
    fn standard_builtin(
        &mut self,
        builtin: crate::stdlib::Builtin,
        args: &[Argument],
        span: Span,
    ) -> Result<Type> {
        use crate::stdlib::{Signature as S, StringResult};
        let signature = builtin.signature();
        arity(args, signature.arity(), span)?;
        if let Some(arg) = args.iter().find(|arg| arg.mutable) {
            return Err(err("builtin does not accept ref arguments", arg.value.span));
        }
        let string = Type::named("string");
        match signature {
            S::Print => {
                self.expr(&args[0].value, None)?;
                Ok(Type::Unit)
            }
            S::Assert => {
                let bool_type = Type::named("bool");
                let actual = self.expr(&args[0].value, Some(&bool_type))?;
                self.require(&bool_type, &actual, span)?;
                Ok(Type::Unit)
            }
            S::Same | S::NumericSame(_) => {
                let first = self.expr(&args[0].value, None)?;
                if signature != S::Same && !numeric(&first) {
                    return Err(err("math function requires numeric input", span));
                }
                for arg in &args[1..] {
                    let literal = match name(&norm(&first)) {
                        "f32" if signature != S::Same => {
                            crate::stdlib::float_literal(&arg.value, 32)
                        }
                        "f64" if signature != S::Same => {
                            crate::stdlib::float_literal(&arg.value, 64)
                        }
                        _ => None,
                    };
                    let actual = self.expr(literal.as_ref().unwrap_or(&arg.value), Some(&first))?;
                    if signature == S::Same {
                        self.require(&first, &actual, span)?;
                    } else if norm(&first) != norm(&actual) {
                        return Err(err(
                            "math operands must have exactly the same numeric type",
                            arg.value.span,
                        ));
                    }
                }
                Ok(if signature == S::Same {
                    Type::Unit
                } else {
                    first
                })
            }
            S::NumericFloat(_) | S::NumericBool => {
                for arg in args {
                    let actual = self.expr(&arg.value, None)?;
                    if !numeric(&actual) {
                        return Err(err("math function requires numeric input", arg.value.span));
                    }
                }
                Ok(Type::named(if signature == S::NumericBool {
                    "bool"
                } else {
                    "float64"
                }))
            }
            S::Strings(_, result) => {
                for arg in args {
                    let actual = self.expr(&arg.value, Some(&string))?;
                    self.require(&string, &actual, arg.value.span)?;
                }
                Ok(match result {
                    StringResult::Bool => Type::named("bool"),
                    StringResult::String => string,
                    StringResult::List => Type::Named("List".into(), vec![string]),
                })
            }
            S::Join => {
                let view = Type::Slice(Box::new(string.clone()));
                let first = self.expr(&args[0].value, Some(&view))?;
                self.require(&view, &first, args[0].value.span)?;
                let second = self.expr(&args[1].value, Some(&string))?;
                self.require(&string, &second, args[1].value.span)?;
                Ok(string)
            }
        }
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
        self.valid_type_arguments(type_args, args, span)?;
        let mut bindings: BTreeMap<_, _> = f
            .generics
            .iter()
            .zip(type_args)
            .map(|(g, t)| (g.name.clone(), t.clone()))
            .collect();
        let generic_names: BTreeSet<_> = f.generics.iter().map(|g| g.name.clone()).collect();
        for (param, argument) in f.params[skip..].iter().zip(args) {
            if param.mutable != argument.mutable {
                return Err(err(
                    format!(
                        "parameter `{}` {} explicit ref",
                        param.name,
                        if param.mutable {
                            "requires"
                        } else {
                            "does not accept"
                        }
                    ),
                    argument.value.span,
                ));
            }
            if argument.mutable {
                self.place(&argument.value)?;
            }
        }
        let mut pending: Vec<_> = f.params[skip..].iter().zip(args).collect();
        while !pending.is_empty() {
            let index = pending
                .iter()
                .position(|(param, argument)| {
                    known_type(&self.hint(&param.ty, &f.generics, &bindings))
                        || !self.needs_context(&argument.value)
                })
                .unwrap_or(0);
            let (param, argument) = pending.remove(index);
            let hint = self.hint(&param.ty, &f.generics, &bindings);
            let value_type = self.expr(
                &argument.value,
                if hint == Type::Infer {
                    None
                } else {
                    Some(&hint)
                },
            )?;
            let actual = if argument.mutable {
                self.storage_type(&argument.value)?
            } else {
                value_type
            };
            let unbound = generic_names
                .iter()
                .filter(|n| !bindings.contains_key(*n))
                .cloned()
                .collect();
            self.infer(
                &param.ty,
                &actual,
                &unbound,
                &mut bindings,
                argument.value.span,
            )?;
            let expected = subst(&param.ty, &bindings);
            if argument.mutable {
                if !same_storage(&expected, &actual) {
                    return Err(err(
                        format!(
                            "ref parameter storage type must match exactly: expected {expected:?}, found {actual:?}"
                        ),
                        argument.value.span,
                    ));
                }
            } else {
                self.require(&expected, &actual, argument.value.span)?;
            }
        }
        self.finish_generics(&f.generics, &bindings, span)?;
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
fn statement_key(stmt: &Stmt) -> StatementKey {
    stmt as *const Stmt
}
fn returns(body: &[Stmt], exhaustive: &BTreeSet<StatementKey>) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) | StmtKind::Throw(_) => true,
        StmtKind::TryCatch {
            body, catch_body, ..
        } => returns(body, exhaustive) && returns(catch_body, exhaustive),
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && returns(then_body, exhaustive)
                && returns(else_body, exhaustive)
        }
        StmtKind::Match { arms, .. } => {
            exhaustive.contains(&statement_key(s))
                && !arms.is_empty()
                && arms.iter().all(|a| returns(&a.body, exhaustive))
        }
        StmtKind::Loop(body)
        | StmtKind::CFor {
            condition: None,
            body,
            ..
        } => !contains_loop_break(body),
        StmtKind::Block(b) | StmtKind::Scope(b) => returns(b, exhaustive),
        _ => false,
    })
}
// Only a break targeting this loop defeats the simple non-fallthrough proof.
// Nested loops consume their own breaks; new functions are not executed here.
fn contains_loop_break(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => contains_loop_break(then_body) || contains_loop_break(else_body),
        StmtKind::TryCatch {
            body, catch_body, ..
        } => contains_loop_break(body) || contains_loop_break(catch_body),
        StmtKind::Block(body) | StmtKind::Scope(body) => contains_loop_break(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| contains_loop_break(&a.body)),
        _ => false,
    })
}
fn contains_control(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) | StmtKind::Break | StmtKind::Continue => true,
        StmtKind::TryCatch {
            body, catch_body, ..
        } => contains_control(body) || contains_control(catch_body),
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => contains_control(then_body) || contains_control(else_body),
        StmtKind::CFor {
            init, step, body, ..
        } => {
            init.iter()
                .chain(step)
                .any(|clause| contains_control(std::slice::from_ref(clause.as_ref())))
                || contains_control(body)
        }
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
            if !inference_known(t) {
                return Err(err(
                    format!("cannot infer generic parameter `{n}` completely"),
                    span,
                ));
            }
            if let Some(existing) = bindings.get(n) {
                if !same_storage(existing, t) {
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
        (Type::Function(a), Type::Function(b)) if a.params.len() == b.params.len() => {
            for (a, b) in a.params.iter().zip(&b.params) {
                unify(&a.ty, &b.ty, names, bindings, span)?;
            }
            unify(&a.return_type, &b.return_type, names, bindings, span)?;
        }
        (Type::Nullable(a), Type::Nullable(b)) => unify(a, b, names, bindings, span)?,
        (Type::Nullable(a), b) if name(b) != "__null" => unify(a, b, names, bindings, span)?,
        (Type::Slice(a), Type::Slice(b) | Type::Array(b, _))
        | (Type::Array(a, _), Type::Array(b, _)) => unify(a, b, names, bindings, span)?,
        (Type::Slice(a), Type::Named(n, b)) if n == "List" && b.len() == 1 => {
            unify(a, &b[0], names, bindings, span)?
        }
        _ => {}
    }
    Ok(())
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
                StmtKind::CFor {
                    init,
                    condition,
                    step,
                    body,
                } => {
                    if let Some(init) = init {
                        walk(std::slice::from_ref(init.as_ref()), capture, out);
                    }
                    if let Some(condition) = condition {
                        expr(condition, capture, out);
                    }
                    walk(body, capture, out);
                    if let Some(step) = step {
                        walk(std::slice::from_ref(step.as_ref()), capture, out);
                    }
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
