mod standard;
use crate::ast::*;
use crate::hir::{
    self, BindingId, CheckedExpression, ErrorEffect, RegionId, Resolution, SemanticModel,
    ValueCategory,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, Diagnostic>;
type StatementKey = NodeId;
#[derive(Clone)]
struct Binding {
    id: BindingId,
    ty: Type,
    mutable: bool,
    // Provenance is not part of the structural callable type. Runtime still guards unknown origins.
    named_callable: bool,
}
#[derive(Clone)]
struct Scope {
    region: RegionId,
    bindings: BTreeMap<String, Binding>,
}
impl std::ops::Deref for Scope {
    type Target = BTreeMap<String, Binding>;
    fn deref(&self) -> &Self::Target {
        &self.bindings
    }
}
impl std::ops::DerefMut for Scope {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.bindings
    }
}
struct CaptureFrame {
    node: NodeId,
    region: RegionId,
    params: Vec<BindingId>,
    captures: BTreeMap<BindingId, hir::CaptureMode>,
}
struct Checker<'a> {
    semantics: SemanticModel,
    current_expr: NodeId,
    effect_events: u64,
    call_generics: BTreeMap<NodeId, Vec<Type>>,
    capture_frames: Vec<CaptureFrame>,
    functions: BTreeMap<String, &'a Function>,
    structs: BTreeMap<String, &'a StructDef>,
    enums: BTreeMap<String, &'a EnumDef>,
    methods: BTreeMap<(String, String), &'a Function>,
    interfaces: BTreeMap<String, &'a InterfaceDef>,
    implementations: Vec<&'a ImplDef>,
    method_owners: BTreeMap<(String, String), &'a ImplDef>,
    aliases: BTreeMap<String, String>,
    scopes: Vec<Scope>,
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
    refinements: Vec<BTreeMap<BindingId, Type>>,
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
fn norm_name(name: &str) -> &str {
    match name {
        "int" | "int64" => "i64",
        "int8" => "i8",
        "int16" => "i16",
        "int32" => "i32",
        "uint8" => "u8",
        "uint16" => "u16",
        "uint32" => "u32",
        "uint64" => "u64",
        "float32" => "f32",
        "float64" | "float" => "f64",
        _ => name,
    }
}
fn normalized_name(ty: &Type) -> &str {
    match ty {
        Type::Named(name, _) => norm_name(name),
        _ => name(ty),
    }
}
fn carries_task(ty: &Type) -> bool {
    match ty {
        Type::Named(name, args) => {
            name == "Task" || name == "__taskThrows" || args.iter().any(carries_task)
        }
        Type::Slice(inner) | Type::Array(inner, _) | Type::Nullable(inner) => carries_task(inner),
        Type::Function(function) => {
            function.params.iter().any(|p| carries_task(&p.ty))
                || carries_task(&function.return_type)
        }
        Type::Unit | Type::Infer | Type::Dyn(_) => false,
    }
}
fn norm_eq(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Named(an, aa), Type::Named(bn, ba)) => {
            norm_name(an) == norm_name(bn)
                && aa.len() == ba.len()
                && aa.iter().zip(ba).all(|(a, b)| norm_eq(a, b))
        }
        (Type::Slice(a), Type::Slice(b)) | (Type::Nullable(a), Type::Nullable(b)) => norm_eq(a, b),
        (Type::Array(a, n), Type::Array(b, m)) => n == m && norm_eq(a, b),
        (Type::Function(a), Type::Function(b)) => {
            a.throws == b.throws
                && a.params.len() == b.params.len()
                && a.params
                    .iter()
                    .zip(&b.params)
                    .all(|(a, b)| a.mutable == b.mutable && norm_eq(&a.ty, &b.ty))
                && norm_eq(&a.return_type, &b.return_type)
        }
        (Type::Unit, Type::Unit) | (Type::Infer, Type::Infer) => true,
        (Type::Dyn(a), Type::Dyn(b)) => a == b,
        _ => false,
    }
}
fn compatible(a: &Type, b: &Type) -> bool {
    match (a, b) {
        (Type::Infer, _) | (_, Type::Infer) => true,
        (Type::Nullable(_), Type::Named(n, _)) if norm_name(n) == "__null" => true,
        (Type::Nullable(e), Type::Nullable(a)) => compatible(e, a),
        (Type::Nullable(e), a) => compatible(e, a),
        (Type::Named(an, aa), Type::Named(bn, ba)) => {
            norm_name(an) == norm_name(bn)
                && aa.len() == ba.len()
                && aa.iter().zip(ba).all(|(a, b)| norm_eq(a, b))
        }
        (Type::Function(expected), Type::Function(actual)) => {
            expected.params.len() == actual.params.len()
                && expected
                    .params
                    .iter()
                    .zip(&actual.params)
                    .all(|(e, a)| e.mutable == a.mutable && norm_eq(&e.ty, &a.ty))
                && compatible(&expected.return_type, &actual.return_type)
                && (expected.throws || !actual.throws)
        }
        (Type::Slice(a), Type::Slice(b)) => same_storage(a, b),
        (Type::Array(a, n), Type::Array(b, m)) => n == m && same_storage(a, b),
        (Type::Slice(a), Type::Array(b, _)) => same_storage(a, b),
        (Type::Slice(a), Type::Named(n, args)) if norm_name(n) == "List" && args.len() == 1 => {
            same_storage(a, &args[0])
        }
        _ => norm_eq(a, b),
    }
}
fn integer(t: &Type) -> bool {
    matches!(
        normalized_name(t),
        "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
    )
}
fn numeric(t: &Type) -> bool {
    integer(t) || matches!(normalized_name(t), "f32" | "f64")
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
    inference_known(a) && inference_known(b) && norm_eq(a, b)
}
fn match_instance(
    pattern: &Type,
    actual: &Type,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
) -> bool {
    match (pattern, actual) {
        (Type::Named(n, args), actual) if args.is_empty() && names.contains(norm_name(n)) => {
            if !inference_known(actual) {
                return false;
            }
            let name = norm_name(n);
            if let Some(bound) = bindings.get(name) {
                same_storage(bound, actual)
            } else {
                bindings.insert(name.to_owned(), norm_type(actual));
                true
            }
        }
        (Type::Named(n, a), Type::Named(m, b)) => {
            norm_name(n) == norm_name(m)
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
        _ => same_storage(pattern, actual),
    }
}
fn norm_type(ty: &Type) -> Type {
    match ty {
        Type::Named(name, args) => Type::Named(
            norm_name(name).to_string(),
            args.iter().map(norm_type).collect(),
        ),
        Type::Slice(inner) => Type::Slice(Box::new(norm_type(inner))),
        Type::Array(inner, len) => Type::Array(Box::new(norm_type(inner)), *len),
        Type::Nullable(inner) => Type::Nullable(Box::new(norm_type(inner))),
        Type::Function(function) => Type::Function(function.map_types(norm_type)),
        other => other.clone(),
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
    checked(program.clone()).map(|_| ())
}
pub fn checked(mut program: Program) -> Result<hir::CheckedProgram> {
    standard::prepare(&mut program)?;
    hir::identify(&mut program)?;
    let semantics = check_identified(&program)?;
    Ok(hir::CheckedProgram::new(program, semantics))
}
fn check_identified(program: &Program) -> Result<SemanticModel> {
    let mut c = Checker {
        semantics: SemanticModel::declarations(program)?,
        current_expr: NodeId::default(),
        effect_events: 0,
        call_generics: BTreeMap::new(),
        capture_frames: Vec::new(),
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
                    norm_eq(&existing.target, &i.target)
                        && existing
                            .interface
                            .as_ref()
                            .is_some_and(|t| norm_eq(t, interface))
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
    c.validate_recursive_layouts()?;
    Ok(c.semantics)
}
impl Checker<'_> {
    /// Reject nominal aggregates whose by-value containment would be infinitely
    /// large. Recursion through managed/indirect storage (List, Array, Slice,
    /// Nullable, Task, callable values, Weak) stays legal and is represented by
    /// the VM's indirect layout table.
    fn validate_recursive_layouts(&self) -> Result<()> {
        for (name, declaration) in &self.structs {
            let args: Vec<Type> = declaration
                .generics
                .iter()
                .map(|generic| Type::Named(generic.name.clone(), vec![]))
                .collect();
            let bindings: BTreeMap<String, Type> = declaration
                .generics
                .iter()
                .zip(&args)
                .map(|(generic, arg)| (generic.name.clone(), arg.clone()))
                .collect();
            let mut stack = vec![Type::Named(name.clone(), args)];
            for field in &declaration.fields {
                let ty = subst(&field.ty, &bindings);
                self.check_direct_layout(&ty, &mut stack, 1, field.span)?;
            }
        }
        Ok(())
    }
    fn check_direct_layout(
        &self,
        ty: &Type,
        stack: &mut Vec<Type>,
        depth: usize,
        span: Span,
    ) -> Result<()> {
        if depth > 32 {
            return Err(err(
                "recursive aggregate layout exceeds the by-value containment bound",
                span,
            ));
        }
        match ty {
            Type::Nullable(_)
            | Type::Slice(_)
            | Type::Array(_, _)
            | Type::Function(_)
            | Type::Unit
            | Type::Infer
            | Type::Dyn(_) => Ok(()),
            Type::Named(name, args) if matches!(name.as_str(), "List" | "Task" | "Weak") => {
                let _ = args;
                Ok(())
            }
            Type::Named(name, args) => {
                if let Some(declaration) = self.structs.get(name) {
                    if args.len() != declaration.generics.len() {
                        return Ok(());
                    }
                    let key = Type::Named(name.clone(), args.clone());
                    if stack.iter().any(|previous| norm_eq(previous, &key)) {
                        return Err(err(
                            format!(
                                "recursive aggregate `{name}` embeds itself without indirection"
                            ),
                            span,
                        ));
                    }
                    let bindings: BTreeMap<String, Type> = declaration
                        .generics
                        .iter()
                        .map(|generic| generic.name.clone())
                        .zip(args.iter().cloned())
                        .collect();
                    stack.push(key);
                    for field in &declaration.fields {
                        let field_ty = subst(&field.ty, &bindings);
                        self.check_direct_layout(&field_ty, stack, depth + 1, field.span)?;
                    }
                    stack.pop();
                    Ok(())
                } else if self.enums.contains_key(name) {
                    // Tagged enum payloads are indirect nominal tables: a
                    // struct may point at an enum which references it back.
                    Ok(())
                } else {
                    Ok(())
                }
            }
        }
    }
    fn push_scope(&mut self, bindings: BTreeMap<String, Binding>) -> Result<()> {
        let id = RegionId(
            u32::try_from(self.semantics.regions.len())
                .map_err(|_| err("region ID overflow", Span::default()))?,
        );
        let parent = self.scopes.last().map(|s| s.region);
        self.semantics.regions.push(hir::Region {
            id,
            parent,
            bindings: vec![],
            defers: vec![],
        });
        self.scopes.push(Scope {
            region: id,
            bindings,
        });
        Ok(())
    }
    fn binding(
        &mut self,
        name: &str,
        ty: Type,
        mutable: bool,
        named_callable: bool,
        span: Span,
        declaration: Option<NodeId>,
    ) -> Result<Binding> {
        let id = BindingId(
            u32::try_from(self.semantics.bindings.len())
                .map_err(|_| err("binding ID overflow", span))?,
        );
        let region = self.scopes.last().expect("binding scope").region;
        self.semantics.regions[region.0 as usize].bindings.push(id);
        if let Some(node) = declaration {
            self.semantics
                .statement_bindings
                .entry(node)
                .or_default()
                .push(id);
        }
        self.semantics.bindings.push(hir::Binding {
            id,
            name: name.to_owned(),
            ty: ty.clone(),
            mutable,
            mode: hir::BindingMode::Value,
            region,
            declaration,
            span,
        });
        Ok(Binding {
            id,
            ty,
            mutable,
            named_callable,
        })
    }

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
        self.valid_type_allowing_tasks(&ty, span)?;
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
        if function.params.first().is_some_and(|p| p.name == "this") {
            function.params[0].ty = implementation.target.clone();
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
        fn fill(ty: &Type, generics: &[GenericParam], bindings: &BTreeMap<String, Type>) -> Type {
            match ty {
                Type::Named(name, args) if args.is_empty() => {
                    if let Some(bound) = bindings.get(name) {
                        bound.clone()
                    } else if generics.iter().any(|generic| &generic.name == name) {
                        Type::Infer
                    } else {
                        ty.clone()
                    }
                }
                Type::Named(name, args) => Type::Named(
                    name.clone(),
                    args.iter().map(|ty| fill(ty, generics, bindings)).collect(),
                ),
                Type::Slice(ty) => Type::Slice(Box::new(fill(ty, generics, bindings))),
                Type::Array(ty, len) => Type::Array(Box::new(fill(ty, generics, bindings)), *len),
                Type::Nullable(ty) => Type::Nullable(Box::new(fill(ty, generics, bindings))),
                Type::Function(function) => {
                    Type::Function(function.map_types(|ty| fill(&ty, generics, bindings)))
                }
                _ => ty.clone(),
            }
        }
        fill(pattern, generics, bindings)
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
        if norm_eq(actual, interface) {
            return true;
        }
        if let Type::Named(n, args) = actual
            && args.is_empty()
            && self
                .generic_bounds
                .get(n)
                .is_some_and(|bounds| bounds.iter().any(|b| norm_eq(b, interface)))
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
            norm_eq(&implemented, interface)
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
                if !instances.iter().any(|t| norm_eq(t, bound)) {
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
                    && !instances.iter().any(|t| norm_eq(t, &interface))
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
                if norm_eq(&subst(pattern, &inferred), &instance) {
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
                            .map(|t| subst(t, &actual_bindings))
                            .collect();
                        let b: Vec<_> = b
                            .bounds
                            .iter()
                            .map(|t| subst(t, &required_bindings))
                            .collect();
                        a.len() != b.len()
                            || a.iter()
                                .any(|bound| !b.iter().any(|other| norm_eq(bound, other)))
                            || b.iter()
                                .any(|bound| !a.iter().any(|other| norm_eq(bound, other)))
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
        self.effect_events = self.effect_events.saturating_add(1);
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
    fn refine(&self, e: &Expr, truth: bool) -> BTreeMap<BindingId, Type> {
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
                                id,
                                ty: Type::Nullable(t),
                                ..
                            }) = self.lookup(&p[0], value.span)
                            {
                                out.insert(id, *t);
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
        if *ret != Type::Infer {
            self.valid_type(ret, span)?;
        }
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
        self.push_scope(BTreeMap::new())?;
        self.capture_frames.push(CaptureFrame {
            node: self.current_expr,
            region: self.scopes.last().expect("closure scope").region,
            params: vec![],
            captures: BTreeMap::new(),
        });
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
            let binding = self.binding(&p.name, t, true, false, p.span, None)?;
            self.capture_frames
                .last_mut()
                .expect("closure capture frame")
                .params
                .push(binding.id);
            if p.mutable {
                self.semantics.bindings[binding.id.0 as usize].mode = hir::BindingMode::Ref;
            }
            self.scopes
                .last_mut()
                .unwrap()
                .insert(p.name.clone(), binding);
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
        let frame = self.capture_frames.pop().expect("closure capture frame");
        self.semantics.closures.insert(
            frame.node,
            hir::CheckedClosure {
                region: frame.region,
                params: frame.params,
                captures: frame
                    .captures
                    .into_iter()
                    .map(|(binding, mode)| hir::Capture { binding, mode })
                    .collect(),
                task_body: false,
            },
        );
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
        self.valid_type_impl(t, s, true)
    }
    fn valid_type_allowing_tasks(&self, t: &Type, s: Span) -> Result<()> {
        self.valid_type_impl(t, s, false)
    }
    fn valid_type_impl(&self, t: &Type, s: Span, reject_tasks: bool) -> Result<()> {
        if reject_tasks && carries_task(t) {
            return Err(err("task handles cannot escape their owner", s));
        }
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
                    self.valid_type_impl(a, s, reject_tasks)?;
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
            Type::Slice(t) | Type::Array(t, _) | Type::Nullable(t) => {
                self.valid_type_impl(t, s, reject_tasks)?
            }
            Type::Dyn(n) => {
                if !self.interfaces.contains_key(n) {
                    return Err(err(format!("unknown interface `{n}`"), s));
                }
            }
            Type::Function(f) => {
                for p in &f.params {
                    self.valid_type_impl(&p.ty, s, reject_tasks)?;
                }
                self.valid_type_impl(&f.return_type, s, reject_tasks)?;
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
        self.scopes.clear();
        self.push_scope(BTreeMap::new())?;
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
        let mut params = Vec::new();
        for p in &f.params {
            let ty = if p.name == "this" {
                receiver
                    .cloned()
                    .ok_or_else(|| err("self is only valid in methods", p.span))?
            } else {
                self.valid_type(&p.ty, p.span)?;
                p.ty.clone()
            };
            let binding = self.binding(&p.name, ty, p.name != "this", false, p.span, None)?;
            self.semantics.bindings[binding.id.0 as usize].mode = if p.name == "this" {
                hir::BindingMode::Receiver
            } else if p.mutable {
                hir::BindingMode::Ref
            } else {
                hir::BindingMode::Value
            };
            params.push(binding.id);
            if self.scopes[0].insert(p.name.clone(), binding).is_some() {
                return Err(err("duplicate parameter", p.span));
            }
        }
        let canonical = match receiver {
            Some(ty) => format!("{}::{}", name(ty), f.name),
            None => f.name.clone(),
        };
        let symbol = self
            .semantics
            .symbol(&canonical)
            .ok_or_else(|| err("function is missing its checked symbol", f.span))?;
        self.semantics.functions.insert(
            symbol,
            hir::CheckedFunction {
                region: self.scopes[0].region,
                params,
            },
        );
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
        self.push_scope(BTreeMap::new())?;
        for stmt in body {
            self.stmt(stmt)?;
        }
        self.scopes.pop();
        Ok(())
    }
    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        self.semantics
            .statement_regions
            .insert(s.id, self.scopes.last().expect("statement scope").region);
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
                let named_callable = self.named_callable(value);
                let binding =
                    self.binding(name, inferred, *mutable, named_callable, s.span, Some(s.id))?;
                let frame = self.scopes.last_mut().unwrap();
                if frame.contains_key(name) {
                    return Err(err(
                        format!("duplicate binding `{name}` in the same scope"),
                        s.span,
                    ));
                }
                frame.insert(name.clone(), binding);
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
                self.record_expression(target, ty.clone(), ErrorEffect::Infallible);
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
                        let id = self.lookup(&p[0], target.span)?.id;
                        for r in &mut self.refinements {
                            r.remove(&id);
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
                if carries_task(&actual) {
                    return Err(err("task handles cannot escape their owner", s.span));
                }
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
                self.push_scope(BTreeMap::new())?;
                let binding = self.binding(
                    error,
                    Type::named("Error"),
                    false,
                    false,
                    s.span,
                    Some(s.id),
                )?;
                self.scopes
                    .last_mut()
                    .unwrap()
                    .insert(error.clone(), binding);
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
                self.push_scope(BTreeMap::new())?;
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
                self.push_scope(BTreeMap::new())?;
                let binding = self.binding(name, ty, false, false, s.span, Some(s.id))?;
                self.scopes
                    .last_mut()
                    .unwrap()
                    .insert(name.clone(), binding);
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
                let region = self.scopes.last().expect("defer scope").region;
                self.semantics.regions[region.0 as usize].defers.push(s.id);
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
                for (index, arm) in arms.iter().enumerate() {
                    self.push_scope(BTreeMap::new())?;
                    let region = self.scopes.last().expect("match arm scope").region;
                    let pattern =
                        self.pattern(&arm.pattern, &ty, arm.span, &mut covered, &mut wildcard)?;
                    self.semantics
                        .match_arm_patterns
                        .insert((s.id, index), pattern);
                    self.semantics.match_arm_bindings.insert(
                        (s.id, index),
                        self.semantics.regions[region.0 as usize].bindings.clone(),
                    );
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
                    self.semantics.exhaustive_matches.insert(s.id);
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
    ) -> Result<hir::CheckedPattern> {
        use hir::CheckedPattern as C;
        Ok(match p {
            Pattern::Wildcard => {
                *wildcard = true;
                C::Wildcard
            }
            Pattern::Binding(n) => {
                if self.scopes.last().expect("pattern scope").contains_key(n) {
                    return Err(err("duplicate pattern binding", s));
                }
                *wildcard = true;
                let binding = self.binding(n, ty.clone(), false, false, s, None)?;
                let id = binding.id;
                self.scopes.last_mut().unwrap().insert(n.clone(), binding);
                C::Binding(id)
            }
            Pattern::Bool(b) => {
                self.require(&Type::named("bool"), ty, s)?;
                covered.insert(b.to_string());
                C::Bool(*b)
            }
            Pattern::Int(n) => {
                if !integer(ty) {
                    return Err(err("integer pattern on a non-integer value", s));
                }
                C::Int(*n)
            }
            Pattern::String(n) => {
                self.require(&Type::named("string"), ty, s)?;
                C::String(n.clone())
            }
            Pattern::Variant(path, args) => {
                let variant = path.last().ok_or_else(|| err("empty variant path", s))?;
                let (n, types) = match ty {
                    Type::Named(n, a) => (n, a),
                    _ => return Err(err("variant pattern requires an enum", s)),
                };
                if path.len() > 1 && self.canonical(&path[..path.len() - 1]) != *n {
                    return Err(err("enum pattern owner does not match the scrutinee", s));
                }
                let (tag, payload): (usize, Vec<Type>) = {
                    let e = self
                        .enums
                        .get(n)
                        .ok_or_else(|| err("unknown enum variant", s))?;
                    let (tag, v) = e
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, v)| &v.name == variant)
                        .ok_or_else(|| err("unknown enum variant", s))?;
                    let bindings = e
                        .generics
                        .iter()
                        .zip(types)
                        .map(|(g, t)| (g.name.clone(), t.clone()))
                        .collect();
                    (tag, v.payload.iter().map(|t| subst(t, &bindings)).collect())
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
                let owner = self
                    .semantics
                    .type_symbol(n)
                    .ok_or_else(|| err("enum pattern has no declaration identity", s))?;
                let mut patterns = Vec::new();
                for (p, t) in args.iter().zip(payload) {
                    let mut dummy = BTreeSet::new();
                    let mut dw = false;
                    patterns.push(self.pattern(p, &t, s, &mut dummy, &mut dw)?);
                }
                C::Variant {
                    owner,
                    tag,
                    payload: patterns,
                }
            }
        })
    }
    fn resolution(&self, e: &Expr) -> Option<Resolution> {
        if let ExprKind::Path(path) = &e.kind
            && path.len() == 1
            && let Ok(binding) = self.lookup(&path[0], e.span)
        {
            return Some(Resolution::Binding(binding.id));
        }
        if let Some(path) = field_chain(e) {
            if matches!(&e.kind, ExprKind::Path(p) if p.len() > 1)
                || self.lookup(&path[0], e.span).is_err()
            {
                let canonical = self.canonical(&path);
                if let Some((name, variant)) = canonical.rsplit_once("::")
                    && let Some(owner) = self.semantics.type_symbol(name)
                    && let Some(enumeration) = self.semantics.enums.get(&owner)
                    && let Some(tag) = enumeration.variants.iter().position(|v| v.name == variant)
                {
                    return Some(Resolution::Variant { owner, tag });
                }
                if let Some(id) = self.semantics.symbol(&canonical) {
                    let symbol = &self.semantics.symbols[id.0 as usize];
                    return Some(match symbol.kind {
                        hir::SymbolKind::Variant => Resolution::Variant {
                            owner: symbol.owner?,
                            tag: symbol.index?,
                        },
                        hir::SymbolKind::Field => Resolution::Field {
                            owner: symbol.owner?,
                            index: symbol.index?,
                        },
                        _ => Resolution::Symbol(id),
                    });
                }
                if crate::stdlib::is_standard_callable(&canonical) {
                    return Some(Resolution::Builtin(canonical));
                }
            }
        }
        match &e.kind {
            ExprKind::Field { base, name: field } | ExprKind::SafeField { base, name: field } => {
                let ty = &self.semantics.expressions.get(&base.id)?.ty;
                let owner_name = name(non_nullable(ty));
                if let Some(owner) = self.semantics.type_symbol(owner_name)
                    && let Some(declaration) = self.semantics.structs.get(&owner)
                    && let Some(index) = declaration
                        .fields
                        .iter()
                        .position(|entry| &entry.name == field)
                {
                    // Instance field access wins over a same-named method, as
                    // in field_type. Namespace/static method resolution is separate.
                    return Some(Resolution::Field { owner, index });
                }
                let id = self.semantics.symbol(&format!("{owner_name}::{field}"))?;
                let symbol = &self.semantics.symbols[id.0 as usize];
                Some(if symbol.kind == hir::SymbolKind::Field {
                    Resolution::Field {
                        owner: symbol.owner?,
                        index: symbol.index?,
                    }
                } else if let Some(owner) = symbol.owner
                    && self.semantics.symbols[owner.0 as usize].kind == hir::SymbolKind::Interface
                {
                    Resolution::InterfaceMethod {
                        interface: owner,
                        method: id,
                    }
                } else {
                    Resolution::Symbol(id)
                })
            }
            ExprKind::Struct { name: path, .. } => self
                .semantics
                .type_symbol(&path.join("::"))
                .or_else(|| self.semantics.type_symbol(&self.canonical(path)))
                .map(Resolution::Symbol),
            ExprKind::Call { callee, .. } => self.resolution(callee).or_else(|| {
                self.semantics
                    .expressions
                    .get(&callee.id)
                    .filter(|e| matches!(e.ty, Type::Function(_)))
                    .map(|_| Resolution::Indirect)
            }),
            _ => None,
        }
    }
    fn checked_place(
        &self,
        e: &Expr,
        ty: &Type,
        resolution: &Option<Resolution>,
    ) -> Option<hir::Place> {
        if matches!(e.kind, ExprKind::Path(_))
            && let Some(Resolution::Binding(id)) = resolution
        {
            let binding = &self.semantics.bindings[id.0 as usize];
            return Some(hir::Place {
                root: *id,
                region: binding.region,
                storage_type: binding.ty.clone(),
                projections: vec![],
            });
        }
        let (base, projection) = match (&e.kind, resolution) {
            (ExprKind::Field { base, .. }, Some(Resolution::Field { owner, index })) => (
                base.as_ref(),
                hir::Projection::Field {
                    owner: *owner,
                    index: *index,
                },
            ),
            (ExprKind::Field { base, name: field }, _)
                if field == "message"
                    && self
                        .semantics
                        .expressions
                        .get(&base.id)
                        .is_some_and(|e| name(non_nullable(&e.ty)) == "Error") =>
            {
                (base.as_ref(), hir::Projection::ErrorMessage)
            }
            (ExprKind::Index { base, index }, _)
                if self
                    .semantics
                    .expressions
                    .get(&base.id)
                    .is_some_and(|e| name(non_nullable(&e.ty)) != "string") =>
            {
                (
                    base.as_ref(),
                    if matches!(index.kind, ExprKind::Range { .. }) {
                        hir::Projection::Slice {
                            expression: index.id,
                        }
                    } else {
                        hir::Projection::Index {
                            expression: index.id,
                        }
                    },
                )
            }
            _ => return None,
        };
        let base = self.semantics.expressions.get(&base.id)?;
        let mut place = base.place.clone()?;
        // A nullable proof narrows a read, never the underlying cell layout.
        while matches!(place.storage_type, Type::Nullable(_)) {
            if matches!(base.ty, Type::Nullable(_)) {
                return None;
            }
            let Type::Nullable(inner) = std::mem::replace(&mut place.storage_type, Type::Unit)
            else {
                unreachable!("nullable storage type");
            };
            place.projections.push(hir::Projection::NullablePayload);
            place.storage_type = *inner;
        }
        place.projections.push(projection);
        place.storage_type = ty.clone();
        Some(place)
    }
    fn record_capture(&mut self, id: BindingId) {
        let binding = &self.semantics.bindings[id.0 as usize];
        for frame in &mut self.capture_frames {
            if !self
                .semantics
                .region_is_within(binding.region, frame.region)
            {
                let mode = if binding.mode != hir::BindingMode::Value {
                    hir::CaptureMode::Borrowed
                } else if binding.mutable {
                    hir::CaptureMode::SharedCell
                } else {
                    hir::CaptureMode::Copy
                };
                frame.captures.entry(id).or_insert(mode);
            }
        }
    }
    fn record_expression(&mut self, e: &Expr, ty: Type, effect: ErrorEffect) {
        if e.id == NodeId::default() {
            return;
        } // Checker-created helper, not a source node.
        let resolution = self.resolution(e);
        let place = self.checked_place(e, &ty, &resolution);
        if let Some(place) = &place {
            self.record_capture(place.root);
        }
        // Indirect calls use the callable cell even when the callee path is
        // checked as a helper rather than an evaluated source value.
        if matches!(e.kind, ExprKind::Call { .. })
            && let Some(Resolution::Binding(id)) = &resolution
        {
            self.record_capture(*id);
        }
        let category = match (&e.kind, &resolution) {
            (ExprKind::Path(_), Some(Resolution::Binding(_))) => ValueCategory::Location,
            (ExprKind::Field { base, .. }, Some(Resolution::Field { .. }))
                if self
                    .semantics
                    .expressions
                    .get(&base.id)
                    .is_some_and(|e| e.category == ValueCategory::Location) =>
            {
                ValueCategory::Location
            }
            (ExprKind::Index { base, index }, _)
                if !matches!(index.kind, ExprKind::Range { .. })
                    && self.semantics.expressions.get(&base.id).is_some_and(|e| {
                        e.category == ValueCategory::Location && name(&e.ty) != "string"
                    }) =>
            {
                ValueCategory::Location
            }
            _ => ValueCategory::Value,
        };
        self.semantics.expressions.insert(
            e.id,
            CheckedExpression {
                ownership: hir::ownership(&ty),
                ty,
                region: self.scopes.last().expect("expression scope").region,
                category: if place.is_some() {
                    ValueCategory::Location
                } else {
                    category
                },
                place,
                resolution,
                generic_args: self.call_generics.get(&e.id).cloned().unwrap_or_default(),
                error_effect: effect,
            },
        );
    }
    fn expr(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Type> {
        let saved = self.current_expr;
        self.current_expr = e.id;
        let before = self.effect_events;
        let result = self.expr_inner(e, expected);
        // Checking a body does not execute it at closure/task creation. Do not
        // leak body Error effects into an enclosing nonthrowing call's effects.
        if matches!(e.kind, ExprKind::Closure { .. } | ExprKind::Spawn(_)) {
            self.effect_events = before;
        }
        if matches!(e.kind, ExprKind::Spawn(_))
            && let Some(closure) = self.semantics.closures.get_mut(&e.id)
        {
            closure.task_body = true;
        }
        self.current_expr = saved;
        if let Ok(ty) = &result {
            let effect =
                if self.effect_events != before && !matches!(e.kind, ExprKind::Closure { .. }) {
                    ErrorEffect::MayThrow
                } else {
                    ErrorEffect::Infallible
                };
            self.record_expression(e, ty.clone(), effect);
            // Direct callee names do not run through value inference (generic
            // signatures need the call's context). Preserve their checked target.
            if let ExprKind::Call { callee, .. } = &e.kind
                && !self.semantics.expressions.contains_key(&callee.id)
                && let Some(resolution) = self.resolution(callee)
            {
                let function = match &resolution {
                    Resolution::Symbol(id) => {
                        let symbol = &self.semantics.symbols[id.0 as usize];
                        let path = symbol
                            .name
                            .split("::")
                            .map(str::to_owned)
                            .collect::<Vec<_>>();
                        self.value_function(&path)
                    }
                    _ => None,
                };
                let callee_type = if let Some(f) = function {
                    let call = self.semantics.method_calls.get(&e.id);
                    let args = if let Some(call) = call {
                        call.owner_args
                            .iter()
                            .chain(&call.method_args)
                            .cloned()
                            .collect()
                    } else {
                        self.call_generics.get(&e.id).cloned().unwrap_or_default()
                    };
                    let mut bindings: BTreeMap<_, _> = f
                        .generics
                        .iter()
                        .zip(args)
                        .map(|(g, t)| (g.name.clone(), t))
                        .collect();
                    if let Some(call) = call {
                        let method = &self.semantics.methods[&call.method];
                        bindings.insert("Self".into(), subst(&method.target, &bindings));
                    }
                    let mut signature = specialize(&f, &bindings);
                    if let Some(call) = call
                        && let ExprKind::Field { base, .. } = &callee.kind
                        && call.receiver == Some(base.id)
                    {
                        signature.params.remove(0);
                    }
                    Type::Function(FunctionType::from_function(&signature))
                } else if let Resolution::Binding(id) = resolution {
                    self.semantics.bindings[id.0 as usize].ty.clone()
                } else if let ExprKind::Call { args, .. } = &e.kind {
                    Type::Function(FunctionType {
                        params: args
                            .iter()
                            .map(|a| FunctionParameter {
                                ty: self
                                    .semantics
                                    .expressions
                                    .get(&a.value.id)
                                    .expect("checked argument")
                                    .ty
                                    .clone(),
                                mutable: a.mutable,
                            })
                            .collect(),
                        return_type: Box::new(ty.clone()),
                        throws: effect == ErrorEffect::MayThrow,
                    })
                } else {
                    unreachable!()
                };
                self.record_expression(callee, callee_type, ErrorEffect::Infallible);
            }
        }
        if let ExprKind::Call { args, .. } = &e.kind {
            for arg in args.iter().filter(|a| a.mutable) {
                if let Some(checked) = self.semantics.expressions.get_mut(&arg.value.id) {
                    checked.ownership = hir::Ownership::Borrowed;
                }
            }
        }
        result
    }
    fn expr_inner(&mut self, e: &Expr, expected: Option<&Type>) -> Result<Type> {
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
                    && normalized_name(t) == "u64"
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
                .filter(|t| matches!(normalized_name(t), "f32" | "f64"))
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
                        .find_map(|f| f.get(&binding.id))
                        .cloned()
                        .unwrap_or(binding.ty)
                } else if let Some(function) = self.value_function(p) {
                    self.function_value(&function, expected, e.span)?
                } else if let Some((en, variant)) =
                    self.canonical(p)
                        .rsplit_once("::")
                        .and_then(|(owner, variant)| {
                            self.enums.get(owner).map(|en| (*en, variant.to_owned()))
                        })
                {
                    if en
                        .variants
                        .iter()
                        .any(|v| v.name == variant && v.payload.is_empty())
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
                        self.valid_type_allowing_tasks(expected.unwrap(), e.span)?;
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
                let owner = self
                    .semantics
                    .type_symbol(&n)
                    .expect("checked struct declaration");
                self.semantics.struct_constructions.insert(
                    e.id,
                    hir::StructConstruction {
                        owner,
                        fields: fields
                            .iter()
                            .map(|(name, value)| {
                                (
                                    definition
                                        .fields
                                        .iter()
                                        .position(|field| &field.name == name)
                                        .expect("checked constructed field"),
                                    value.id,
                                )
                            })
                            .collect(),
                    },
                );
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
                if let Some(path) = field_chain(e)
                    && self.lookup(&path[0], e.span).is_err()
                    && let Some((en, variant)) =
                        self.canonical(&path)
                            .rsplit_once("::")
                            .and_then(|(owner, variant)| {
                                self.enums.get(owner).map(|en| (*en, variant.to_owned()))
                            })
                    && en
                        .variants
                        .iter()
                        .any(|v| v.name == variant && v.payload.is_empty())
                {
                    return self.enum_constant_type(en, expected, e.span);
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
                let inner = if let Type::Nullable(inner) = t {
                    inner
                } else if let Ok(Type::Nullable(inner)) = self.storage_type(left) {
                    // A proof narrows this read, not the binding's storage type.
                    inner
                } else {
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
        let mut name = path.join("::");
        let mut seen = BTreeSet::new();
        for _ in 0..32 {
            let split = name.find("::");
            let first = split.map_or(name.as_str(), |index| &name[..index]);
            if self.structs.contains_key(first)
                || self.enums.contains_key(first)
                || self.interfaces.contains_key(first)
                || self.generics.contains(first)
            {
                break;
            }
            let Some(alias) = self.aliases.get(first) else {
                break;
            };
            if !seen.insert(first.to_owned()) {
                break;
            }
            let rest = split.map_or("", |index| &name[index..]);
            let mut expanded = String::with_capacity(alias.len() + rest.len());
            expanded.push_str(alias);
            expanded.push_str(rest);
            name = expanded;
        }
        let name = name.trim_start_matches("std::");
        if name.contains('.') {
            name.replace('.', "::")
        } else {
            name.to_owned()
        }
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
            let result = self.arguments(&f, args, usize::from(has_self), type_args, span)?;
            if let Type::Named(owner, owner_args) = &receiver
                && let Some(method_id) = self.semantics.symbol(&format!("{owner}::{method}"))
                && self.semantics.methods.contains_key(&method_id)
            {
                self.semantics.method_calls.insert(
                    self.current_expr,
                    hir::CheckedMethodCall {
                        method: method_id,
                        owner_args: owner_args.clone(),
                        method_args: self
                            .call_generics
                            .get(&self.current_expr)
                            .cloned()
                            .unwrap_or_default(),
                        receiver: has_self.then_some(base.id),
                    },
                );
            }
            return Ok(result);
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
                id: Default::default(),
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
        if let Some(host) = crate::stdlib::HostCall::from_name(&canonical) {
            return self.host_call(host, args, span);
        }
        if canonical == "clone" {
            if !type_args.is_empty() {
                return Err(err("builtin does not accept generic arguments", span));
            }
            if args.iter().any(|arg| arg.mutable) {
                return Err(err("builtin does not accept ref arguments", span));
            }
            arity(args, 1, span)?;
            return self.expr(&args[0].value, None);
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
        if let Some((owner, variant)) = canonical.rsplit_once("::") {
            if let Some(e) = self.enums.get(owner).copied()
                && let Some(v) = e.variants.iter().find(|v| v.name == variant)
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
        }
        if let Some((owner_name, method_name)) = canonical.rsplit_once("::") {
            let key = (owner_name.to_owned(), method_name.to_owned());
            if let Some(f) = self.methods.get(&key).copied() {
                if f.throws {
                    self.failure(span, true)?;
                }
                let owner = self.method_owners[&key];
                let mut function = f.clone();
                function.generics.splice(0..0, owner.generics.clone());
                if function.params.first().is_some_and(|p| p.name == "this") {
                    function.params[0].ty = owner.target.clone();
                }
                let result = self.arguments(&function, args, 0, type_args, span)?;
                let method = self
                    .semantics
                    .symbol(&canonical)
                    .ok_or_else(|| err("static method has no checked symbol", span))?;
                let all = self
                    .call_generics
                    .get(&self.current_expr)
                    .cloned()
                    .unwrap_or_default();
                let count = owner.generics.len();
                self.semantics.method_calls.insert(
                    self.current_expr,
                    hir::CheckedMethodCall {
                        method,
                        owner_args: all[..count].to_vec(),
                        method_args: all[count..].to_vec(),
                        receiver: f
                            .params
                            .first()
                            .is_some_and(|p| p.name == "this")
                            .then(|| args[0].value.id),
                    },
                );
                return Ok(result);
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
                    let literal = match normalized_name(&first) {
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
                    } else if !norm_eq(&first, &actual) {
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
                    StringResult::Int => Type::named("int"),
                    StringResult::String => string,
                    StringResult::List => Type::Named("List".into(), vec![string]),
                    StringResult::CharList => Type::Named("List".into(), vec![Type::named("char")]),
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
        self.call_generics.insert(
            self.current_expr,
            f.generics
                .iter()
                .map(|g| bindings[&g.name].clone())
                .collect(),
        );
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
    stmt.id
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
    match normalized_name(ty) {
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
