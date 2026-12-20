//! Checked standard-call typing. Host helpers never participate in inference.
use super::*;
use crate::stdlib::{HostCall, ParameterConstraint as P, ResultConstraint as R};

impl Checker<'_> {
    pub(super) fn host_call(
        &mut self,
        call: HostCall,
        args: &[Argument],
        span: Span,
    ) -> Result<Type> {
        let contract = call.contract();
        contract
            .check_shape(args.len(), args.iter().any(|a| a.mutable), 0)
            .map_err(|e| err(e.to_string(), span))?;
        let mut types: Vec<Option<Type>> = vec![None; args.len()];
        let mut callback_throws = false;
        // An empty first collection can use an explicitly typed callback as
        // context. Check each argument once, including closure capture/effects.
        if contract.callback_argument().is_some() && self.needs_context(&args[0].value) {
            let callback = contract.callback_argument().expect("callback contract");
            if call == HostCall::CollectionFold {
                types[1] = Some(self.expr(&args[1].value, None)?);
            }
            let signature = self.expr(&args[callback].value, None)?;
            let Type::Function(f) = &signature else {
                return Err(err(
                    "collection callback must be a function",
                    args[callback].value.span,
                ));
            };
            let element_index = usize::from(call == HostCall::CollectionFold);
            let element = f
                .params
                .get(element_index)
                .filter(|p| inference_known(&p.ty))
                .ok_or_else(|| {
                    err(
                        "empty collection requires a known callback element type",
                        span,
                    )
                })?
                .ty
                .clone();
            types[callback] = Some(signature);
            types[0] = Some(self.expr(&args[0].value, Some(&Type::Slice(Box::new(element))))?);
        }
        for (index, constraint) in contract.parameters.iter().copied().enumerate() {
            let first_element = types.first().and_then(Option::as_ref).and_then(element);
            let seed = types.get(1).and_then(Option::as_ref).cloned();
            let hint = constraint.type_hint().or_else(|| {
                first_element
                    .as_ref()
                    .and_then(|element| constraint.callback_hint(element, seed.as_ref()))
            });
            let actual = match types[index].take() {
                Some(t) => t,
                None => self.expr(&args[index].value, hint.as_ref())?,
            };
            let at = args[index].value.span;
            match constraint {
                P::Any => {}
                P::Numeric => {
                    if !numeric(&actual) {
                        return Err(err("numeric input required", at));
                    }
                }
                P::Bool | P::String | P::StringView | P::ByteView => {
                    self.require(
                        &constraint.type_hint().expect("concrete constraint"),
                        &actual,
                        at,
                    )?;
                }
                P::CollectionView => {
                    if element(&actual).filter(inference_known).is_none() {
                        return Err(err(
                            "collection requires a known List, Array or View element type",
                            at,
                        ));
                    }
                }
                P::PredicateOfFirst | P::FoldStep | P::LessOfFirst => {
                    let element = first_element
                        .ok_or_else(|| err("collection element type is unknown", at))?;
                    let expected = constraint
                        .callback_hint(&element, seed.as_ref())
                        .ok_or_else(|| err("collection seed type is unknown", at))?;
                    let (Type::Function(expected), Type::Function(actual_function)) =
                        (&expected, &actual)
                    else {
                        return Err(err("collection callback must be a function", at));
                    };
                    if expected.params.len() != actual_function.params.len()
                        || expected
                            .params
                            .iter()
                            .zip(&actual_function.params)
                            .any(|(e, a)| a.mutable || !same_storage(&e.ty, &a.ty))
                    {
                        return Err(err(
                            "collection callback parameter type/ref mode must match exactly",
                            at,
                        ));
                    }
                    self.require(&expected.return_type, &actual_function.return_type, at)?;
                    callback_throws = actual_function.throws;
                }
                // These are existing scalar/weak constraints, not HostCall contracts.
                P::SameAsFirst | P::NumericSameAsFirst | P::ManagedWeakTarget => {
                    return Err(err("invalid host call contract", span));
                }
            }
            types[index] = Some(actual);
        }
        if contract.throws_with_callback(callback_throws) {
            self.failure(span, true)?;
        }
        if let Some(result) = contract.result.concrete_type() {
            return Ok(result);
        }
        match contract.result {
            R::ElementOfFirstNullable => Ok(Type::Nullable(Box::new(
                element(types[0].as_ref().expect("checked first argument"))
                    .expect("checked collection"),
            ))),
            R::ListOfFirst => Ok(Type::Named(
                "List".into(),
                vec![
                    element(types[0].as_ref().expect("checked first argument"))
                        .expect("checked collection"),
                ],
            )),
            R::SameAsSecond => Ok(types[1].clone().expect("checked seed")),
            _ => Err(err("invalid host result contract", span)),
        }
    }
}

/// Standard records are real, canonical declarations in the checked snapshot,
/// not an execution proxy. Rechecking a snapshot installs them idempotently.
pub(super) fn prepare(program: &mut Program) -> Result<()> {
    let aliases: BTreeMap<_, _> = program
        .items
        .iter()
        .filter_map(|item| {
            let Item::Use(u) = item else {
                return None;
            };
            Some((
                u.alias.clone().or_else(|| u.path.last().cloned())?,
                u.path.join("::"),
            ))
        })
        .collect();
    let declared: BTreeSet<_> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Struct(s) => Some(s.name.clone()),
            Item::Enum(e) => Some(e.name.clone()),
            Item::Interface(i) => Some(i.name.clone()),
            _ => None,
        })
        .collect();
    let mut canonicalizer = Records {
        aliases,
        shadowed: declared,
    };
    for item in &mut program.items {
        let mut added = Vec::new();
        match item {
            Item::Function(f) => canonicalizer.function(f),
            Item::Struct(s) => {
                canonicalizer.generics(&mut s.generics, &mut added);
                for field in &mut s.fields {
                    canonicalizer.ty(&mut field.ty);
                }
            }
            Item::Enum(e) => {
                canonicalizer.generics(&mut e.generics, &mut added);
                for variant in &mut e.variants {
                    for t in &mut variant.payload {
                        canonicalizer.ty(t);
                    }
                }
            }
            Item::Impl(i) => {
                canonicalizer.generics(&mut i.generics, &mut added);
                canonicalizer.ty(&mut i.target);
                if let Some(t) = &mut i.interface {
                    canonicalizer.ty(t);
                }
                for f in &mut i.methods {
                    canonicalizer.function(f);
                }
            }
            Item::Interface(i) => {
                canonicalizer.generics(&mut i.generics, &mut added);
                for f in &mut i.methods {
                    canonicalizer.function(f);
                }
            }
            Item::Use(_) => {}
        }
        canonicalizer.remove_added(&added);
    }
    for record in crate::stdlib::RECORDS {
        let definition = record.definition(Span::default());
        if let Some(existing) = program.items.iter().find_map(|item| match item {
            Item::Struct(s) if s.name == record.name => Some(s),
            _ => None,
        }) {
            // Source attribution may legitimately change when linking/saving a
            // snapshot; spans are not the identity or layout of a record.
            if existing.public != definition.public
                || existing.generics != definition.generics
                || existing.fields.len() != definition.fields.len()
                || existing
                    .fields
                    .iter()
                    .zip(&definition.fields)
                    .any(|(a, b)| a.name != b.name || a.public != b.public || a.ty != b.ty)
            {
                return Err(err(
                    "conflicting standard record declaration",
                    existing.span,
                ));
            }
        } else {
            program.items.push(Item::Struct(definition));
        }
    }
    Ok(())
}
struct Records {
    aliases: BTreeMap<String, String>,
    shadowed: BTreeSet<String>,
}
impl Records {
    fn canonical(&self, name: &str) -> Option<&'static str> {
        let root = name.find("::").map_or(name, |index| &name[..index]);
        if self.shadowed.contains(root) {
            return None;
        }
        if !self.aliases.contains_key(root) {
            return crate::stdlib::record_contract(name).map(|r| r.name);
        }
        let mut name = name.to_owned();
        let mut seen = BTreeSet::new();
        for _ in 0..32 {
            let split = name.find("::");
            let first = split.map_or(name.as_str(), |index| &name[..index]);
            // User types and generic names in the type namespace win over imports,
            // including when they name the root of a qualified path.
            if self.shadowed.contains(first) {
                return None;
            }
            let Some(alias) = self.aliases.get(first) else {
                break;
            };
            if !seen.insert(first.to_owned()) {
                return None;
            }
            let rest = split.map_or("", |index| &name[index..]);
            let mut expanded = String::with_capacity(alias.len() + rest.len());
            expanded.push_str(alias);
            expanded.push_str(rest);
            name = expanded;
        }
        crate::stdlib::record_contract(&name).map(|r| r.name)
    }
    fn ty(&self, t: &mut Type) {
        match t {
            Type::Named(n, args) => {
                if let Some(canonical) = self.canonical(n) {
                    *n = canonical.into();
                }
                for t in args {
                    self.ty(t);
                }
            }
            Type::Slice(t) | Type::Array(t, _) | Type::Nullable(t) => self.ty(t),
            Type::Function(f) => {
                for p in &mut f.params {
                    self.ty(&mut p.ty);
                }
                self.ty(&mut f.return_type);
            }
            _ => {}
        }
    }
    fn generics(&mut self, generics: &mut [GenericParam], added: &mut Vec<String>) {
        for g in generics.iter() {
            if self.shadowed.insert(g.name.clone()) {
                added.push(g.name.clone());
            }
        }
        for g in generics {
            for bound in &mut g.bounds {
                self.ty(bound);
            }
        }
    }
    fn remove_added(&mut self, added: &[String]) {
        for name in added {
            self.shadowed.remove(name);
        }
    }
    fn function(&mut self, f: &mut Function) {
        let mut added = Vec::new();
        self.generics(&mut f.generics, &mut added);
        for p in &mut f.params {
            self.ty(&mut p.ty);
        }
        self.ty(&mut f.return_type);
        self.body(&mut f.body);
        self.remove_added(&added);
    }
    fn body(&self, statements: &mut [Stmt]) {
        for s in statements {
            match &mut s.kind {
                StmtKind::Let { ty, value, .. } => {
                    if let Some(t) = ty {
                        self.ty(t);
                    }
                    self.expr(value);
                }
                StmtKind::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                StmtKind::Expr(e) | StmtKind::Throw(e) => self.expr(e),
                StmtKind::Return(e) => {
                    if let Some(e) = e {
                        self.expr(e);
                    }
                }
                StmtKind::TryCatch {
                    body, catch_body, ..
                } => {
                    self.body(body);
                    self.body(catch_body);
                }
                StmtKind::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    self.expr(condition);
                    self.body(then_body);
                    self.body(else_body);
                }
                StmtKind::While { condition, body } => {
                    self.expr(condition);
                    self.body(body);
                }
                StmtKind::For { iterable, body, .. } => {
                    self.expr(iterable);
                    self.body(body);
                }
                StmtKind::CFor {
                    init,
                    condition,
                    step,
                    body,
                } => {
                    for clause in init.iter_mut().chain(step) {
                        self.body(std::slice::from_mut(clause.as_mut()));
                    }
                    if let Some(e) = condition {
                        self.expr(e);
                    }
                    self.body(body);
                }
                StmtKind::Loop(b)
                | StmtKind::Block(b)
                | StmtKind::Scope(b)
                | StmtKind::Defer(b) => self.body(b),
                StmtKind::Match { value, arms } => {
                    self.expr(value);
                    for arm in arms {
                        self.body(&mut arm.body);
                    }
                }
                StmtKind::Break | StmtKind::Continue => {}
            }
        }
    }
    fn expr(&self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Array(values) | ExprKind::Vec(values) => {
                for e in values {
                    self.expr(e);
                }
            }
            ExprKind::Struct { name, fields } => {
                if let Some(canonical) = self.canonical(&name.join("::")) {
                    *name = canonical.split("::").map(str::to_owned).collect();
                }
                for (_, e) in fields {
                    self.expr(e);
                }
            }
            ExprKind::Unary { expr, .. } | ExprKind::Try(expr) => self.expr(expr),
            ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                self.expr(callee);
                for t in type_args {
                    self.ty(t);
                }
                for arg in args {
                    self.expr(&mut arg.value);
                }
            }
            ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Range { start, end, .. } => {
                for e in start.iter_mut().chain(end) {
                    self.expr(e);
                }
            }
            ExprKind::Cast { expr, ty } => {
                self.expr(expr);
                self.ty(ty);
            }
            ExprKind::Closure {
                params,
                return_type,
                body,
                ..
            } => {
                for p in params {
                    self.ty(&mut p.ty);
                }
                self.ty(return_type);
                self.body(body);
            }
            ExprKind::Spawn(body) => self.body(body),
            _ => {}
        }
    }
}
