//! File-based own-package linking into the existing flat AST/runtime namespace.
//! No source concatenation, global imports, or AST changes are involved.
use crate::ast::*;
use crate::parser;
use crate::sources::{SourceId, SourceMap};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const MAX_MODULES: usize = 256;
const MAX_IMPORT_DEPTH: usize = 32;
type ModuleId = Vec<String>;
type Result<T> = std::result::Result<T, String>;

/// Load own-package modules, resolve lexically scoped aliases, and flatten names.
/// Standard imports are retained with unique internal aliases; their references
/// are rewritten to canonical `std::...` paths before scopes are flattened.
pub fn load(
    source: &str,
    source_name: &str,
    src_root: &Path,
    package_name: &str,
) -> Result<Program> {
    load_project(source, source_name, src_root, package_name).map(|loaded| loaded.program)
}

pub struct LoadedProject {
    pub program: Program,
    pub sources: SourceMap,
}
/// Load a linked program together with every file used for diagnostics.
pub fn load_project(
    source: &str,
    source_name: &str,
    src_root: &Path,
    package_name: &str,
) -> Result<LoadedProject> {
    let roots = BTreeMap::from([(
        package_name.to_owned(),
        crate::project::PackageRoot {
            source_root: src_root.into(),
            entry: PathBuf::from(source_name),
            dependencies: BTreeSet::new(),
        },
    )]);
    load_project_with_packages(source, source_name, package_name, roots)
}

pub fn load_project_with_packages(
    source: &str,
    source_name: &str,
    package_name: &str,
    mut packages: BTreeMap<String, crate::project::PackageRoot>,
) -> Result<LoadedProject> {
    let src_root = &packages
        .get(package_name)
        .ok_or("root package is not registered")?
        .source_root;
    if !identifier(package_name) || package_name == "std" {
        return Err(format!(
            "{source_name}: error: invalid or reserved package name {package_name:?}"
        ));
    }
    let root = src_root.canonicalize().map_err(|e| {
        format!(
            "{source_name}: error: cannot resolve source root {}: {e}",
            src_root.display()
        )
    })?;
    if !root.is_dir() {
        return Err(format!(
            "{source_name}: error: source root is not a directory: {}",
            root.display()
        ));
    }
    let mut sources = SourceMap::default();
    let mut program = parser::parse(source).map_err(|e| e.render(source_name, source))?;
    let source_id = sources.add(source_name.into(), source.into())?;
    crate::sources::assign(&mut program, source_id);
    let root_id = vec![package_name.to_owned()];
    let module = Module::new(
        root_id.clone(),
        source_name.into(),
        source_id,
        &sources,
        program,
    )?;
    for package in packages.values_mut() {
        package.source_root = package
            .source_root
            .canonicalize()
            .map_err(|e| e.to_string())?;
    }
    let mut loader = Loader {
        root,
        package: package_name.into(),
        modules: BTreeMap::from([(root_id.clone(), module)]),
        files: BTreeMap::new(),
        states: BTreeMap::new(),
        stack: vec![],
        std_imports: BTreeMap::new(),
        sources,
        packages,
    };
    // An import of the actual entry file must not silently duplicate root globals.
    if let Ok(file) = Path::new(source_name).canonicalize() {
        if file.starts_with(&loader.root) {
            loader.files.insert(file, root_id.clone());
        }
    }
    loader.visit(&root_id)?;
    loader.finish()
}

fn identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
        && chars.all(|c| c == '_' || c.is_alphanumeric())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclKind {
    Function,
    Struct,
    Enum,
    Interface,
}
#[derive(Clone)]
struct Module {
    id: ModuleId,
    source_name: String,
    source_id: SourceId,
    program: Program,
    symbols: BTreeMap<String, DeclKind>,
    exported: BTreeSet<String>,
    reexports: BTreeMap<String, UseDecl>,
}
impl Module {
    fn new(
        id: ModuleId,
        source_name: String,
        source_id: SourceId,
        sources: &SourceMap,
        program: Program,
    ) -> Result<Self> {
        let mut symbols = BTreeMap::new();
        let mut exported = BTreeSet::new();
        let mut reexports = BTreeMap::new();
        for item in &program.items {
            if let Item::Use(import) = item {
                if import.public {
                    if let Some(alias) = import.alias.as_ref().or_else(|| import.path.last()) {
                        exported.insert(alias.clone());
                        if reexports.insert(alias.clone(), import.clone()).is_some() {
                            return Err(src_error(
                                &source_name,
                                source_id,
                                sources,
                                import.span,
                                "duplicate re-export",
                            ));
                        }
                    }
                }
            }
            if let Some((name, kind, span)) = declaration(item) {
                let public = match item {
                    Item::Function(i) => i.public,
                    Item::Struct(i) => i.public,
                    Item::Enum(i) => i.public,
                    Item::Interface(i) => i.public,
                    _ => false,
                };
                if public {
                    exported.insert(name.to_owned());
                }
                if symbols.insert(name.into(), kind).is_some() {
                    return Err(src_error(
                        &source_name,
                        source_id,
                        sources,
                        span,
                        format!("duplicate declaration '{name}' in module"),
                    ));
                }
            }
        }
        Ok(Self {
            id,
            source_name,
            source_id,
            program,
            symbols,
            exported,
            reexports,
        })
    }
    fn error(&self, sources: &SourceMap, span: Span, message: impl Into<String>) -> String {
        src_error(&self.source_name, self.source_id, sources, span, message)
    }
}
fn src_error(
    source_name: &str,
    source_id: SourceId,
    sources: &SourceMap,
    span: Span,
    message: impl Into<String>,
) -> String {
    let text = sources
        .get(source_id)
        .map(|file| file.text.as_str())
        .unwrap_or("");
    Diagnostic::new(message, span).render(source_name, text)
}
fn declaration(item: &Item) -> Option<(&str, DeclKind, Span)> {
    Some(match item {
        Item::Function(f) => (&f.name, DeclKind::Function, f.span),
        Item::Struct(s) => (&s.name, DeclKind::Struct, s.span),
        Item::Enum(e) => (&e.name, DeclKind::Enum, e.span),
        Item::Interface(i) => (&i.name, DeclKind::Interface, i.span),
        _ => return None,
    })
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Visiting,
    Done,
}
struct Located {
    id: ModuleId,
    file: Option<PathBuf>,
    suffix: Vec<String>,
}
struct Loader {
    root: PathBuf,
    package: String,
    modules: BTreeMap<ModuleId, Module>,
    files: BTreeMap<PathBuf, ModuleId>,
    states: BTreeMap<ModuleId, State>,
    stack: Vec<ModuleId>,
    std_imports: BTreeMap<Vec<String>, UseDecl>,
    sources: SourceMap,
    packages: BTreeMap<String, crate::project::PackageRoot>,
}
impl Loader {
    fn flat(&self, id: &[String], name: &str) -> String {
        if id.len() == 1 && id[0] == self.package {
            name.into()
        } else {
            // '$' is not a source identifier character; length-prefix every
            // segment so root names and different module paths cannot collide.
            let mut flat = String::from("$yuz$");
            for segment in id.iter().map(String::as_str).chain(std::iter::once(name)) {
                flat.push_str(&format!("{}:{segment}", segment.len()));
            }
            flat
        }
    }
    fn label(&self, id: &[String]) -> String {
        id.join("::")
    }
    fn locate(&self, path: &[String], caller: &Module, span: Span) -> Result<Located> {
        let Some(package_name) = path.first() else {
            return Err(caller.error(&self.sources, span, "empty package path"));
        };
        let Some(package) = self.packages.get(package_name) else {
            return Err(caller.error(
                &self.sources,
                span,
                format!("undeclared package `{package_name}`"),
            ));
        };
        let owner = &caller.id[0];
        if package_name != owner && !self.packages[owner].dependencies.contains(package_name) {
            return Err(caller.error(
                &self.sources,
                span,
                format!("package `{owner}` does not depend on `{package_name}`"),
            ));
        }
        let root_id = vec![package_name.clone()];
        let parts = &path[1..];
        if parts.is_empty() {
            return Ok(Located {
                id: root_id.clone(),
                file: Some(package.entry.clone()),
                suffix: vec![],
            });
        }
        if parts.iter().any(|p| !identifier(p)) {
            return Err(caller.error(
                &self.sources,
                span,
                "invalid module path component; paths cannot escape the source root",
            ));
        }
        // Prefer the longest existing file/directory module prefix, not the first.
        for length in (1..=parts.len()).rev() {
            let mut base = package.source_root.clone();
            for part in &parts[..length] {
                base.push(part);
            }
            // append, rather than replace an extension that a path may contain
            let leaf = base.with_extension("yuz");
            let index = base.join("index.yuz");
            let leaf_exists = leaf.is_file();
            let index_exists = index.is_file();
            if leaf_exists && index_exists {
                return Err(caller.error(
                    &self.sources,
                    span,
                    format!(
                        "ambiguous module '{}': both {} and {} exist",
                        parts[..length].join("::"),
                        leaf.display(),
                        index.display()
                    ),
                ));
            }
            if leaf_exists || index_exists {
                let file = if leaf_exists { leaf } else { index };
                let file = file.canonicalize().map_err(|e| {
                    caller.error(
                        &self.sources,
                        span,
                        format!("cannot resolve module {}: {e}", file.display()),
                    )
                })?;
                if !file.starts_with(&package.source_root) {
                    return Err(caller.error(
                        &self.sources,
                        span,
                        format!("module path escapes source root: {}", file.display()),
                    ));
                }
                return Ok(Located {
                    id: std::iter::once(package_name.clone())
                        .chain(parts[..length].iter().cloned())
                        .collect(),
                    file: Some(file),
                    suffix: parts[length..].to_vec(),
                });
            }
        }
        // Root declarations retain their names, including explicit app::main.
        if self.modules.get(&root_id).is_some_and(|m| {
            m.symbols.contains_key(&parts[0]) || m.reexports.contains_key(&parts[0])
        }) || package.entry.is_file()
        {
            return Ok(Located {
                id: root_id,
                file: Some(package.entry.clone()),
                suffix: parts.to_vec(),
            });
        }
        Err(caller.error(
            &self.sources,
            span,
            format!(
                "module or declaration not found: {}; searched {} for .yuz/index.yuz modules",
                path.join("::"),
                package.source_root.display()
            ),
        ))
    }
    fn dependency(
        &mut self,
        path: &[String],
        caller: &Module,
        span: Span,
        explicit: bool,
    ) -> Result<()> {
        let located = self.locate(path, caller, span)?;
        if explicit && located.id == caller.id {
            return Ok(());
        }
        if self.states.get(&located.id) == Some(&State::Visiting) {
            self.resolve(path, caller, span, true)?;
            return Ok(());
        }
        if !self.modules.contains_key(&located.id) {
            if self.modules.len() >= MAX_MODULES {
                return Err(caller.error(&self.sources, span, "module count limit exceeded"));
            }
            let Some(file) = located.file else {
                return Err(caller.error(&self.sources, span, "root module was not registered"));
            };
            if let Some(other) = self.files.get(&file) {
                return Err(caller.error(
                    &self.sources,
                    span,
                    format!(
                        "duplicate module file {} is already loaded as {}; cannot also load as {}",
                        file.display(),
                        self.label(other),
                        self.label(&located.id)
                    ),
                ));
            }
            let source_name = file.display().to_string();
            let source = std::fs::read_to_string(&file).map_err(|e| {
                caller.error(
                    &self.sources,
                    span,
                    format!("cannot read UTF-8 module {source_name}: {e}"),
                )
            })?;
            let mut program =
                parser::parse(&source).map_err(|e| e.render(&source_name, &source))?;
            let source_id = self.sources.add(source_name.clone(), source)?;
            crate::sources::assign(&mut program, source_id);
            let module = Module::new(
                located.id.clone(),
                source_name,
                source_id,
                &self.sources,
                program,
            )?;
            self.files.insert(file, located.id.clone());
            self.modules.insert(located.id.clone(), module);
        }
        self.visit(&located.id)?;
        // Imports of named declarations must resolve, not become wildcard aliases.
        self.resolve(path, caller, span, true)?;
        Ok(())
    }
    fn visit(&mut self, id: &ModuleId) -> Result<()> {
        if self.states.get(id) == Some(&State::Done) {
            return Ok(());
        }
        if self.stack.len() >= MAX_IMPORT_DEPTH {
            let Some(module) = self.modules.get(id) else {
                return Err("internal module lookup failed".to_string());
            };
            return Err(module.error(
                &self.sources,
                Span::default(),
                "module import nesting limit exceeded",
            ));
        }
        // Move the body out instead of cloning it through diagnostics/rewrites.
        let original = {
            let Some(stored) = self.modules.get_mut(id) else {
                return Err("internal module lookup failed".to_string());
            };
            std::mem::take(&mut stored.program)
        };
        let module = self
            .modules
            .get(id)
            .cloned()
            .ok_or_else(|| "internal module lookup failed".to_string())?;
        self.states.insert(id.clone(), State::Visiting);
        self.stack.push(id.clone());
        let mut aliases = BTreeMap::new();
        for item in &original.items {
            let Item::Use(u) = item else {
                continue;
            };
            let Some(first) = u.path.first() else {
                return Err(module.error(&self.sources, u.span, "empty use path"));
            };
            let alias = u
                .alias
                .as_ref()
                .or_else(|| u.path.last())
                .cloned()
                .ok_or_else(|| module.error(&self.sources, u.span, "empty import alias"))?;
            if aliases.contains_key(&alias) || module.symbols.contains_key(&alias) {
                return Err(module.error(
                    &self.sources,
                    u.span,
                    format!("duplicate import alias or declaration '{alias}'"),
                ));
            }
            if first == "std" {
                crate::stdlib::validate_import(&u.path, u.span)
                    .map_err(|e| module.error(&self.sources, e.span, e.message))?;
                self.std_imports
                    .entry(u.path.clone())
                    .and_modify(|old| old.public |= u.public)
                    .or_insert_with(|| u.clone());
            } else if self.packages.contains_key(first) {
                self.dependency(&u.path, &module, u.span, false)?;
            } else {
                return Err(module.error(
                    &self.sources,
                    u.span,
                    format!(
                        "foreign package imports are not supported: {}",
                        u.path.join("::")
                    ),
                ));
            }
            aliases.insert(alias, u.path.clone());
        }
        // Discovery finishes its AST traversal before following dependencies.
        // Thus module recursion cannot accumulate nested expression visitor frames.
        let requests = {
            let mut discover = Rewriter::new(self, &module, &aliases, true);
            discover.program(original.clone())?;
            discover.requests
        };
        for (path, span) in requests {
            self.dependency(&path, &module, span, true)?;
        }
        let linked = Rewriter::new(self, &module, &aliases, false).program(original)?;
        if let Some(stored) = self.modules.get_mut(id) {
            stored.program = linked;
        }
        self.stack.pop();
        self.states.insert(id.clone(), State::Done);
        Ok(())
    }
    fn resolve(
        &self,
        path: &[String],
        caller: &Module,
        span: Span,
        allow_namespace: bool,
    ) -> Result<Resolved> {
        self.resolve_inner(path, caller, span, allow_namespace, &mut BTreeSet::new())
    }
    fn resolve_inner(
        &self,
        path: &[String],
        caller: &Module,
        span: Span,
        allow_namespace: bool,
        visited: &mut BTreeSet<Vec<String>>,
    ) -> Result<Resolved> {
        if visited.len() >= MAX_IMPORT_DEPTH || !visited.insert(path.to_vec()) {
            return Err(caller.error(
                &self.sources,
                span,
                "re-export cycle or depth limit exceeded",
            ));
        }
        if path.first().map(String::as_str) == Some("std") {
            crate::stdlib::validate_import(path, span)
                .map_err(|e| caller.error(&self.sources, e.span, e.message))?;
            return Ok(Resolved {
                path: path.to_vec(),
                kind: None,
                suffix: 0,
            });
        }
        let located = self.locate(path, caller, span)?;
        if located.suffix.is_empty() {
            if allow_namespace {
                return Ok(Resolved {
                    path: path.to_vec(),
                    kind: None,
                    suffix: 0,
                });
            }
            return Err(caller.error(
                &self.sources,
                span,
                format!(
                    "module namespaces are not first-class values or types: {}",
                    path.join("::")
                ),
            ));
        }
        let target = self.modules.get(&located.id).ok_or_else(|| {
            caller.error(
                &self.sources,
                span,
                format!("module was not loaded: {}", self.label(&located.id)),
            )
        })?;
        let name = &located.suffix[0];
        if target.id[0] != caller.id[0] && !target.exported.contains(name) {
            return Err(caller.error(
                &self.sources,
                span,
                format!(
                    "declaration `{name}` is not exported by package `{}`",
                    target.id[0]
                ),
            ));
        }
        if let Some(reexport) = target.reexports.get(name) {
            let mut expanded = reexport.path.clone();
            expanded.extend_from_slice(&located.suffix[1..]);
            return self.resolve_inner(&expanded, target, reexport.span, allow_namespace, visited);
        }
        let kind = target.symbols.get(name).copied().ok_or_else(|| {
            caller.error(
                &self.sources,
                span,
                format!(
                    "unknown declaration '{name}' in module {} ({})",
                    self.label(&located.id),
                    target.source_name
                ),
            )
        })?;
        if located.suffix.len() > 1 && matches!(kind, DeclKind::Function | DeclKind::Interface) {
            return Err(caller.error(
                &self.sources,
                span,
                format!("declaration '{name}' is not a nested namespace"),
            ));
        }
        if located.suffix.len() > 2 {
            return Err(caller.error(
                &self.sources,
                span,
                "nested associated namespace paths are not supported",
            ));
        }
        let mut flat = vec![self.flat(&located.id, name)];
        flat.extend_from_slice(&located.suffix[1..]);
        Ok(Resolved {
            path: flat,
            kind: Some(kind),
            suffix: located.suffix.len() - 1,
        })
    }
    fn finish(self) -> Result<LoadedProject> {
        let Loader {
            modules,
            std_imports,
            sources,
            ..
        } = self;
        let mut names = BTreeSet::new();
        let mut items = Vec::new();
        for module in modules.into_values() {
            let Module {
                source_name,
                source_id,
                program,
                ..
            } = module;
            for item in program.items {
                if let Some((name, _, span)) = declaration(&item)
                    && !names.insert(name.to_string())
                {
                    return Err(src_error(
                        &source_name,
                        source_id,
                        &sources,
                        span,
                        format!(
                            "flat namespace collision for '{name}'; module/declaration names containing '__' may collide"
                        ),
                    ));
                }
                items.push(item);
            }
        }
        let mut imports = Vec::new();
        let mut next = 0usize;
        for mut u in std_imports.into_values() {
            loop {
                let alias = format!("__yuz_std_{next}");
                next += 1;
                if names.insert(alias.clone()) {
                    u.alias = Some(alias);
                    break;
                }
            }
            imports.push(Item::Use(u));
        }
        imports.extend(items);
        Ok(LoadedProject {
            program: Program { items: imports },
            sources,
        })
    }
}
struct Resolved {
    path: Vec<String>,
    kind: Option<DeclKind>,
    suffix: usize,
}
struct Rewriter<'a> {
    loader: &'a Loader,
    module: &'a Module,
    aliases: &'a BTreeMap<String, Vec<String>>,
    locals: Vec<BTreeSet<String>>,
    generics: BTreeSet<String>,
    self_type: Option<Type>,
    discover: bool,
    requests: Vec<(Vec<String>, Span)>,
}
impl<'a> Rewriter<'a> {
    fn new(
        loader: &'a Loader,
        module: &'a Module,
        aliases: &'a BTreeMap<String, Vec<String>>,
        discover: bool,
    ) -> Self {
        Self {
            loader,
            module,
            aliases,
            locals: vec![],
            generics: BTreeSet::new(),
            self_type: None,
            discover,
            requests: vec![],
        }
    }
    fn local(&self, name: &str) -> bool {
        self.locals.iter().rev().any(|scope| scope.contains(name))
    }
    fn bind(&mut self, name: &str) {
        if let Some(scope) = self.locals.last_mut() {
            scope.insert(name.into());
        }
    }
    fn namespace_root(&self, name: &str) -> bool {
        !self.local(name)
            && (self.loader.packages.contains_key(name)
                || name == "std"
                || self.aliases.contains_key(name))
    }
    fn path(&mut self, original: &[String], span: Span, values: bool) -> Result<Resolved> {
        let Some(first) = original.first() else {
            return Err(self
                .module
                .error(&self.loader.sources, span, "empty symbol path"));
        };
        if (values && self.local(first)) || (!values && self.generics.contains(first)) {
            return Ok(Resolved {
                path: original.to_vec(),
                kind: None,
                suffix: original.len() - 1,
            });
        }
        let expanded = if let Some(alias) = self.aliases.get(first) {
            let mut path = alias.clone();
            path.extend_from_slice(&original[1..]);
            path
        } else if self.module.symbols.contains_key(first) {
            let mut path = self.module.id.clone();
            path.extend_from_slice(original);
            path
        } else {
            original.to_vec()
        };
        if expanded
            .first()
            .is_some_and(|name| self.loader.packages.contains_key(name))
        {
            if self.discover {
                self.requests.push((expanded.clone(), span));
                Ok(Resolved {
                    path: original.to_vec(),
                    kind: None,
                    suffix: 0,
                })
            } else {
                self.loader.resolve(&expanded, self.module, span, false)
            }
        } else if expanded[0] == "std" {
            Ok(Resolved {
                path: expanded,
                kind: None,
                suffix: 0,
            })
        } else if original.len() > 1 && !matches!(first.as_str(), "Option" | "Result") {
            Err(self.module.error(&self.loader.sources, span, format!("unresolved namespace or foreign package '{}'; add an own-package use declaration", first)))
        } else {
            Ok(Resolved {
                path: expanded,
                kind: None,
                suffix: 0,
            })
        }
    }
    fn ty(&mut self, ty: &mut Type, span: Span) -> Result<()> {
        match ty {
            Type::Named(name, args) => {
                for arg in args.iter_mut() {
                    self.ty(arg, span)?;
                }
                if name == "Self" {
                    if let Some(target) = &self.self_type {
                        if !args.is_empty() {
                            return Err(self.module.error(
                                &self.loader.sources,
                                span,
                                "Self cannot have explicit generic arguments",
                            ));
                        }
                        *ty = target.clone();
                    }
                    return Ok(());
                }
                let original: Vec<_> = name.split("::").map(str::to_owned).collect();
                let resolved = self.path(&original, span, false)?;
                if !self.discover
                    && (resolved.suffix > 0 || resolved.kind == Some(DeclKind::Function))
                {
                    return Err(self.module.error(
                        &self.loader.sources,
                        span,
                        format!("expected a type, found {}", original.join("::")),
                    ));
                }
                *name = standard_type(&resolved.path).unwrap_or_else(|| resolved.path.join("::"));
            }
            Type::Dyn(name) => {
                let original = name.split("::").map(str::to_owned).collect::<Vec<_>>();
                let resolved = self.path(&original, span, false)?;
                if !self.discover
                    && resolved
                        .kind
                        .is_some_and(|kind| kind != DeclKind::Interface)
                {
                    return Err(self.module.error(
                        &self.loader.sources,
                        span,
                        "dyn target must be an interface",
                    ));
                }
                *name = resolved.path.join("::");
            }
            Type::Array(element, _) | Type::Slice(element) | Type::Nullable(element) => {
                self.ty(element, span)?
            }
            Type::Function(signature) => {
                for param in &mut signature.params {
                    self.ty(&mut param.ty, span)?;
                }
                self.ty(&mut signature.return_type, span)?;
            }
            Type::Unit | Type::Infer => {}
        }
        Ok(())
    }
    fn generic_params(&mut self, params: &mut [GenericParam], span: Span) -> Result<()> {
        self.generics.extend(params.iter().map(|g| g.name.clone()));
        for param in params {
            for bound in &mut param.bounds {
                self.ty(bound, span)?;
            }
        }
        Ok(())
    }
    fn function(&mut self, f: &mut Function, rename: bool) -> Result<()> {
        let saved_generics = self.generics.clone();
        self.generic_params(&mut f.generics, f.span)?;
        if rename {
            f.name = self.loader.flat(&self.module.id, &f.name);
        }
        self.locals.push(BTreeSet::new());
        for param in &mut f.params {
            self.ty(&mut param.ty, param.span)?;
            self.bind(&param.name);
        }
        self.ty(&mut f.return_type, f.span)?;
        self.body(&mut f.body)?;
        self.locals.pop();
        self.generics = saved_generics;
        Ok(())
    }
    fn program(&mut self, mut p: Program) -> Result<Program> {
        p.items.retain(|item| !matches!(item, Item::Use(_)));
        for item in &mut p.items {
            self.generics.clear();
            self.locals.clear();
            self.self_type = None;
            match item {
                Item::Function(f) => self.function(f, true)?,
                Item::Struct(s) => {
                    self.generic_params(&mut s.generics, s.span)?;
                    s.name = self.loader.flat(&self.module.id, &s.name);
                    for field in &mut s.fields {
                        self.ty(&mut field.ty, field.span)?;
                    }
                }
                Item::Enum(e) => {
                    self.generic_params(&mut e.generics, e.span)?;
                    e.name = self.loader.flat(&self.module.id, &e.name);
                    for variant in &mut e.variants {
                        for ty in &mut variant.payload {
                            self.ty(ty, variant.span)?;
                        }
                    }
                }
                Item::Interface(i) => {
                    self.generic_params(&mut i.generics, i.span)?;
                    i.name = self.loader.flat(&self.module.id, &i.name);
                    for method in &mut i.methods {
                        self.function(method, false)?;
                    }
                }
                Item::Impl(i) => {
                    self.generic_params(&mut i.generics, i.span)?;
                    self.ty(&mut i.target, i.span)?;
                    if let Some(interface) = &mut i.interface {
                        self.ty(interface, i.span)?;
                    }
                    self.self_type = Some(i.target.clone());
                    for method in &mut i.methods {
                        self.function(method, false)?;
                    }
                }
                Item::Use(_) => {}
            }
        }
        Ok(p)
    }
    fn body(&mut self, body: &mut [Stmt]) -> Result<()> {
        self.locals.push(BTreeSet::new());
        for stmt in body {
            self.stmt(stmt)?;
        }
        self.locals.pop();
        Ok(())
    }
    fn stmt(&mut self, stmt: &mut Stmt) -> Result<()> {
        match &mut stmt.kind {
            StmtKind::Let {
                name, ty, value, ..
            } => {
                if let Some(ty) = ty {
                    self.ty(ty, stmt.span)?;
                }
                self.expr(value)?;
                self.bind(name);
            }
            StmtKind::Assign { target, value, .. } => {
                self.expr(target)?;
                self.expr(value)?;
            }
            StmtKind::Throw(expr) | StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => {
                self.expr(expr)?
            }
            StmtKind::TryCatch {
                body,
                error,
                catch_body,
            } => {
                self.body(body)?;
                self.locals.push(BTreeSet::from([error.clone()]));
                self.body(catch_body)?;
                self.locals.pop();
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.expr(condition)?;
                self.body(then_body)?;
                self.body(else_body)?;
            }
            StmtKind::While { condition, body } => {
                self.expr(condition)?;
                self.body(body)?;
            }
            StmtKind::For {
                name,
                iterable,
                body,
            } => {
                self.expr(iterable)?;
                self.locals.push(BTreeSet::from([name.clone()]));
                self.body(body)?;
                self.locals.pop();
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                self.locals.push(BTreeSet::new());
                if let Some(init) = init {
                    self.stmt(init)?;
                }
                if let Some(condition) = condition {
                    self.expr(condition)?;
                }
                self.body(body)?;
                if let Some(step) = step {
                    self.stmt(step)?;
                }
                self.locals.pop();
            }
            StmtKind::Loop(body)
            | StmtKind::Block(body)
            | StmtKind::Scope(body)
            | StmtKind::Defer(body) => self.body(body)?,
            StmtKind::Match { value, arms } => {
                self.expr(value)?;
                for arm in arms {
                    self.locals.push(BTreeSet::new());
                    self.pattern(&mut arm.pattern, arm.span)?;
                    self.body(&mut arm.body)?;
                    self.locals.pop();
                }
            }
            StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
        }
        Ok(())
    }
    fn pattern(&mut self, pattern: &mut Pattern, span: Span) -> Result<()> {
        match pattern {
            Pattern::Binding(name) => {
                if let Some(alias) = self.aliases.get(name).cloned() {
                    // The parser cannot know that an imported unit variant alias
                    // is a constructor rather than a new binding.
                    if alias.first() == Some(&self.loader.package) {
                        if self.discover {
                            self.requests.push((alias, span));
                        } else {
                            let resolved = self.loader.resolve(&alias, self.module, span, false)?;
                            if resolved.kind == Some(DeclKind::Enum) && resolved.suffix == 1 {
                                *pattern = Pattern::Variant(resolved.path, vec![]);
                                return Ok(());
                            }
                        }
                    }
                }
                self.bind(name);
            }
            Pattern::Variant(path, payload) => {
                *path = self.path(path, span, false)?.path;
                for pattern in payload {
                    self.pattern(pattern, span)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn expr(&mut self, expr: &mut Expr) -> Result<()> {
        // Collapse syntactic namespace dot chains before visiting their base.
        // A local of the same name always wins, so cfg.field remains a field.
        if matches!(expr.kind, ExprKind::Field { .. }) {
            if let Some(chain) = field_path(expr) {
                if chain.first().is_some_and(|name| self.namespace_root(name)) {
                    expr.kind = ExprKind::Path(self.path(&chain, expr.span, true)?.path);
                    return Ok(());
                }
            }
        }
        match &mut expr.kind {
            ExprKind::Path(path) => *path = self.path(path, expr.span, true)?.path,
            ExprKind::Array(values) | ExprKind::Vec(values) => {
                for value in values {
                    self.expr(value)?;
                }
            }
            ExprKind::Struct { name, fields } => {
                let resolved = self.path(name, expr.span, false)?;
                if !self.discover && resolved.kind.is_some_and(|kind| kind != DeclKind::Struct) {
                    return Err(self.module.error(
                        &self.loader.sources,
                        expr.span,
                        "constructor target must be a struct",
                    ));
                }
                *name = resolved.path;
                for (_, value) in fields {
                    self.expr(value)?;
                }
            }
            ExprKind::Unary { expr, .. } | ExprKind::Try(expr) => self.expr(expr)?,
            ExprKind::Coalesce { left, right } | ExprKind::Binary { left, right, .. } => {
                self.expr(left)?;
                self.expr(right)?;
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                self.expr(callee)?;
                for ty in type_args {
                    self.ty(ty, expr.span)?;
                }
                for arg in args {
                    self.expr(&mut arg.value)?;
                }
            }
            ExprKind::SafeField { base, .. } | ExprKind::Field { base, .. } => self.expr(base)?,
            ExprKind::Index { base, index } => {
                self.expr(base)?;
                self.expr(index)?;
            }
            ExprKind::Range { start, end, .. } => {
                if let Some(start) = start {
                    self.expr(start)?;
                }
                if let Some(end) = end {
                    self.expr(end)?;
                }
            }
            ExprKind::Cast { expr: value, ty } => {
                self.expr(value)?;
                self.ty(ty, expr.span)?;
            }
            ExprKind::Closure {
                params,
                return_type,
                body,
                ..
            } => {
                self.locals.push(BTreeSet::new());
                for param in params {
                    self.ty(&mut param.ty, param.span)?;
                    self.bind(&param.name);
                }
                self.ty(return_type, expr.span)?;
                self.body(body)?;
                self.locals.pop();
            }
            ExprKind::Spawn(body) => self.body(body)?,
            _ => {}
        }
        Ok(())
    }
}
fn field_path(expr: &Expr) -> Option<Vec<String>> {
    let mut current = expr;
    let mut fields = Vec::new();
    while let ExprKind::Field { base, name } = &current.kind {
        fields.push(name.clone());
        current = base;
    }
    let ExprKind::Path(path) = &current.kind else {
        return None;
    };
    let mut chain = path.clone();
    chain.extend(fields.into_iter().rev());
    Some(chain)
}
fn standard_type(path: &[String]) -> Option<String> {
    let name = path.join("::");
    match name.as_str() {
        "std::option::Option" => Some("Option".into()),
        "std::result::Result" => Some("Result".into()),
        "std::io::IoError" | "std::fs::IoError" => Some("IoError".into()),
        "std::resource::ResourceError" => Some("ResourceError".into()),
        "std::task::TaskError" => Some("TaskError".into()),
        _ => None,
    }
}
