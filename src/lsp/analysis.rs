//! Semantic model and compiler-backed diagnostics for the Yuz language server.
use super::text::*;
use crate::ast::*;
use crate::parser;
use crate::project;
use crate::stdlib;
use serde::Deserialize;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymKind {
    Namespace,
    Function,
    Method,
    Struct,
    Enum,
    Interface,
    Field,
    Variant,
    Local,
    Param,
    TypeParam,
    Import,
    Builtin,
}

impl SymKind {
    pub fn semantic_token(self) -> &'static str {
        match self {
            SymKind::Namespace => "namespace",
            SymKind::Function => "function",
            SymKind::Method => "method",
            SymKind::Struct => "class",
            SymKind::Enum => "enum",
            SymKind::Interface => "interface",
            SymKind::Field => "property",
            SymKind::Variant => "enumMember",
            SymKind::Local => "variable",
            SymKind::Param => "parameter",
            SymKind::TypeParam => "typeParameter",
            SymKind::Import => "namespace",
            SymKind::Builtin => "function",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum TypeInfo {
    Named(String, Vec<TypeInfo>),
    Nullable(Box<TypeInfo>),
    Function(Vec<TypeInfo>, Box<TypeInfo>, bool),
    Unknown,
}

impl TypeInfo {
    pub fn named(name: &str) -> Self {
        TypeInfo::Named(name.into(), vec![])
    }

    pub fn display(&self) -> String {
        match self {
            TypeInfo::Named(name, args) => {
                if args.is_empty() {
                    name.clone()
                } else {
                    format!(
                        "{}[{}]",
                        name,
                        args.iter()
                            .map(TypeInfo::display)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
            }
            TypeInfo::Nullable(inner) => format!("{}?", inner.display()),
            TypeInfo::Function(params, ret, throws) => {
                let mut out = format!(
                    "func({})",
                    params
                        .iter()
                        .map(TypeInfo::display)
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                if !matches!(**ret, TypeInfo::Named(ref n, ref a) if n == "unit" && a.is_empty()) {
                    out.push(' ');
                    out.push_str(&ret.display());
                }
                if *throws {
                    out.push_str(" throws");
                }
                out
            }
            TypeInfo::Unknown => "?".into(),
        }
    }

    pub fn element(&self) -> Option<TypeInfo> {
        match self {
            TypeInfo::Named(name, args)
                if matches!(name.as_str(), "List" | "Array" | "View" | "Weak" | "Task") =>
            {
                args.first().cloned()
            }
            TypeInfo::Nullable(inner) => inner.element(),
            _ => None,
        }
    }

    pub fn non_nullable(&self) -> TypeInfo {
        match self {
            TypeInfo::Nullable(inner) => (**inner).clone(),
            other => other.clone(),
        }
    }
}

pub fn type_from_ast(ty: &Type) -> TypeInfo {
    match ty {
        Type::Named(name, args) => {
            let short = name
                .rsplit("::")
                .next()
                .unwrap_or(name)
                .rsplit('.')
                .next()
                .unwrap_or(name);
            TypeInfo::Named(short.into(), args.iter().map(type_from_ast).collect())
        }
        Type::Slice(element) => TypeInfo::Named("View".into(), vec![type_from_ast(element)]),
        Type::Array(element, _) => TypeInfo::Named("Array".into(), vec![type_from_ast(element)]),
        Type::Unit => TypeInfo::Named("unit".into(), vec![]),
        Type::Infer => TypeInfo::Unknown,
        Type::Dyn(name) => TypeInfo::named(name.rsplit("::").next().unwrap_or(name)),
        Type::Nullable(inner) => TypeInfo::Nullable(Box::new(type_from_ast(inner))),
        Type::Function(sig) => TypeInfo::Function(
            sig.params.iter().map(|p| type_from_ast(&p.ty)).collect(),
            Box::new(type_from_ast(&sig.return_type)),
            sig.throws,
        ),
    }
}

pub fn format_type(ty: &Type) -> String {
    match ty {
        Type::Named(name, args) => {
            if args.is_empty() {
                name.clone()
            } else {
                format!(
                    "{}[{}]",
                    name,
                    args.iter().map(format_type).collect::<Vec<_>>().join(", ")
                )
            }
        }
        Type::Slice(element) => format!("View[{}]", format_type(element)),
        Type::Array(element, size) => format!("Array[{}, {size}]", format_type(element)),
        Type::Unit => String::new(),
        Type::Infer => "_".into(),
        Type::Dyn(name) => format!("dyn {name}"),
        Type::Nullable(inner) => format!("{}?", format_type(inner)),
        Type::Function(sig) => {
            let params = sig
                .params
                .iter()
                .map(|p| {
                    format!(
                        "{}{}",
                        if p.mutable { "ref " } else { "" },
                        format_type(&p.ty)
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let ret = format_type(&sig.return_type);
            let mut out = format!("func({params})");
            if !ret.is_empty() {
                out.push(' ');
                out.push_str(&ret);
            }
            if sig.throws {
                out.push_str(" throws");
            }
            out
        }
    }
}

#[derive(Debug, Clone)]
pub enum External {
    StdModule(String),
    StdFunction,
    ModuleFile(PathBuf),
    ModuleSymbol {
        file: PathBuf,
        name: String,
        sub: Option<String>,
    },
}

#[derive(Debug, Clone)]
pub struct SymbolInfo {
    pub id: usize,
    pub name: String,
    pub kind: SymKind,
    pub semantic: &'static str,
    pub detail: String,
    pub ty: Option<TypeInfo>,
    pub external: Option<External>,
    pub owner: Option<String>,
    pub decl_start: usize,
    pub decl_end: usize,
    pub name_start: usize,
    pub name_end: usize,
    pub renameable: bool,
    pub readonly: bool,
    pub default_library: bool,
    pub std_export: Option<&'static StdExport>,
}

#[derive(Debug, Clone)]
pub struct Occurrence {
    pub start: usize,
    pub end: usize,
    pub symbol: usize,
    pub declaration: bool,
}

#[derive(Debug, Clone)]
pub struct Binding {
    pub name: String,
    pub symbol: usize,
    pub declared_at: usize,
}

#[derive(Debug, Clone)]
pub struct ScopeInfo {
    pub start: usize,
    pub end: usize,
    pub bindings: Vec<Binding>,
}

#[derive(Debug, Clone)]
pub struct GenericScope {
    pub start: usize,
    pub end: usize,
    pub names: HashMap<String, usize>,
}

#[derive(Debug, Clone)]
pub struct OutlineNode {
    pub name: String,
    pub detail: String,
    pub kind: SymKind,
    pub start: usize,
    pub end: usize,
    pub name_start: usize,
    pub name_end: usize,
    pub children: Vec<OutlineNode>,
}

#[derive(Debug, Clone)]
pub enum ImportTarget {
    StdModule(String),
    StdFunction(&'static StdExport),
    ModuleFile(PathBuf),
    Declaration {
        file: PathBuf,
        name: String,
        sub: Option<String>,
    },
    Unknown,
}

#[derive(Clone)]
pub struct DocumentModel {
    pub ast: Option<Program>,
    pub symbols: Vec<SymbolInfo>,
    pub occurrences: Vec<Occurrence>,
    pub scopes: Vec<ScopeInfo>,
    pub top: HashMap<String, usize>,
    pub struct_members: HashMap<String, Vec<usize>>,
    pub interface_members: HashMap<String, Vec<usize>>,
    pub enum_variants: HashMap<String, Vec<usize>>,
    pub imports: HashMap<String, usize>,
    pub import_targets: HashMap<String, ImportTarget>,
    pub outline: Vec<OutlineNode>,
    pub project: ProjectContext,
    pub text: String,
    pub path: PathBuf,
    pub uri: String,
}

pub(crate) fn is_source_range(text: &str, start: usize, end: usize) -> bool {
    start < end && end <= text.len() && text.is_char_boundary(start) && text.is_char_boundary(end)
}

impl DocumentModel {
    pub fn occurrence_at(&self, offset: usize) -> Option<&Occurrence> {
        let mut best: Option<&Occurrence> = None;
        for occurrence in &self.occurrences {
            if !is_source_range(&self.text, occurrence.start, occurrence.end) {
                continue;
            }
            if occurrence.start <= offset && offset <= occurrence.end {
                let better = match best {
                    None => true,
                    Some(prev) => (occurrence.end - occurrence.start) < (prev.end - prev.start),
                };
                if better {
                    best = Some(occurrence);
                }
            }
        }
        best
    }

    pub fn occurrences_of(&self, symbol: usize) -> Vec<&Occurrence> {
        let mut out: Vec<&Occurrence> = self
            .occurrences
            .iter()
            .filter(|o| o.symbol == symbol && is_source_range(&self.text, o.start, o.end))
            .collect();
        out.sort_by_key(|o| (o.start, o.end));
        out.dedup_by_key(|o| (o.start, o.end));
        out
    }

    pub fn local_at(&self, name: &str, offset: usize) -> Option<usize> {
        for scope in self.scopes.iter().rev() {
            if scope.start <= offset && offset <= scope.end {
                for binding in scope.bindings.iter().rev() {
                    if binding.name == name && binding.declared_at <= offset {
                        return Some(binding.symbol);
                    }
                }
            }
        }
        None
    }

    pub fn visible_locals(&self, offset: usize) -> Vec<usize> {
        let mut ids = Vec::new();
        for scope in &self.scopes {
            if scope.start <= offset && offset <= scope.end {
                for binding in &scope.bindings {
                    if binding.declared_at <= offset && !ids.contains(&binding.symbol) {
                        ids.push(binding.symbol);
                    }
                }
            }
        }
        ids
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestInfo {
    pub root: PathBuf,
    pub source_root: PathBuf,
    pub package_name: String,
    pub entry: PathBuf,
    pub deps: BTreeMap<String, PathBuf>,
}

#[derive(Clone, Debug)]
pub struct ProjectContext {
    pub info: ManifestInfo,
    pub dependency_decls: BTreeMap<String, crate::project::Dependency>,
    pub has_manifest: bool,
}

#[derive(Default, Deserialize)]
struct ManifestText {
    #[serde(default)]
    package: PackageText,
    #[serde(default)]
    dependencies: BTreeMap<String, crate::project::Dependency>,
}
#[derive(Default, Deserialize)]
struct PackageText {
    name: Option<String>,
}

fn absolute_path(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    }
}

impl ProjectContext {
    pub fn discover(path: &Path) -> Self {
        let path = absolute_path(path);
        let mut dir = path.parent().map(Path::to_path_buf);
        let mut found = None;
        while let Some(current) = dir {
            let manifest = current.join("yuz.toml");
            if manifest.is_file() {
                found = Some((current, manifest));
                break;
            }
            dir = current.parent().map(Path::to_path_buf);
        }
        if let Some((root, manifest_path)) = found {
            let manifest = std::fs::read_to_string(&manifest_path)
                .ok()
                .and_then(|text| toml::from_str::<ManifestText>(&text).ok())
                .unwrap_or_default();
            let package_name = manifest.package.name.unwrap_or_else(|| "app".into());
            let source_root = root.join("src");
            let mut deps = BTreeMap::new();
            for (key, dep) in &manifest.dependencies {
                let dep_path = match dep {
                    project::Dependency::Path(p) => p.clone(),
                    project::Dependency::Detailed(d) => d.path.clone(),
                };
                let dep_root = root.join(dep_path);
                let dep_src = dep_root.join("src");
                deps.insert(
                    key.clone(),
                    if dep_src.is_dir() { dep_src } else { dep_root },
                );
            }
            Self {
                info: ManifestInfo {
                    root,
                    source_root: if source_root.is_dir() {
                        source_root
                    } else {
                        path.parent().map(Path::to_path_buf).unwrap_or_default()
                    },
                    package_name,
                    entry: path,
                    deps,
                },
                dependency_decls: manifest.dependencies,
                has_manifest: true,
            }
        } else {
            let parent = path.parent().map(Path::to_path_buf).unwrap_or_default();
            Self {
                info: ManifestInfo {
                    root: parent.clone(),
                    source_root: parent,
                    package_name: "app".into(),
                    entry: path,
                    deps: BTreeMap::new(),
                },
                dependency_decls: BTreeMap::new(),
                has_manifest: false,
            }
        }
    }

    pub fn package_root(&self, package: &str) -> Option<(PathBuf, PathBuf)> {
        if package == self.info.package_name {
            Some((self.info.source_root.clone(), self.info.entry.clone()))
        } else {
            self.info
                .deps
                .get(package)
                .map(|root| (root.clone(), root.join("index.yuz")))
        }
    }
}

pub fn path_to_uri(path: &Path) -> String {
    let abs = path.canonicalize().unwrap_or_else(|_| absolute_path(path));
    let mut text = abs.to_string_lossy().replace('\\', "/");
    if cfg!(windows) {
        let bytes = text.as_bytes();
        if bytes.len() >= 2 && bytes[1] == b':' && bytes[0].is_ascii_alphabetic() {
            let lower = (bytes[0] as char).to_ascii_lowercase();
            text = format!("{lower}{}", &text[1..]);
        }
    }
    let mut uri = String::from("file://");
    if !text.starts_with('/') {
        uri.push('/');
    }
    for byte in text.bytes() {
        let keep = byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'-' | b'_' | b'.' | b'~');
        if keep {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}

pub fn uri_to_path(uri: &str) -> PathBuf {
    let rest = uri.strip_prefix("file://").unwrap_or(uri);
    let rest = match rest.find('/') {
        Some(index) if !rest.starts_with('/') => &rest[index..],
        _ => rest,
    };
    let bytes = rest.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let Ok(value) = u8::from_str_radix(&rest[i + 1..i + 3], 16) {
                decoded.push(value);
                i += 3;
                continue;
            }
        }
        decoded.push(bytes[i]);
        i += 1;
    }
    let mut text = String::from_utf8_lossy(&decoded).into_owned();
    if cfg!(windows) {
        let bytes = text.as_bytes();
        if bytes.len() >= 3 && bytes[0] == b'/' && bytes[2] == b':' {
            text.remove(0);
        }
        text = text.replace('/', "\\");
    }
    PathBuf::from(text)
}

pub fn use_alias(u: &UseDecl) -> Option<String> {
    u.alias.clone().or_else(|| u.path.last().cloned())
}

fn declaration_kind_from_file(
    file: &Path,
    name: &str,
    sub: Option<&str>,
) -> Option<(SymKind, String, Option<TypeInfo>, usize, usize)> {
    let text = std::fs::read_to_string(file).ok()?;
    let program = parser::parse(&text).ok()?;
    let tokens = tokenize(&text);
    for item in &program.items {
        match item {
            Item::Function(f) if f.name == name => {
                let (ns, ne) = find_decl_name(&tokens, f.span, &f.name)?;
                return Some((
                    SymKind::Function,
                    format_function(f, None),
                    Some(function_type(f, None)),
                    ns,
                    ne,
                ));
            }
            Item::Struct(s) if s.name == name => {
                let (ns, ne) = find_decl_name(&tokens, s.span, &s.name)?;
                if let Some(sub) = sub {
                    for field in &s.fields {
                        if field.name == sub {
                            let (ns, ne) = find_decl_name(&tokens, field.span, &field.name)?;
                            return Some((
                                SymKind::Field,
                                format!("field `{}`: {}", field.name, format_type(&field.ty)),
                                Some(type_from_ast(&field.ty)),
                                ns,
                                ne,
                            ));
                        }
                    }
                    if let Some((method_file_name, method_name)) =
                        method_in_file(&program, &tokens, &s.name, sub)
                    {
                        let _ = method_file_name;
                        let _ = method_name;
                    }
                }
                return Some((
                    SymKind::Struct,
                    format!("struct {}{}", s.name, format_generics(&s.generics)),
                    Some(TypeInfo::named(&s.name)),
                    ns,
                    ne,
                ));
            }
            Item::Enum(e) if e.name == name => {
                let (ns, ne) = find_decl_name(&tokens, e.span, &e.name)?;
                if let Some(sub) = sub {
                    for variant in &e.variants {
                        if variant.name == sub {
                            let (ns, ne) = find_decl_name(&tokens, variant.span, &variant.name)?;
                            return Some((
                                SymKind::Variant,
                                format_variant(&e.name, variant),
                                Some(TypeInfo::named(&e.name)),
                                ns,
                                ne,
                            ));
                        }
                    }
                }
                return Some((
                    SymKind::Enum,
                    format!("enum {}{}", e.name, format_generics(&e.generics)),
                    Some(TypeInfo::named(&e.name)),
                    ns,
                    ne,
                ));
            }
            Item::Interface(i) if i.name == name => {
                let (ns, ne) = find_decl_name(&tokens, i.span, &i.name)?;
                return Some((
                    SymKind::Interface,
                    format!("interface {}{}", i.name, format_generics(&i.generics)),
                    Some(TypeInfo::named(&i.name)),
                    ns,
                    ne,
                ));
            }
            Item::Impl(imp) => {
                if let Type::Named(target, _) = &imp.target {
                    if target.rsplit("::").next() == Some(name) {
                        for method in &imp.methods {
                            if method.name == name {
                                let (ns, ne) = find_decl_name(&tokens, method.span, &method.name)?;
                                return Some((
                                    SymKind::Method,
                                    format_function(method, Some(name)),
                                    Some(function_type(method, Some(name))),
                                    ns,
                                    ne,
                                ));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(sub) = sub {
        for item in &program.items {
            if let Item::Impl(imp) = item {
                if let Type::Named(target, _) = &imp.target {
                    if target.rsplit("::").next() == Some(name) {
                        for method in &imp.methods {
                            if method.name == sub {
                                let (ns, ne) = find_decl_name(&tokens, method.span, &method.name)?;
                                return Some((
                                    SymKind::Method,
                                    format_function(method, Some(name)),
                                    Some(function_type(method, Some(name))),
                                    ns,
                                    ne,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

fn method_in_file<'a>(
    _program: &'a Program,
    _tokens: &[RawToken<'_>],
    _owner: &str,
    _method: &str,
) -> Option<(&'a str, &'a str)> {
    None
}

pub fn external_definition(external: &External) -> Option<Location> {
    match external {
        External::ModuleFile(file) => {
            let text = std::fs::read_to_string(file).ok().unwrap_or_default();
            let index = LineIndex::new(&text);
            Some(Location {
                uri: path_to_uri(file),
                range: index.range(&text, 0, 0),
            })
        }
        External::ModuleSymbol { file, name, sub } => {
            let (kind, _detail, _ty, ns, ne) =
                declaration_kind_from_file(file, name, sub.as_deref())?;
            let _ = kind;
            let text = std::fs::read_to_string(file).ok()?;
            let index = LineIndex::new(&text);
            Some(Location {
                uri: path_to_uri(file),
                range: index.range(&text, ns, ne),
            })
        }
        _ => None,
    }
}

/// Resolve a `use` path against the current project layout.
pub fn resolve_import(ctx: &ProjectContext, path: &[String]) -> ImportTarget {
    let Some(first) = path.first() else {
        return ImportTarget::Unknown;
    };
    if first == "std" {
        if path.len() == 2 && STD_MODULES.iter().any(|(name, _)| *name == path[1]) {
            return ImportTarget::StdModule(path[1].clone());
        }
        let refs: Vec<&str> = path.iter().map(String::as_str).collect();
        if let Some(export) = find_std_export(&refs) {
            return ImportTarget::StdFunction(export);
        }
        return ImportTarget::Unknown;
    }
    let Some((source_root, entry)) = ctx.package_root(first) else {
        return ImportTarget::Unknown;
    };
    let parts = &path[1..];
    if parts.is_empty() {
        if let Some(file) = entry_file(&source_root, &entry) {
            return ImportTarget::ModuleFile(file);
        }
        return ImportTarget::Unknown;
    }
    for length in (1..=parts.len()).rev() {
        if let Some(file) = locate_module_file(&source_root, &parts[..length]) {
            let rest = &parts[length..];
            if rest.is_empty() {
                return ImportTarget::ModuleFile(file);
            }
            if rest.len() <= 2 {
                return ImportTarget::Declaration {
                    file,
                    name: rest[0].clone(),
                    sub: rest.get(1).cloned(),
                };
            }
        }
    }
    // Root module declarations live in index.yuz / main.yuz / the package entry.
    if let Some(file) = entry_file(&source_root, &entry) {
        if parts.len() <= 2 {
            return ImportTarget::Declaration {
                file,
                name: parts[0].clone(),
                sub: parts.get(1).cloned(),
            };
        }
    }
    ImportTarget::Unknown
}

fn entry_file(source_root: &Path, preferred: &Path) -> Option<PathBuf> {
    for candidate in [
        source_root.join("index.yuz"),
        source_root.join("main.yuz"),
        preferred.to_path_buf(),
    ] {
        if candidate.is_file() {
            return Some(candidate.canonicalize().unwrap_or(candidate));
        }
    }
    None
}

pub fn locate_module_file(source_root: &Path, parts: &[String]) -> Option<PathBuf> {
    if parts.is_empty() {
        return None;
    }
    let mut base = source_root.to_path_buf();
    for part in parts {
        base.push(part);
    }
    let leaf = base.with_extension("yuz");
    let index = base.join("index.yuz");
    for candidate in [leaf, index] {
        if candidate.is_file() {
            return Some(candidate.canonicalize().unwrap_or(candidate));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Analyser
// ---------------------------------------------------------------------------

struct Analyzer<'a, 'c> {
    checked: Option<&'c crate::hir::SemanticModel>,
    text: &'a str,
    tokens: Vec<RawToken<'a>>,
    ctx: &'a ProjectContext,
    symbols: Vec<SymbolInfo>,
    occurrences: Vec<Occurrence>,
    scopes: Vec<ScopeInfo>,
    scope_stack: Vec<usize>,
    generic_scopes: Vec<GenericScope>,
    top: HashMap<String, usize>,
    struct_members: HashMap<String, Vec<usize>>,
    interface_members: HashMap<String, Vec<usize>>,
    enum_variants: HashMap<String, Vec<usize>>,
    imports: HashMap<String, usize>,
    import_targets: HashMap<String, ImportTarget>,
    std_symbols: HashMap<String, usize>,
    builtin_method_symbols: HashMap<(String, String), usize>,
    return_stack: Vec<Vec<TypeInfo>>,
    closure_hint: Vec<Option<TypeInfo>>,
}

impl<'a, 'c> Analyzer<'a, 'c> {
    fn new(text: &'a str, ctx: &'a ProjectContext) -> Self {
        Self {
            checked: None,
            text,
            tokens: tokenize(text),
            ctx,
            symbols: Vec::new(),
            occurrences: Vec::new(),
            scopes: Vec::new(),
            scope_stack: Vec::new(),
            generic_scopes: Vec::new(),
            top: HashMap::new(),
            struct_members: HashMap::new(),
            interface_members: HashMap::new(),
            enum_variants: HashMap::new(),
            imports: HashMap::new(),
            import_targets: HashMap::new(),
            std_symbols: HashMap::new(),
            builtin_method_symbols: HashMap::new(),
            return_stack: Vec::new(),
            closure_hint: Vec::new(),
        }
    }

    fn add_symbol(&mut self, mut info: SymbolInfo) -> usize {
        let id = self.symbols.len();
        info.id = id;
        self.symbols.push(info);
        id
    }

    fn record(&mut self, start: usize, end: usize, symbol: usize, declaration: bool) {
        if start >= end {
            return;
        }
        if self
            .occurrences
            .iter()
            .any(|o| o.start == start && o.end == end && o.symbol == symbol)
        {
            return;
        }
        self.occurrences.push(Occurrence {
            start,
            end,
            symbol,
            declaration,
        });
    }

    fn ident_token_in(&self, start: usize, end: usize, name: &str) -> Option<(usize, usize)> {
        self.tokens
            .iter()
            .find(|t| {
                t.kind == TokKind::Ident && t.text == name && t.start >= start && t.end <= end
            })
            .map(|t| (t.start, t.end))
    }

    fn find_decl_name_any(&self, span: Span, name: &str) -> Option<(usize, usize)> {
        if let Some(found) = self.ident_token_in(span.start, span.end, name) {
            return Some(found);
        }
        // Keywords can be used as field-ish names only rarely; fall back to word scan.
        let text = self.text.get(span.start..span.end)?;
        let offset = text.find(name)?;
        let start = span.start + offset;
        Some((start, start + name.len()))
    }

    fn matching_brace(&self, open_idx: usize) -> Option<usize> {
        let mut depth = 0usize;
        for index in open_idx..self.tokens.len() {
            let token = &self.tokens[index];
            if token.kind == TokKind::Punct {
                if token.is("{") {
                    depth += 1;
                } else if token.is("}") {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return Some(index);
                    }
                }
            }
        }
        None
    }

    fn matching_paren(&self, open_idx: usize) -> Option<usize> {
        let mut depth = 0usize;
        for index in open_idx..self.tokens.len() {
            let token = &self.tokens[index];
            if token.kind == TokKind::Punct {
                if token.is("(") {
                    depth += 1;
                } else if token.is(")") {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return Some(index);
                    }
                }
            }
        }
        None
    }

    /// Find the first `{` at/after `anchor` that is inside `limit` and return
    /// `(open_start, close_end, open_idx, close_idx)`.
    fn block_after(&self, anchor: usize, limit: usize) -> Option<(usize, usize, usize, usize)> {
        for (index, token) in self.tokens.iter().enumerate() {
            if token.is("{") && token.start >= anchor && token.start < limit {
                let close = self.matching_brace(index)?;
                let close_end = self.tokens.get(close).map(|t| t.end).unwrap_or(limit);
                return Some((token.start, close_end, index, close));
            }
        }
        None
    }

    fn push_scope(&mut self, start: usize, end: usize) -> usize {
        self.scopes.push(ScopeInfo {
            start,
            end,
            bindings: vec![],
        });
        let index = self.scopes.len() - 1;
        self.scope_stack.push(index);
        index
    }

    fn pop_scope(&mut self) {
        self.scope_stack.pop();
    }

    fn bind(&mut self, name: &str, symbol: usize, declared_at: usize) {
        let index = self
            .scope_stack
            .last()
            .copied()
            .unwrap_or(self.scopes.len().saturating_sub(1));
        if let Some(scope) = self.scopes.get_mut(index) {
            scope.bindings.push(Binding {
                name: name.into(),
                symbol,
                declared_at,
            });
        }
    }

    fn lookup_local(&self, name: &str, offset: usize) -> Option<usize> {
        if let Some(id) = self
            .scopes
            .iter()
            .rev()
            .filter(|scope| scope.start <= offset && offset <= scope.end)
            .flat_map(|scope| scope.bindings.iter().rev())
            .find(|binding| binding.name == name && binding.declared_at <= offset)
        {
            return Some(id.symbol);
        }
        // Generic type parameters are stored separately but can share value
        // position lookups only for type annotations, handled by lookup_type.
        None
    }

    fn add_local(
        &mut self,
        name: &str,
        kind: SymKind,
        ty: Option<TypeInfo>,
        detail: String,
        name_span: Option<(usize, usize)>,
        declared_at: usize,
        readonly: bool,
    ) -> usize {
        let (ns, ne) = name_span.unwrap_or((declared_at, declared_at));
        let id = self.add_symbol(SymbolInfo {
            id: 0,
            name: name.into(),
            kind,
            semantic: kind.semantic_token(),
            detail,
            ty: ty.clone(),
            external: None,
            owner: None,
            decl_start: ns,
            decl_end: ne,
            name_start: ns,
            name_end: ne,
            renameable: kind != SymKind::Param || name != "this",
            readonly,
            default_library: false,
            std_export: None,
        });
        if let Some((start, end)) = name_span {
            self.record(start, end, id, true);
        }
        self.bind(name, id, declared_at);
        id
    }

    fn resolve_use_target(
        &mut self,
        path: &[String],
        span: Span,
        alias_span: (usize, usize),
        alias: &str,
    ) -> (usize, ImportTarget) {
        let target = resolve_import(self.ctx, path);
        let (
            kind,
            semantic,
            detail,
            ty,
            external,
            file,
            decl_start,
            decl_end,
            name_start,
            name_end,
            default_library,
            std_export,
        ) = match &target {
            ImportTarget::StdModule(module) => (
                SymKind::Import,
                "namespace",
                format!("std.{module} module"),
                None,
                Some(External::StdModule(module.clone())),
                None,
                alias_span.0,
                alias_span.1,
                alias_span.0,
                alias_span.1,
                true,
                None,
            ),
            ImportTarget::StdFunction(export) => (
                SymKind::Import,
                if export.module.is_some() {
                    "function"
                } else {
                    "function"
                },
                export.signature.to_string(),
                Some(std_export_type(export)),
                Some(External::StdFunction),
                None,
                alias_span.0,
                alias_span.1,
                alias_span.0,
                alias_span.1,
                true,
                Some(*export),
            ),
            ImportTarget::ModuleFile(file) => (
                SymKind::Import,
                "namespace",
                format!(
                    "module {}",
                    file.file_stem().and_then(|s| s.to_str()).unwrap_or("?")
                ),
                None,
                Some(External::ModuleFile(file.clone())),
                Some(file.clone()),
                0,
                0,
                0,
                0,
                false,
                None,
            ),
            ImportTarget::Declaration { file, name, sub } => {
                let found = declaration_kind_from_file(file, name, sub.as_deref());
                let (kind, detail, ty, ns, ne) = match found {
                    Some((kind, detail, ty, ns, ne)) => (kind, detail, ty, ns, ne),
                    None => (
                        SymKind::Import,
                        format!("{} (imported)", path.join(".")),
                        None,
                        0,
                        0,
                    ),
                };
                (
                    SymKind::Import,
                    semantic_for_kind(kind),
                    detail,
                    ty,
                    Some(External::ModuleSymbol {
                        file: file.clone(),
                        name: name.clone(),
                        sub: sub.clone(),
                    }),
                    Some(file.clone()),
                    ns,
                    ne,
                    ns,
                    ne,
                    false,
                    None,
                )
            }
            ImportTarget::Unknown => (
                SymKind::Import,
                "namespace",
                format!("use {}", path.join(".")),
                None,
                None,
                None,
                alias_span.0,
                alias_span.1,
                alias_span.0,
                alias_span.1,
                false,
                None,
            ),
        };
        let id = self.add_symbol(SymbolInfo {
            id: 0,
            name: alias.into(),
            kind,
            semantic,
            detail,
            ty,
            external,
            owner: None,
            decl_start,
            decl_end,
            name_start,
            name_end,
            renameable: false,
            readonly: true,
            default_library,
            std_export,
        });
        let _ = (span, file);
        self.record(alias_span.0, alias_span.1, id, true);
        (id, target)
    }

    fn std_symbol(
        &mut self,
        export: &'static StdExport,
        name_start: usize,
        name_end: usize,
    ) -> usize {
        let key = format!("{}::{}", export.module.unwrap_or(""), export.name);
        if let Some(id) = self.std_symbols.get(&key) {
            return *id;
        }
        let ty = std_export_type(export);
        let id = self.add_symbol(SymbolInfo {
            id: 0,
            name: export.name.into(),
            kind: SymKind::Builtin,
            semantic: if export.module.is_some() {
                "function"
            } else {
                "function"
            },
            detail: export.signature.into(),
            ty: Some(ty),
            external: None,
            owner: export.module.map(str::to_string),
            decl_start: name_start,
            decl_end: name_end,
            name_start,
            name_end,
            renameable: false,
            readonly: true,
            default_library: true,
            std_export: Some(export),
        });
        self.std_symbols.insert(key, id);
        id
    }

    fn builtin_method_symbol(
        &mut self,
        type_name: &str,
        method: &'static BuiltinMethod,
        ty: TypeInfo,
        name_start: usize,
        name_end: usize,
    ) -> usize {
        let key = (type_name.to_string(), method.name.to_string());
        if let Some(id) = self.builtin_method_symbols.get(&key) {
            return *id;
        }
        let id = self.add_symbol(SymbolInfo {
            id: 0,
            name: method.name.into(),
            kind: SymKind::Builtin,
            semantic: "method",
            detail: method.signature.into(),
            ty: Some(ty),
            external: None,
            owner: Some(type_name.into()),
            decl_start: name_start,
            decl_end: name_end,
            name_start,
            name_end,
            renameable: false,
            readonly: true,
            default_library: true,
            std_export: None,
        });
        self.builtin_method_symbols.insert(key, id);
        id
    }

    fn lookup_type_symbol(&self, name: &str, offset: usize) -> Option<(usize, SymKind)> {
        if let Some(id) = self.generic_symbol(name, offset) {
            return Some((id, SymKind::TypeParam));
        }
        if let Some(id) = self.top.get(name) {
            let kind = self.symbols[*id].kind;
            if matches!(kind, SymKind::Struct | SymKind::Enum | SymKind::Interface) {
                return Some((*id, kind));
            }
        }
        if let Some(id) = self.imports.get(name) {
            return Some((*id, SymKind::Import));
        }
        None
    }

    fn generic_symbol(&self, name: &str, offset: usize) -> Option<usize> {
        for scope in self.generic_scopes.iter().rev() {
            if scope.start <= offset && offset <= scope.end {
                if let Some(id) = scope.names.get(name) {
                    return Some(*id);
                }
            }
        }
        None
    }

    fn record_type_in_region(&mut self, ty: &Type, start: usize, end: usize, cursor: &mut usize) {
        match ty {
            Type::Named(name, args) => {
                let short = name.rsplit("::").next().unwrap_or(name);
                if !is_builtin_type(short) {
                    if let Some((id, _kind)) = self.lookup_type_symbol(short, start) {
                        if let Some(token) = self.tokens.iter().find(|t| {
                            t.kind == TokKind::Ident
                                && t.text == short
                                && t.start >= *cursor
                                && t.end <= end
                        }) {
                            let (ts, te) = (token.start, token.end);
                            *cursor = te;
                            self.record(ts, te, id, false);
                        }
                    }
                }
                for arg in args {
                    self.record_type_in_region(arg, start, end, cursor);
                }
            }
            Type::Slice(inner) | Type::Nullable(inner) => {
                self.record_type_in_region(inner, start, end, cursor)
            }
            Type::Array(inner, _) => self.record_type_in_region(inner, start, end, cursor),
            Type::Dyn(name) => {
                if let Some((id, _)) =
                    self.lookup_type_symbol(name.rsplit("::").next().unwrap_or(name), start)
                {
                    if let Some(token) = self.tokens.iter().find(|t| {
                        t.kind == TokKind::Ident
                            && t.text == name.as_str()
                            && t.start >= *cursor
                            && t.end <= end
                    }) {
                        let (ts, te) = (token.start, token.end);
                        *cursor = te;
                        self.record(ts, te, id, false);
                    }
                }
            }
            Type::Function(sig) => {
                for param in &sig.params {
                    self.record_type_in_region(&param.ty, start, end, cursor);
                }
                self.record_type_in_region(&sig.return_type, start, end, cursor);
            }
            Type::Unit | Type::Infer => {}
        }
    }

    fn add_generic_params(
        &mut self,
        generics: &[GenericParam],
        name_end: usize,
        header_end: usize,
        scope_start: usize,
        scope_end: usize,
    ) {
        if generics.is_empty() {
            return;
        }
        let mut cursor = name_end;
        let mut names = HashMap::new();
        // Limit the declaration search to the header before the body.
        let search_end = self
            .tokens
            .iter()
            .find(|t| t.start >= name_end && t.start < header_end && (t.is("{") || t.is("(")))
            .map(|t| t.start)
            .unwrap_or(header_end);
        for generic in generics {
            let token = self.tokens.iter().find(|t| {
                t.kind == TokKind::Ident
                    && t.text == generic.name
                    && t.start >= cursor
                    && t.end <= search_end
            });
            let (ns, ne) = token
                .map(|t| (t.start, t.end))
                .unwrap_or((name_end, name_end));
            if let Some(t) = token {
                cursor = t.end;
            }
            let id = self.add_symbol(SymbolInfo {
                id: 0,
                name: generic.name.clone(),
                kind: SymKind::TypeParam,
                semantic: "typeParameter",
                detail: format!("type parameter {}", generic.name),
                ty: None,
                external: None,
                owner: None,
                decl_start: ns,
                decl_end: ne,
                name_start: ns,
                name_end: ne,
                renameable: ne > ns,
                readonly: true,
                default_library: false,
                std_export: None,
            });
            if ne > ns {
                self.record(ns, ne, id, true);
            }
            names.insert(generic.name.clone(), id);
        }
        self.generic_scopes.push(GenericScope {
            start: scope_start,
            end: scope_end,
            names,
        });
    }

    fn run(&mut self, program: &Program) {
        // Pass 1: declarations.
        for item in &program.items {
            match item {
                Item::Use(u) => {
                    let alias = use_alias(u);
                    if let Some(alias) = alias {
                        let span = self.use_alias_span(u, &alias);
                        // Record path parts that are not the alias token as namespace-ish occurrences later.
                        let (id, target) = self.resolve_use_target(&u.path, u.span, span, &alias);
                        self.imports.insert(alias, id);
                        self.import_targets
                            .insert(self.symbols[id].name.clone(), target);
                    }
                }
                Item::Function(f) => self.declare_function(f, None),
                Item::Struct(s) => {
                    let (ns, ne) = self
                        .find_decl_name_any(s.span, &s.name)
                        .unwrap_or((s.span.start, s.span.start));
                    let id = self.add_symbol(SymbolInfo {
                        id: 0,
                        name: s.name.clone(),
                        kind: SymKind::Struct,
                        semantic: "class",
                        detail: format!("struct {}{}", s.name, format_generics(&s.generics)),
                        ty: Some(TypeInfo::named(&s.name)),
                        external: None,
                        owner: None,
                        decl_start: s.span.start,
                        decl_end: s.span.end,
                        name_start: ns,
                        name_end: ne,
                        renameable: true,
                        readonly: true,
                        default_library: false,
                        std_export: None,
                    });
                    self.top.insert(s.name.clone(), id);
                    self.record(ns, ne, id, true);
                    for field in &s.fields {
                        let (fns, fne) = self
                            .find_decl_name_any(field.span, &field.name)
                            .unwrap_or((field.span.start, field.span.start));
                        let fid = self.add_symbol(SymbolInfo {
                            id: 0,
                            name: field.name.clone(),
                            kind: SymKind::Field,
                            semantic: "property",
                            detail: format!("{}: {}", field.name, format_type(&field.ty)),
                            ty: Some(type_from_ast(&field.ty)),
                            external: None,
                            owner: Some(s.name.clone()),
                            decl_start: field.span.start,
                            decl_end: field.span.end,
                            name_start: fns,
                            name_end: fne,
                            renameable: true,
                            readonly: false,
                            default_library: false,
                            std_export: None,
                        });
                        self.record(fns, fne, fid, true);
                        self.struct_members
                            .entry(s.name.clone())
                            .or_default()
                            .push(fid);
                    }
                }
                Item::Enum(e) => {
                    let (ns, ne) = self
                        .find_decl_name_any(e.span, &e.name)
                        .unwrap_or((e.span.start, e.span.start));
                    let id = self.add_symbol(SymbolInfo {
                        id: 0,
                        name: e.name.clone(),
                        kind: SymKind::Enum,
                        semantic: "enum",
                        detail: format!("enum {}{}", e.name, format_generics(&e.generics)),
                        ty: Some(TypeInfo::named(&e.name)),
                        external: None,
                        owner: None,
                        decl_start: e.span.start,
                        decl_end: e.span.end,
                        name_start: ns,
                        name_end: ne,
                        renameable: true,
                        readonly: true,
                        default_library: false,
                        std_export: None,
                    });
                    self.top.insert(e.name.clone(), id);
                    self.record(ns, ne, id, true);
                    for variant in &e.variants {
                        let (vns, vne) = self
                            .find_decl_name_any(variant.span, &variant.name)
                            .unwrap_or((variant.span.start, variant.span.start));
                        let payload: Vec<TypeInfo> =
                            variant.payload.iter().map(type_from_ast).collect();
                        let vid = self.add_symbol(SymbolInfo {
                            id: 0,
                            name: variant.name.clone(),
                            kind: SymKind::Variant,
                            semantic: "enumMember",
                            detail: format_variant(&e.name, variant),
                            ty: Some(TypeInfo::Function(
                                payload,
                                Box::new(TypeInfo::named(&e.name)),
                                false,
                            )),
                            external: None,
                            owner: Some(e.name.clone()),
                            decl_start: variant.span.start,
                            decl_end: variant.span.end,
                            name_start: vns,
                            name_end: vne,
                            renameable: true,
                            readonly: true,
                            default_library: false,
                            std_export: None,
                        });
                        self.record(vns, vne, vid, true);
                        self.enum_variants
                            .entry(e.name.clone())
                            .or_default()
                            .push(vid);
                    }
                }
                Item::Interface(i) => {
                    let (ns, ne) = self
                        .find_decl_name_any(i.span, &i.name)
                        .unwrap_or((i.span.start, i.span.start));
                    let id = self.add_symbol(SymbolInfo {
                        id: 0,
                        name: i.name.clone(),
                        kind: SymKind::Interface,
                        semantic: "interface",
                        detail: format!("interface {}{}", i.name, format_generics(&i.generics)),
                        ty: Some(TypeInfo::named(&i.name)),
                        external: None,
                        owner: None,
                        decl_start: i.span.start,
                        decl_end: i.span.end,
                        name_start: ns,
                        name_end: ne,
                        renameable: true,
                        readonly: true,
                        default_library: false,
                        std_export: None,
                    });
                    self.top.insert(i.name.clone(), id);
                    self.record(ns, ne, id, true);
                    for method in &i.methods {
                        let (mns, mne) = self.decl_name_span(method.span, &method.name);
                        let mid = self.add_symbol(SymbolInfo {
                            id: 0,
                            name: method.name.clone(),
                            kind: SymKind::Method,
                            semantic: "method",
                            detail: format_function(method, Some(&i.name)),
                            ty: Some(function_type(method, Some(&i.name))),
                            external: None,
                            owner: Some(i.name.clone()),
                            decl_start: method.span.start,
                            decl_end: method.span.end,
                            name_start: mns,
                            name_end: mne,
                            renameable: true,
                            readonly: true,
                            default_library: false,
                            std_export: None,
                        });
                        self.record(mns, mne, mid, true);
                        self.interface_members
                            .entry(i.name.clone())
                            .or_default()
                            .push(mid);
                    }
                }
                Item::Impl(imp) => {
                    if let Type::Named(target, _) = &imp.target {
                        let owner = target.rsplit("::").next().unwrap_or(target).to_string();
                        for method in &imp.methods {
                            let (mns, mne) = self.decl_name_span(method.span, &method.name);
                            let mid = self.add_symbol(SymbolInfo {
                                id: 0,
                                name: method.name.clone(),
                                kind: SymKind::Method,
                                semantic: "method",
                                detail: format_function(method, Some(&owner)),
                                ty: Some(function_type(method, Some(&owner))),
                                external: None,
                                owner: Some(owner.clone()),
                                decl_start: method.span.start,
                                decl_end: method.span.end,
                                name_start: mns,
                                name_end: mne,
                                renameable: true,
                                readonly: true,
                                default_library: false,
                                std_export: None,
                            });
                            self.record(mns, mne, mid, true);
                            self.struct_members
                                .entry(owner.clone())
                                .or_default()
                                .push(mid);
                        }
                    }
                }
            }
        }
        // Pass 2: generics.
        for item in &program.items {
            match item {
                Item::Function(f) => {
                    let (_, ne) = self.decl_name_span(f.span, &f.name);
                    self.add_generic_params(&f.generics, ne, f.span.end, f.span.start, f.span.end);
                }
                Item::Struct(s) => {
                    let (_, ne) = self
                        .find_decl_name_any(s.span, &s.name)
                        .unwrap_or((s.span.start, s.span.start));
                    self.add_generic_params(&s.generics, ne, s.span.end, s.span.start, s.span.end);
                }
                Item::Enum(e) => {
                    let (_, ne) = self
                        .find_decl_name_any(e.span, &e.name)
                        .unwrap_or((e.span.start, e.span.start));
                    self.add_generic_params(&e.generics, ne, e.span.end, e.span.start, e.span.end);
                }
                Item::Interface(i) => {
                    let (_, ne) = self
                        .find_decl_name_any(i.span, &i.name)
                        .unwrap_or((i.span.start, i.span.start));
                    self.add_generic_params(&i.generics, ne, i.span.end, i.span.start, i.span.end);
                }
                _ => {}
            }
        }
        // Pass 3: type annotations.
        for item in &program.items {
            match item {
                Item::Function(f) => self.annotate_function(f, None),
                Item::Struct(s) => {
                    for field in &s.fields {
                        if let Some((fns, fne)) =
                            self.ident_token_in(field.span.start, field.span.end, &field.name)
                        {
                            let mut cursor = fne;
                            self.record_type_in_region(&field.ty, fns, field.span.end, &mut cursor);
                        }
                    }
                }
                Item::Enum(e) => {
                    for variant in &e.variants {
                        if let Some((vns, vne)) =
                            self.ident_token_in(variant.span.start, variant.span.end, &variant.name)
                        {
                            let mut cursor = vne;
                            for ty in &variant.payload {
                                self.record_type_in_region(ty, vns, variant.span.end, &mut cursor);
                            }
                        }
                    }
                }
                Item::Interface(i) => {
                    for method in &i.methods {
                        self.annotate_function(method, Some(&i.name));
                    }
                }
                Item::Impl(imp) => {
                    let owner = match &imp.target {
                        Type::Named(name, _) => {
                            Some(name.rsplit("::").next().unwrap_or(name).to_string())
                        }
                        _ => None,
                    };
                    for method in &imp.methods {
                        self.annotate_function(method, owner.as_deref());
                    }
                }
                _ => {}
            }
        }
        // Pass 4: bodies.
        for item in &program.items {
            match item {
                Item::Function(f) => self.walk_function(f, None, false),
                Item::Impl(imp) => {
                    let owner = match &imp.target {
                        Type::Named(name, _) => {
                            Some(name.rsplit("::").next().unwrap_or(name).to_string())
                        }
                        _ => None,
                    };
                    for method in &imp.methods {
                        self.walk_function(method, owner.as_deref(), false);
                    }
                }
                Item::Interface(i) => {
                    for method in &i.methods {
                        // Interface methods have no body (except for their injected receiver).
                        let _ = method;
                        let _ = &i.name;
                    }
                }
                _ => {}
            }
        }
    }

    fn use_alias_span(&self, u: &UseDecl, alias: &str) -> (usize, usize) {
        // Explicit alias: token after `as`.
        if u.alias.is_some() {
            if let Some(as_idx) = self
                .tokens
                .iter()
                .position(|t| t.is("as") && t.start >= u.span.start && t.end <= u.span.end)
            {
                if let Some(token) = self.tokens.get(as_idx + 1) {
                    return (token.start, token.end);
                }
            }
        }
        // Otherwise the last path segment.
        if let Some(token) = self.tokens.iter().rev().find(|t| {
            t.kind == TokKind::Ident
                && t.text == alias
                && t.start >= u.span.start
                && t.end <= u.span.end
        }) {
            return (token.start, token.end);
        }
        (u.span.start, u.span.end)
    }

    fn decl_name_span(&self, span: Span, name: &str) -> (usize, usize) {
        // Function/method declarations: the identifier right after `func`.
        if let Some(func_idx) = self
            .tokens
            .iter()
            .position(|t| t.is("func") && t.start >= span.start && t.end <= span.end)
        {
            for token in &self.tokens[func_idx + 1..] {
                if token.start > span.end {
                    break;
                }
                if token.kind == TokKind::Ident {
                    return (token.start, token.end);
                }
            }
        }
        self.find_decl_name_any(span, name)
            .unwrap_or((span.start, span.start))
    }

    fn declare_function(&mut self, f: &Function, owner: Option<&str>) {
        let (ns, ne) = self.decl_name_span(f.span, &f.name);
        let kind = if owner.is_some() {
            SymKind::Method
        } else {
            SymKind::Function
        };
        let id = self.add_symbol(SymbolInfo {
            id: 0,
            name: f.name.clone(),
            kind,
            semantic: if owner.is_some() {
                "method"
            } else {
                "function"
            },
            detail: format_function(f, owner),
            ty: Some(function_type(f, owner)),
            external: None,
            owner: owner.map(str::to_string),
            decl_start: f.span.start,
            decl_end: f.span.end,
            name_start: ns,
            name_end: ne,
            renameable: true,
            readonly: true,
            default_library: false,
            std_export: None,
        });
        if let Some(owner) = owner {
            self.struct_members
                .entry(owner.into())
                .or_default()
                .push(id);
        } else {
            self.top.insert(f.name.clone(), id);
        }
        self.record(ns, ne, id, true);
    }

    fn annotate_function(&mut self, f: &Function, owner: Option<&str>) {
        let _ = owner;
        for param in &f.params {
            if param.name == "this" && param.span.start == param.span.end {
                continue;
            }
            if let Some((pns, pne)) = self.find_param_span(param) {
                let mut cursor = pne;
                self.record_type_in_region(&param.ty, pns, param.span.end, &mut cursor);
            }
        }
        // Return type region: after the closing ')' of the parameter list up to body/semicolon.
        if let Some((region_start, region_end)) = self.return_type_region(f) {
            let mut cursor = region_start;
            self.record_type_in_region(&f.return_type, region_start, region_end, &mut cursor);
        }
    }

    fn find_param_span(&self, param: &Parameter) -> Option<(usize, usize)> {
        if let Some(found) = self.ident_token_in(param.span.start, param.span.end, &param.name) {
            return Some(found);
        }
        if param.span.start == param.span.end {
            return None;
        }
        (param.span.start, param.span.end).into()
    }

    fn return_type_region(&self, f: &Function) -> Option<(usize, usize)> {
        let (_, ne) = self.decl_name_span(f.span, &f.name);
        let open_idx = self
            .tokens
            .iter()
            .position(|t| t.is("(") && t.start >= ne && t.end <= f.span.end)?;
        let close_idx = self.matching_paren(open_idx)?;
        let start = self.tokens.get(close_idx)?.end;
        let end = self
            .tokens
            .iter()
            .find(|t| t.start >= start && t.end <= f.span.end && (t.is("{") || t.is(";")))
            .map(|t| t.start)
            .unwrap_or(f.span.end);
        if start <= end {
            Some((start, end))
        } else {
            None
        }
    }

    fn walk_function(&mut self, f: &Function, owner: Option<&str>, is_closure: bool) {
        let _ = is_closure;
        if f.body.is_empty() && f.span.start == f.span.end {
            return;
        }
        let (_, ne) = self.decl_name_span(f.span, &f.name);
        let body_anchor = if f.body.is_empty() {
            f.span.end
        } else {
            let search_start = self.return_type_region(f).map(|(_, end)| end).unwrap_or(ne);
            search_start
        };
        let Some((_, block_end, _, _)) = self.block_after(body_anchor, f.span.end) else {
            // Interface method declarations have no body.
            return;
        };
        let scope_idx = self.push_scope(f.span.start, block_end);
        let mut owner_ty = owner.map(TypeInfo::named);
        if let Some(first) = f.params.first() {
            if first.name == "this" {
                // Inject the receiver.
                let this_ty = owner_ty.clone().unwrap_or(TypeInfo::named("Self"));
                let _ = &mut owner_ty;
                let tid = self.add_symbol(SymbolInfo {
                    id: 0,
                    name: "this".into(),
                    kind: SymKind::Param,
                    semantic: "variable",
                    detail: format!("this: {}", this_ty.display()),
                    ty: Some(this_ty),
                    external: None,
                    owner: owner.map(str::to_string),
                    decl_start: f.span.start,
                    decl_end: f.span.start,
                    name_start: f.span.start,
                    name_end: f.span.start,
                    renameable: false,
                    readonly: false,
                    default_library: false,
                    std_export: None,
                });
                self.bind("this", tid, f.span.start);
            }
        }
        for param in &f.params {
            if param.name == "this" && param.span.start == param.span.end {
                continue;
            }
            let ty = type_from_ast(&param.ty);
            let span = self.find_param_span(param);
            let detail = format!(
                "{}param {}: {}",
                if param.mutable { "ref " } else { "" },
                param.name,
                if matches!(ty, TypeInfo::Unknown) {
                    "?".into()
                } else {
                    format_type(&param.ty)
                }
            );
            self.add_local(
                &param.name,
                SymKind::Param,
                Some(ty),
                detail,
                span,
                param.span.start,
                false,
            );
        }
        self.return_stack.push(Vec::new());
        self.walk_stmts(&f.body);
        self.return_stack.pop();
        let _ = scope_idx;
        self.pop_scope();
    }

    fn walk_body(
        &mut self,
        stmts: &[Stmt],
        anchor: usize,
        limit: usize,
        bind: Option<(&str, usize, TypeInfo, bool, Option<(usize, usize)>, String)>,
    ) {
        let range = self
            .block_after(anchor, limit)
            .map(|(open, close, _, _)| (open, close))
            .unwrap_or((anchor, limit));
        self.push_scope(range.0, range.1);
        if let Some((name, declared_at, ty, readonly, span, detail)) = bind {
            let _ = &ty;
            self.add_local(
                name,
                SymKind::Local,
                Some(ty),
                detail,
                span,
                declared_at,
                readonly,
            );
        }
        self.walk_stmts(stmts);
        self.pop_scope();
    }

    fn walk_stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let binding_span = self.let_name_span(stmt.span.start, value.span.start, name);
                let value_ty = self.walk_expr(&value, ty.as_ref().map(type_from_ast).as_ref());
                let declared_ty = match ty {
                    Some(t) => type_from_ast(t),
                    None => value_ty.clone(),
                };
                if let Some((_, ne)) = binding_span {
                    if let Some(t) = ty {
                        let mut cursor = ne;
                        self.record_type_in_region(
                            t,
                            binding_span.unwrap().0,
                            value.span.start,
                            &mut cursor,
                        );
                    }
                }
                let ty_display = if matches!(declared_ty, TypeInfo::Unknown) {
                    ty.as_ref().map(format_type).unwrap_or_else(|| "?".into())
                } else {
                    declared_ty.display()
                };
                let detail = format!(
                    "{} {}: {}",
                    if *mutable { "var" } else { "const" },
                    name,
                    ty_display
                );
                let declared_at = binding_span.map(|(s, _)| s).unwrap_or(stmt.span.start);
                self.add_local(
                    name,
                    SymKind::Local,
                    Some(declared_ty),
                    detail,
                    binding_span,
                    declared_at,
                    !*mutable,
                );
            }
            StmtKind::Assign { target, value, .. } => {
                self.walk_expr(target, None);
                self.walk_expr(value, None);
            }
            StmtKind::Expr(expr) | StmtKind::Throw(expr) => {
                self.walk_expr(expr, None);
            }
            StmtKind::Return(value) => {
                if let Some(expr) = value {
                    let ty = self.walk_expr(expr, None);
                    if let Some(frame) = self.return_stack.last_mut() {
                        frame.push(ty);
                    }
                }
            }
            StmtKind::TryCatch {
                body,
                error,
                catch_body,
            } => {
                self.walk_body(body, stmt.span.start, stmt.span.end, None);
                // Find `catch error {` after the try block.
                let catch_idx = self.tokens.iter().position(|t| {
                    t.is("catch") && t.start >= stmt.span.start && t.end <= stmt.span.end
                });
                if let Some(idx) = catch_idx {
                    let error_token = self.tokens.get(idx + 1).map(|t| (t.start, t.end));
                    let anchor = self
                        .tokens
                        .get(idx + 1)
                        .map(|t| t.end)
                        .unwrap_or(stmt.span.start);
                    let detail = format!("error: Error");
                    self.walk_body(
                        catch_body,
                        anchor,
                        stmt.span.end,
                        Some((
                            error,
                            error_token.map(|s| s.0).unwrap_or(anchor),
                            TypeInfo::named("Error"),
                            true,
                            error_token,
                            detail,
                        )),
                    );
                }
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.walk_expr(condition, None);
                self.walk_body(then_body, condition.span.end, stmt.span.end, None);
                if !else_body.is_empty() {
                    let then_close = self
                        .block_after(condition.span.end, stmt.span.end)
                        .map(|(_, close, _, _)| close)
                        .unwrap_or(condition.span.end);
                    let else_idx = self.tokens.iter().position(|t| {
                        t.is("else") && t.start >= then_close && t.end <= stmt.span.end
                    });
                    if let Some(idx) = else_idx {
                        let next = self.tokens.get(idx + 1);
                        if else_body.len() == 1
                            && matches!(else_body[0].kind, StmtKind::If { .. })
                            && next.is_some_and(|t| t.is("if"))
                        {
                            self.walk_stmt(&else_body[0]);
                        } else {
                            let anchor = next.map(|t| t.end).unwrap_or(then_close);
                            self.walk_body(else_body, anchor, stmt.span.end, None);
                        }
                    }
                }
            }
            StmtKind::While { condition, body } => {
                self.walk_expr(condition, None);
                self.walk_body(body, condition.span.end, stmt.span.end, None);
            }
            StmtKind::For {
                name,
                iterable,
                body,
            } => {
                let iterable_ty = self.walk_expr(iterable, None);
                let elem_ty = iterable_ty.element().unwrap_or_else(|| match &iterable_ty {
                    TypeInfo::Named(n, _) if n == "string" => TypeInfo::named("char"),
                    _ => TypeInfo::Unknown,
                });
                let span = self.for_binding_span(stmt.span.start, name);
                let detail = format!("{}: {}", name, elem_ty.display());
                self.walk_body(
                    body,
                    iterable.span.end,
                    stmt.span.end,
                    Some((
                        name,
                        span.map(|s| s.0).unwrap_or(stmt.span.start),
                        elem_ty,
                        true,
                        span,
                        detail,
                    )),
                );
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                let scope_end = stmt.span.end;
                self.push_scope(stmt.span.start, scope_end);
                if let Some(init) = init {
                    self.walk_stmt(init);
                }
                if let Some(condition) = condition {
                    self.walk_expr(condition, None);
                }
                let anchor = step
                    .as_ref()
                    .map(|s| s.span.end)
                    .or_else(|| condition.as_ref().map(|c| c.span.end))
                    .or_else(|| init.as_ref().map(|i| i.span.end))
                    .unwrap_or(stmt.span.start);
                // The step runs in the loop scope; find body block before step if
                // step appears after the body in source, otherwise after the header.
                let body_anchor = condition
                    .as_ref()
                    .map(|c| c.span.end)
                    .or_else(|| init.as_ref().map(|i| i.span.end))
                    .unwrap_or(stmt.span.start);
                let body_scope = self.block_after(body_anchor, stmt.span.start.max(scope_end));
                if let Some((open, close, _, _)) = body_scope {
                    let _ = anchor;
                    self.push_scope(open, close);
                    self.walk_stmts(body);
                    self.pop_scope();
                } else {
                    self.walk_stmts(body);
                }
                if let Some(step) = step {
                    self.walk_stmt(step);
                }
                self.pop_scope();
            }
            StmtKind::Loop(body)
            | StmtKind::Block(body)
            | StmtKind::Scope(body)
            | StmtKind::Defer(body) => {
                self.walk_body(body, stmt.span.start, stmt.span.end, None);
            }
            StmtKind::Match { value, arms } => {
                let value_ty = self.walk_expr(value, None);
                for arm in arms {
                    let colon = self
                        .tokens
                        .iter()
                        .position(|t| {
                            t.is(":") && t.start >= arm.span.start && t.end <= arm.span.end
                        })
                        .map(|i| self.tokens[i].start)
                        .unwrap_or(arm.span.start);
                    self.push_scope(colon + 1, arm.span.end);
                    let mut cursor = arm.span.start;
                    self.walk_pattern(&arm.pattern, arm.span, &value_ty, &mut cursor);
                    self.walk_stmts(&arm.body);
                    self.pop_scope();
                }
            }
            StmtKind::Break | StmtKind::Continue => {}
        }
    }

    fn let_name_span(
        &self,
        stmt_start: usize,
        value_start: usize,
        name: &str,
    ) -> Option<(usize, usize)> {
        let keyword_idx = self.tokens.iter().position(|t| {
            (t.is("var") || t.is("const")) && t.start >= stmt_start && t.start < value_start
        })?;
        self.tokens[keyword_idx + 1..]
            .iter()
            .find(|t| t.kind == TokKind::Ident && t.text == name && t.end <= value_start)
            .map(|t| (t.start, t.end))
    }

    fn for_binding_span(&self, stmt_start: usize, name: &str) -> Option<(usize, usize)> {
        let idx = self
            .tokens
            .iter()
            .position(|t| t.is("for") && t.start >= stmt_start)?;
        self.tokens[idx + 1..]
            .iter()
            .find(|t| t.kind == TokKind::Ident && t.text == name)
            .map(|t| (t.start, t.end))
    }

    fn walk_pattern(
        &mut self,
        pattern: &Pattern,
        arm: Span,
        value_ty: &TypeInfo,
        cursor: &mut usize,
    ) {
        match pattern {
            Pattern::Wildcard | Pattern::Int(_) | Pattern::Bool(_) | Pattern::String(_) => {}
            Pattern::Binding(name) => {
                let token = self.tokens.iter().find(|t| {
                    t.kind == TokKind::Ident
                        && t.text == name
                        && t.start >= *cursor
                        && t.end <= arm.end
                });
                let (ns, ne) = token
                    .map(|t| (t.start, t.end))
                    .unwrap_or((*cursor, *cursor));
                if let Some(t) = token {
                    *cursor = t.end;
                }
                let ty = value_ty.clone();
                let detail = format!("{name}: {}", ty.display());
                self.add_local(
                    name,
                    SymKind::Local,
                    Some(ty),
                    detail,
                    (ns > ne).then_some((ns, ne)).or(Some((ns, ne))),
                    ns,
                    true,
                );
            }
            Pattern::Variant(path, payload) => {
                let enum_name = path.first().cloned().unwrap_or_default();
                let variant_name = path.last().cloned().unwrap_or_default();
                let first = self.tokens.iter().find(|t| {
                    t.kind == TokKind::Ident
                        && t.text == enum_name
                        && t.start >= *cursor
                        && t.end <= arm.end
                });
                if let Some(t) = first {
                    *cursor = t.end;
                    let ts = (t.start, t.end);
                    if let Some(sym) = self.top.get(&enum_name).copied() {
                        self.record(ts.0, ts.1, sym, false);
                    } else if let Some(sym) = self.imports.get(&enum_name).copied() {
                        self.record(ts.0, ts.1, sym, false);
                    }
                }
                if path.len() > 1 {
                    if let Some(t) = self.tokens.iter().find(|t| {
                        t.kind == TokKind::Ident
                            && t.text == variant_name
                            && t.start >= *cursor
                            && t.end <= arm.end
                    }) {
                        *cursor = t.end;
                        if let Some(variants) = self.enum_variants.get(&enum_name) {
                            if let Some(&vid) = variants
                                .iter()
                                .find(|&&id| self.symbols[id].name == variant_name)
                            {
                                self.record(t.start, t.end, vid, false);
                            }
                        }
                    }
                }
                let mut payload_types = Vec::new();
                if let Some(variants) = self.enum_variants.get(&enum_name) {
                    if let Some(&vid) = variants
                        .iter()
                        .find(|&&id| self.symbols[id].name == variant_name)
                    {
                        if let Some(TypeInfo::Function(params, _, _)) = &self.symbols[vid].ty {
                            payload_types = params.clone();
                        }
                    }
                }
                for (index, sub) in payload.iter().enumerate() {
                    let ty = payload_types
                        .get(index)
                        .cloned()
                        .unwrap_or(TypeInfo::Unknown);
                    self.walk_pattern(sub, arm, &ty, cursor);
                }
            }
        }
    }

    fn walk_expr(&mut self, expr: &Expr, expected: Option<&TypeInfo>) -> TypeInfo {
        let checked = self
            .checked
            .and_then(|semantics| semantics.expressions.get(&expr.id))
            .map(|checked| type_from_ast(&checked.ty));
        let inferred = self.walk_expr_inner(expr, expected.or(checked.as_ref()));
        checked.unwrap_or(inferred)
    }
    fn walk_expr_inner(&mut self, expr: &Expr, expected: Option<&TypeInfo>) -> TypeInfo {
        match &expr.kind {
            ExprKind::Int(_) => TypeInfo::named("int"),
            ExprKind::UInt(_) => TypeInfo::named("uint64"),
            ExprKind::Float(_) => TypeInfo::named("float"),
            ExprKind::Bool(_) => TypeInfo::named("bool"),
            ExprKind::String(_) => TypeInfo::named("string"),
            ExprKind::Char(_) => TypeInfo::named("char"),
            ExprKind::Unit => TypeInfo::Named("unit".into(), vec![]),
            ExprKind::Null => expected
                .map(|t| TypeInfo::Nullable(Box::new(t.clone())))
                .unwrap_or(TypeInfo::Unknown),
            ExprKind::Path(path) => self.resolve_path_expr(expr.span, path),
            ExprKind::Vec(values) | ExprKind::Array(values) => {
                let mut element = TypeInfo::Unknown;
                for value in values {
                    let ty = self.walk_expr(value, None);
                    if matches!(element, TypeInfo::Unknown) {
                        element = ty;
                    }
                }
                if matches!(expr.kind, ExprKind::Array(_)) {
                    TypeInfo::Named("Array".into(), vec![element])
                } else {
                    TypeInfo::Named("List".into(), vec![element])
                }
            }
            ExprKind::Struct { name, fields } => {
                let type_name = name.last().cloned().unwrap_or_default();
                self.record_type_path(name, expr.span);
                let mut cursor = expr.span.start;
                for (field_name, value) in fields {
                    if let Some((fs, fe)) =
                        self.find_constructor_field_span(expr.span, field_name, &mut cursor)
                    {
                        if let Some(&fid) = self.find_member(&type_name, field_name, SymKind::Field)
                        {
                            self.record(fs, fe, fid, false);
                        }
                    }
                    let field_ty = self
                        .find_member(&type_name, field_name, SymKind::Field)
                        .and_then(|id| self.symbols[*id].ty.clone());
                    self.walk_expr(value, field_ty.as_ref());
                }
                TypeInfo::named(&type_name)
            }
            ExprKind::Unary { expr: inner, .. } => self.walk_expr(inner, expected),
            ExprKind::Binary { op, left, right } => {
                let left_ty = self.walk_expr(left, None);
                let right_ty = self.walk_expr(right, None);
                use BinaryOp::*;
                match op {
                    Eq | Ne | Lt | Le | Gt | Ge | And | Or => TypeInfo::named("bool"),
                    _ => {
                        if matches!(left_ty, TypeInfo::Unknown) {
                            right_ty
                        } else {
                            left_ty
                        }
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => self.walk_call(expr, callee, args),
            ExprKind::Field { base, name } | ExprKind::SafeField { base, name } => {
                let safe = matches!(expr.kind, ExprKind::SafeField { .. });
                self.walk_field_expr(expr, base, name, safe)
            }
            ExprKind::Index { base, index } => {
                let base_ty = self.walk_expr(base, None);
                let is_range = matches!(index.kind, ExprKind::Range { .. });
                let _ = self.walk_expr(index, None);
                if let Some(elem) = base_ty.element() {
                    if is_range {
                        TypeInfo::Named("View".into(), vec![elem])
                    } else {
                        elem
                    }
                } else if let TypeInfo::Named(n, _) = &base_ty {
                    if n == "string" && !is_range {
                        TypeInfo::named("char")
                    } else {
                        TypeInfo::Unknown
                    }
                } else {
                    TypeInfo::Unknown
                }
            }
            ExprKind::Range { start, end, .. } => {
                if let Some(start) = start {
                    self.walk_expr(start, None);
                }
                if let Some(end) = end {
                    self.walk_expr(end, None);
                }
                TypeInfo::Unknown
            }
            ExprKind::Try(inner) => self.walk_expr(inner, expected),
            ExprKind::Coalesce { left, right } => {
                let left_ty = self.walk_expr(left, None);
                let right_ty = self.walk_expr(right, None);
                match left_ty {
                    TypeInfo::Nullable(inner) => {
                        if matches!(*inner, TypeInfo::Unknown) {
                            right_ty
                        } else {
                            *inner
                        }
                    }
                    TypeInfo::Unknown => right_ty,
                    other => other,
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                self.walk_expr(inner, None);
                type_from_ast(ty)
            }
            ExprKind::Closure {
                params,
                return_type,
                throws,
                body,
            } => self.walk_closure(expr.span, params, return_type, *throws, body, expected),
            ExprKind::Spawn(body) => {
                self.push_scope(expr.span.start, expr.span.end);
                self.return_stack.push(Vec::new());
                self.walk_stmts(body);
                let returns = self.return_stack.pop().unwrap_or_default();
                self.pop_scope();
                let ret = returns
                    .into_iter()
                    .find(|t| !matches!(t, TypeInfo::Unknown))
                    .unwrap_or(TypeInfo::Unknown);
                TypeInfo::Named("Task".into(), vec![ret])
            }
        }
    }

    fn resolve_path_expr(&mut self, span: Span, path: &[String]) -> TypeInfo {
        if path.len() != 1 {
            return TypeInfo::Unknown;
        }
        let name = &path[0];
        let token = self
            .tokens
            .iter()
            .find(|t| {
                (t.kind == TokKind::Ident || t.kind == TokKind::Keyword)
                    && t.text == name
                    && t.start >= span.start
                    && t.end <= span.end
            })
            .map(|t| (t.start, t.end))
            .unwrap_or((span.start, span.end));
        if name == "this" {
            if let Some(id) = self.lookup_local("this", token.0) {
                self.record(token.0, token.1, id, false);
                return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
            }
            return TypeInfo::Unknown;
        }
        if let Some(id) = self.lookup_local(name, token.0) {
            self.record(token.0, token.1, id, false);
            return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
        }
        if let Some(id) = self.top.get(name).copied() {
            let kind = self.symbols[id].kind;
            if matches!(kind, SymKind::Struct | SymKind::Enum | SymKind::Interface) {
                self.record(token.0, token.1, id, false);
                return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
            }
            self.record(token.0, token.1, id, false);
            return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
        }
        if let Some(id) = self.imports.get(name).copied() {
            self.record(token.0, token.1, id, false);
            return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
        }
        if is_builtin_type(name) {
            return TypeInfo::named(name);
        }
        if let Some(export) = std_root_exports().into_iter().find(|e| e.name == name) {
            let id = self.std_symbol(export, token.0, token.1);
            self.record(token.0, token.1, id, false);
            return self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
        }
        TypeInfo::Unknown
    }

    fn record_type_path(&mut self, path: &[String], span: Span) {
        let mut cursor = span.start;
        for (index, segment) in path.iter().enumerate() {
            if let Some(token) = self.tokens.iter().find(|t| {
                t.kind == TokKind::Ident
                    && t.text == segment.as_str()
                    && t.start >= cursor
                    && t.end <= span.end
            }) {
                cursor = token.end;
                let target = if index == 0 {
                    self.top
                        .get(segment)
                        .copied()
                        .or_else(|| self.imports.get(segment).copied())
                } else {
                    // Look for enum variants when the previous segment named an enum.
                    let prev = &path[index - 1];
                    let enum_name = if index == 1 {
                        prev.clone()
                    } else {
                        path[0..=index - 1].join(".")
                    };
                    let enum_key = enum_name.rsplit('.').next().unwrap_or(&enum_name);
                    self.top.get(enum_key).copied().and_then(|_| {
                        self.enum_variants.get(enum_key).and_then(|ids| {
                            ids.iter()
                                .copied()
                                .find(|id| self.symbols[*id].name == *segment)
                        })
                    })
                };
                if let Some(id) = target {
                    self.record(token.start, token.end, id, false);
                }
            }
        }
    }

    fn find_constructor_field_span(
        &self,
        span: Span,
        name: &str,
        cursor: &mut usize,
    ) -> Option<(usize, usize)> {
        for (index, token) in self.tokens.iter().enumerate() {
            if token.kind == TokKind::Ident
                && token.text == name
                && token.start >= *cursor
                && token.end <= span.end
                && self.tokens.get(index + 1).is_some_and(|t| t.is(":"))
            {
                *cursor = token.end;
                return Some((token.start, token.end));
            }
        }
        None
    }

    fn find_member(&self, owner: &str, name: &str, kind: SymKind) -> Option<&usize> {
        let table = if kind == SymKind::Field || kind == SymKind::Method {
            self.struct_members
                .get(owner)
                .or_else(|| self.interface_members.get(owner))
        } else {
            self.enum_variants.get(owner)
        }?;
        table
            .iter()
            .find(|&&id| self.symbols[id].name == name)
            .or_else(|| {
                // Also check interface methods for concrete struct types implementing them? skip.
                None
            })
    }

    fn resolve_member_access(
        &mut self,
        receiver: &TypeInfo,
        name: &str,
        span: (usize, usize),
        safe: bool,
    ) -> TypeInfo {
        let base = receiver.non_nullable();
        let mut result = TypeInfo::Unknown;
        if let TypeInfo::Named(type_name, args) = &base {
            if let Some(&id) = self.find_member(type_name, name, SymKind::Field) {
                self.record(span.0, span.1, id, false);
                result = self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
            } else if let Some(&id) = self.find_member(type_name, name, SymKind::Method) {
                self.record(span.0, span.1, id, false);
                result = self.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
            } else if let Some(method) = builtin_methods(type_name)
                .into_iter()
                .find(|m| m.name == name)
            {
                let (ty, _) = builtin_method_signature(type_name, args, method);
                let id = self.builtin_method_symbol(type_name, method, ty.clone(), span.0, span.1);
                self.record(span.0, span.1, id, false);
                result = ty;
            }
        }
        if safe {
            match result {
                TypeInfo::Nullable(_) | TypeInfo::Unknown => result,
                other => TypeInfo::Nullable(Box::new(other)),
            }
        } else {
            result
        }
    }

    fn field_chain_parts(&self, expr: &Expr) -> Option<Vec<(String, (usize, usize))>> {
        let mut parts = Vec::new();
        self.collect_field_chain(expr, &mut parts)?;
        parts.reverse();
        Some(parts)
    }

    fn collect_field_chain(
        &self,
        expr: &Expr,
        out: &mut Vec<(String, (usize, usize))>,
    ) -> Option<()> {
        match &expr.kind {
            ExprKind::Field { base, name } | ExprKind::SafeField { base, name } => {
                self.collect_field_chain(base, out)?;
                let token = self
                    .tokens
                    .iter()
                    .rev()
                    .find(|t| {
                        t.kind == TokKind::Ident
                            && t.text == name.as_str()
                            && t.start >= base.span.end.saturating_sub(1)
                            && t.end <= expr.span.end
                    })
                    .or_else(|| {
                        self.tokens.iter().rev().find(|t| {
                            t.kind == TokKind::Ident
                                && t.text == name.as_str()
                                && t.end <= expr.span.end
                        })
                    })?;
                out.push((name.clone(), (token.start, token.end)));
                Some(())
            }
            ExprKind::Path(path) if path.len() == 1 => {
                let token = self
                    .tokens
                    .iter()
                    .find(|t| {
                        (t.kind == TokKind::Ident || t.kind == TokKind::Keyword)
                            && t.text == path[0].as_str()
                            && t.start >= expr.span.start
                            && t.end <= expr.span.end
                    })
                    .or_else(|| {
                        self.tokens.iter().find(|t| {
                            t.text == path[0].as_str()
                                && t.start >= expr.span.start
                                && t.end <= expr.span.end
                        })
                    })?;
                out.push((path[0].clone(), (token.start, token.end)));
                Some(())
            }
            _ => None,
        }
    }

    fn walk_field_expr(&mut self, expr: &Expr, base: &Expr, name: &str, safe: bool) -> TypeInfo {
        // Find the token for this field name.
        let name_span = self
            .tokens
            .iter()
            .rev()
            .find(|t| {
                t.kind == TokKind::Ident
                    && t.text == name
                    && t.end <= expr.span.end
                    && t.end > base.span.end.saturating_sub(1)
            })
            .map(|t| (t.start, t.end))
            .unwrap_or((expr.span.end.saturating_sub(name.len()), expr.span.end));
        if let Some(parts) = self.field_chain_parts(expr) {
            let first = &parts[0];
            let is_local = self.lookup_local(&first.0, first.1.0).is_some();
            if !is_local {
                if let Some(ty) = self.try_namespace_chain(&parts, false) {
                    return if safe {
                        match ty {
                            TypeInfo::Nullable(_) | TypeInfo::Unknown => ty,
                            other => TypeInfo::Nullable(Box::new(other)),
                        }
                    } else {
                        ty
                    };
                }
            }
        }
        let base_ty = self.walk_expr(base, None);
        if let Some(TypeInfo::Named(enum_name, _)) = self.chain_base_enum(base) {
            if let Some(variants) = self.enum_variants.get(&enum_name) {
                if let Some(&vid) = variants.iter().find(|&&id| self.symbols[id].name == name) {
                    self.record(name_span.0, name_span.1, vid, false);
                    return TypeInfo::named(&enum_name);
                }
            }
        }
        self.resolve_member_access(&base_ty, name, name_span, safe)
    }

    fn chain_base_enum(&self, base: &Expr) -> Option<TypeInfo> {
        if let ExprKind::Path(path) = &base.kind {
            if path.len() == 1 {
                if let Some(&id) = self.top.get(&path[0]) {
                    if self.symbols[id].kind == SymKind::Enum {
                        return Some(TypeInfo::named(&path[0]));
                    }
                }
                if let Some(&id) = self.imports.get(&path[0]) {
                    if let Some(TypeInfo::Named(name, _)) = &self.symbols[id].ty {
                        if let Some(&top_id) = self.top.get(name) {
                            if self.symbols[top_id].kind == SymKind::Enum {
                                return Some(TypeInfo::named(name));
                            }
                        }
                    }
                }
            }
        }
        None
    }

    fn try_namespace_chain(
        &mut self,
        parts: &[(String, (usize, usize))],
        _is_call: bool,
    ) -> Option<TypeInfo> {
        let first = &parts[0];
        let (first_name, first_span) = (&first.0, first.1);
        // Top-level enum: Enum.Variant
        if let Some(&id) = self.top.get(first_name) {
            if self.symbols[id].kind == SymKind::Enum {
                self.record(first_span.0, first_span.1, id, false);
                if parts.len() == 1 {
                    return Some(TypeInfo::named(first_name));
                }
                let variant_name = &parts[1].0;
                let variant_span = parts[1].1;
                if let Some(variants) = self.enum_variants.get(first_name) {
                    if let Some(&vid) = variants
                        .iter()
                        .find(|&&v| self.symbols[v].name == *variant_name)
                    {
                        self.record(variant_span.0, variant_span.1, vid, false);
                        return Some(TypeInfo::named(first_name));
                    }
                }
                return Some(TypeInfo::named(first_name));
            }
            if self.symbols[id].kind == SymKind::Struct
                || self.symbols[id].kind == SymKind::Interface
            {
                return None;
            }
        }
        if let Some(id) = self.imports.get(first_name).copied() {
            let target = self.import_targets.get(first_name).cloned();
            self.record(first_span.0, first_span.1, id, false);
            if parts.len() == 1 {
                return self.symbols[id].ty.clone();
            }
            return self.resolve_imported_member(first_name, target.as_ref(), &parts[1..]);
        }
        if first_name == "std" {
            // `std.io.println` style chain without a `use` alias.
            if parts.len() >= 3 {
                let module = &parts[1].0;
                if STD_MODULES.iter().any(|(m, _)| *m == module) {
                    if let Some(export) = std_module_exports(module)
                        .into_iter()
                        .find(|e| e.name == parts[2].0)
                    {
                        let sid = self.std_symbol(export, parts[2].1.0, parts[2].1.1);
                        self.record(parts[2].1.0, parts[2].1.1, sid, false);
                        return self.symbols[sid].ty.clone();
                    }
                }
            }
            return None;
        }
        None
    }

    fn resolve_imported_member(
        &mut self,
        alias: &str,
        target: Option<&ImportTarget>,
        rest: &[(String, (usize, usize))],
    ) -> Option<TypeInfo> {
        let _ = alias;
        let (member, span) = rest.first()?;
        match target {
            Some(ImportTarget::StdModule(module)) => {
                if let Some(export) = std_module_exports(module)
                    .into_iter()
                    .find(|e| e.name == member.as_str())
                {
                    let id = self.std_symbol(export, span.0, span.1);
                    self.record(span.0, span.1, id, false);
                    return self.symbols[id].ty.clone();
                }
                None
            }
            Some(ImportTarget::Declaration { file, name, sub }) => {
                let target_symbol = self
                    .symbols
                    .get(self.imports.get(alias).copied().unwrap_or(usize::MAX));
                let kind = target_symbol.map(|s| s.kind);
                let _ = kind;
                // If the alias names an enum (possibly from another module), resolve variants.
                let enum_name = self
                    .imports
                    .get(alias)
                    .map(|&id| self.symbols[id].ty.clone())
                    .flatten();
                let base = match enum_name {
                    Some(TypeInfo::Named(name, _)) => name,
                    _ => name.clone(),
                };
                let sub_name = Some(member.clone());
                let external = External::ModuleSymbol {
                    file: file.clone(),
                    name: name.clone(),
                    sub: sub_name.clone(),
                };
                let info = declaration_kind_from_file(file, name, Some(member));
                let (kind, detail, ty, ns, ne) = match info {
                    Some(found) => found,
                    None => (
                        SymKind::Variant,
                        format!("{member} (imported)"),
                        Some(TypeInfo::named(&base)),
                        0,
                        0,
                    ),
                };
                let id = self.add_symbol(SymbolInfo {
                    id: 0,
                    name: member.clone(),
                    kind,
                    semantic: semantic_for_kind(kind),
                    detail,
                    ty: ty.clone(),
                    external: Some(external),
                    owner: sub.clone(),
                    decl_start: ns,
                    decl_end: ne,
                    name_start: ns,
                    name_end: ne,
                    renameable: false,
                    readonly: true,
                    default_library: false,
                    std_export: None,
                });
                self.record(span.0, span.1, id, false);
                Some(ty.unwrap_or(TypeInfo::Unknown))
            }
            Some(ImportTarget::ModuleFile(file)) => {
                let info = declaration_kind_from_file(file, member, None);
                let (kind, detail, ty, ns, ne) = match info {
                    Some(found) => found,
                    None => (SymKind::Import, format!("{member} (imported)"), None, 0, 0),
                };
                let id = self.add_symbol(SymbolInfo {
                    id: 0,
                    name: member.clone(),
                    kind,
                    semantic: semantic_for_kind(kind),
                    detail,
                    ty: ty.clone(),
                    external: Some(External::ModuleSymbol {
                        file: file.clone(),
                        name: member.clone(),
                        sub: None,
                    }),
                    owner: None,
                    decl_start: ns,
                    decl_end: ne,
                    name_start: ns,
                    name_end: ne,
                    renameable: false,
                    readonly: true,
                    default_library: false,
                    std_export: None,
                });
                self.record(span.0, span.1, id, false);
                Some(ty.unwrap_or(TypeInfo::Unknown))
            }
            _ => None,
        }
    }

    fn walk_call(&mut self, _expr: &Expr, callee: &Expr, args: &[Argument]) -> TypeInfo {
        // Builtin scalar conversions: int32(x), char(x), ...
        if let ExprKind::Path(path) = &callee.kind {
            if path.len() == 1 {
                let name = &path[0];
                if is_primitive_type(name)
                    && self.lookup_local(name, callee.span.start).is_none()
                    && !self.top.contains_key(name)
                    && !self.imports.contains_key(name)
                {
                    for arg in args {
                        self.walk_expr(&arg.value, None);
                    }
                    return TypeInfo::named(name);
                }
                // Special generic builtins.
                if name == "weak"
                    && !self.top.contains_key(name)
                    && !self.imports.contains_key(name)
                    && self.lookup_local(name, callee.span.start).is_none()
                {
                    let token = self.tokens.iter().find(|t| {
                        t.kind == TokKind::Ident
                            && t.text == "weak"
                            && t.start >= callee.span.start
                            && t.end <= callee.span.end
                    });
                    if let Some(export) = std_root_exports().into_iter().find(|e| e.name == "weak")
                    {
                        let (ns, ne) = token
                            .map(|t| (t.start, t.end))
                            .unwrap_or((callee.span.start, callee.span.end));
                        let id = self.std_symbol(export, ns, ne);
                        self.record(ns, ne, id, false);
                    }
                    let arg_ty = args
                        .first()
                        .map(|a| self.walk_expr(&a.value, None))
                        .unwrap_or(TypeInfo::Unknown);
                    for arg in args.iter().skip(1) {
                        self.walk_expr(&arg.value, None);
                    }
                    return TypeInfo::Named("Weak".into(), vec![arg_ty]);
                }
            }
        }
        let callee_ty = self.walk_expr(callee, None);
        let param_types: Vec<TypeInfo> = match &callee_ty {
            TypeInfo::Function(params, _, _) => params.clone(),
            _ => vec![],
        };
        let mut arg_types = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            let hint = param_types.get(index);
            let ty = self.walk_expr(&arg.value, hint);
            arg_types.push(ty);
        }
        // Refine dynamic return types based on the callee symbol.
        let std_export = self.callee_std_export(callee);
        if let Some(export) = std_export {
            return std_return_type(export, &arg_types);
        }
        if let Some(export_name) = self.callee_root_builtin_name(callee) {
            if matches!(export_name.as_str(), "abs" | "min" | "max") {
                return arg_types.first().cloned().unwrap_or(TypeInfo::Unknown);
            }
        }
        match callee_ty {
            TypeInfo::Function(_, ret, _) => *ret,
            TypeInfo::Named(name, _) if is_builtin_type(&name) => TypeInfo::Named(name, vec![]),
            _ => TypeInfo::Unknown,
        }
    }

    fn callee_std_export(&mut self, callee: &Expr) -> Option<&'static StdExport> {
        // Resolve the callee symbol without recording duplicates.
        match &callee.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                let name = &path[0];
                if let Some(&id) = self.imports.get(name) {
                    if let Some(export) = self.symbols[id].std_export {
                        return Some(export);
                    }
                }
                if self.top.contains_key(name)
                    || self.lookup_local(name, callee.span.start).is_some()
                {
                    return None;
                }
                std_root_exports()
                    .into_iter()
                    .find(|e| e.name == name.as_str())
            }
            ExprKind::Field { .. } => {
                let parts = self.field_chain_parts(callee)?;
                if parts.len() == 2 {
                    if let Some(ImportTarget::StdModule(module)) =
                        self.import_targets.get(&parts[0].0)
                    {
                        return std_module_exports(module)
                            .into_iter()
                            .find(|e| e.name == parts[1].0);
                    }
                } else if parts.len() == 3 && parts[0].0 == "std" {
                    return std_module_exports(&parts[1].0)
                        .into_iter()
                        .find(|e| e.name == parts[2].0);
                }
                None
            }
            _ => None,
        }
    }

    fn callee_root_builtin_name(&self, callee: &Expr) -> Option<String> {
        match &callee.kind {
            ExprKind::Path(path) if path.len() == 1 => Some(path[0].clone()),
            ExprKind::Field { .. } => {
                let parts = self.field_chain_parts(callee)?;
                Some(parts.last()?.0.clone())
            }
            _ => None,
        }
    }

    fn walk_closure(
        &mut self,
        span: Span,
        params: &[Parameter],
        return_type: &Type,
        throws: bool,
        body: &[Stmt],
        expected: Option<&TypeInfo>,
    ) -> TypeInfo {
        let hint = expected.cloned();
        let (hint_params, hint_ret) = match &hint {
            Some(TypeInfo::Function(params, ret, _)) => (params.clone(), Some((**ret).clone())),
            _ => (vec![], None),
        };
        let anchor = params.last().map(|p| p.span.end).unwrap_or(span.start);
        let Some((_, block_end, _, _)) = self.block_after(anchor, span.end) else {
            return TypeInfo::Unknown;
        };
        self.push_scope(span.start, block_end);
        let mut param_types = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let ty = match &param.ty {
                Type::Infer => hint_params.get(index).cloned().unwrap_or(TypeInfo::Unknown),
                other => type_from_ast(other),
            };
            param_types.push(ty.clone());
            let name_span = self.find_param_span(param);
            let detail = format!(
                "{}param {}: {}",
                if param.mutable { "ref " } else { "" },
                param.name,
                ty.display()
            );
            self.add_local(
                &param.name,
                SymKind::Param,
                Some(ty),
                detail,
                name_span,
                param.span.start,
                false,
            );
            if let Some((pns, pne)) = name_span {
                let mut cursor = pne;
                self.record_type_in_region(&param.ty, pns, param.span.end, &mut cursor);
            }
        }
        let declared_ret = match return_type {
            Type::Infer => None,
            other => Some(type_from_ast(other)),
        };
        self.closure_hint.push(hint_ret.clone());
        self.return_stack.push(Vec::new());
        self.walk_stmts(body);
        let returns = self.return_stack.pop().unwrap_or_default();
        self.closure_hint.pop();
        self.pop_scope();
        let ret = declared_ret
            .or_else(|| {
                returns
                    .into_iter()
                    .find(|t| !matches!(t, TypeInfo::Unknown))
            })
            .unwrap_or_else(|| hint_ret.unwrap_or(TypeInfo::Unknown));
        TypeInfo::Function(param_types, Box::new(ret), throws)
    }
}

pub(crate) fn builtin_method_signature(
    type_name: &str,
    args: &[TypeInfo],
    method: &'static BuiltinMethod,
) -> (TypeInfo, String) {
    let receiver = TypeInfo::Named(type_name.into(), args.to_vec());
    let elem = args.first().cloned().unwrap_or(TypeInfo::Unknown);
    let ret = match method.name {
        "len" => TypeInfo::named("int"),
        "push" => TypeInfo::Named("unit".into(), vec![]),
        "pop" => TypeInfo::Nullable(Box::new(elem.clone())),
        "get" if type_name == "string" => TypeInfo::Nullable(Box::new(TypeInfo::named("char"))),
        "get" => TypeInfo::Nullable(Box::new(elem.clone())),
        "clone" => receiver.clone(),
        "map" => TypeInfo::Named("List".into(), vec![TypeInfo::Unknown]),
        "filter" => TypeInfo::Named("List".into(), vec![elem.clone()]),
        "wait" => elem.clone(),
        "message" => TypeInfo::named("string"),
        _ => TypeInfo::Unknown,
    };
    let params = match method.name {
        "len" | "pop" | "clone" | "wait" | "message" => vec![],
        "push" => vec![elem.clone()],
        "get" => vec![TypeInfo::named("int")],
        "map" => vec![TypeInfo::Function(
            vec![elem.clone()],
            Box::new(TypeInfo::Unknown),
            true,
        )],
        "filter" => vec![TypeInfo::Function(
            vec![elem.clone()],
            Box::new(TypeInfo::named("bool")),
            true,
        )],
        _ => vec![],
    };
    let signature = TypeInfo::Function(params, Box::new(ret), false);
    let detail = match method.name {
        "push" => format!("push(value {})", elem.display()),
        "get" => format!(
            "get(index int) {}?",
            if type_name == "string" {
                "char".into()
            } else {
                elem.display()
            }
        ),
        "pop" => format!("pop() {}?", elem.display()),
        "map" => format!("map(f func({}) U) List[U]", elem.display()),
        "filter" => format!(
            "filter(f func({}) bool) List[{}]",
            elem.display(),
            elem.display()
        ),
        _ => method.signature.to_string(),
    };
    (signature, detail)
}

fn std_export_type(export: &StdExport) -> TypeInfo {
    let ret = match (export.module, export.name) {
        (Some("io"), _) | (None, "assert") | (None, "assert_eq") => {
            TypeInfo::Named("unit".into(), vec![])
        }
        (Some("math"), "abs" | "min" | "max") => TypeInfo::Unknown,
        (Some("math"), "isFinite" | "isNaN") => TypeInfo::named("bool"),
        (Some("math"), _) => TypeInfo::named("float64"),
        (Some("string"), "contains" | "startsWith" | "endsWith") => TypeInfo::named("bool"),
        (Some("string"), "indexOf" | "lastIndexOf") => TypeInfo::named("int"),
        (Some("string"), "split") => {
            TypeInfo::Named("List".into(), vec![TypeInfo::named("string")])
        }
        (Some("string"), "chars") => TypeInfo::Named("List".into(), vec![TypeInfo::named("char")]),
        (Some("string"), _) => TypeInfo::named("string"),
        (Some("fs" | "resource"), _) => TypeInfo::named("string"),
        (None, "Error") => TypeInfo::named("Error"),
        (None, "weak") => TypeInfo::Unknown,
        _ => TypeInfo::Unknown,
    };
    let params = match (export.module, export.name) {
        (Some("io"), _) | (None, "panic") => vec![TypeInfo::Unknown],
        (None, "assert") => vec![TypeInfo::named("bool")],
        (None, "assert_eq") => vec![TypeInfo::Unknown, TypeInfo::Unknown],
        (Some("math"), "min" | "max" | "pow" | "atan2") => {
            vec![TypeInfo::Unknown, TypeInfo::Unknown]
        }
        (
            Some("string"),
            "contains" | "startsWith" | "endsWith" | "indexOf" | "lastIndexOf" | "split" | "join",
        ) => {
            vec![TypeInfo::named("string"), TypeInfo::named("string")]
        }
        (Some("string"), "replace") => vec![
            TypeInfo::named("string"),
            TypeInfo::named("string"),
            TypeInfo::named("string"),
        ],
        _ => vec![TypeInfo::Unknown],
    };
    TypeInfo::Function(params, Box::new(ret), matches!(export.name, "readText"))
}

fn std_return_type(export: &StdExport, args: &[TypeInfo]) -> TypeInfo {
    match (export.module, export.name) {
        (Some("math"), "abs" | "min" | "max") => args.first().cloned().unwrap_or(TypeInfo::Unknown),
        (Some("io"), _) | (None, "assert" | "assert_eq" | "panic") => {
            TypeInfo::Named("unit".into(), vec![])
        }
        (Some("math"), "isFinite" | "isNaN") => TypeInfo::named("bool"),
        (Some("math"), _) => TypeInfo::named("float64"),
        (Some("string"), "contains" | "startsWith" | "endsWith") => TypeInfo::named("bool"),
        (Some("string"), "indexOf" | "lastIndexOf") => TypeInfo::named("int"),
        (Some("string"), "split") => {
            TypeInfo::Named("List".into(), vec![TypeInfo::named("string")])
        }
        (Some("string"), "chars") => TypeInfo::Named("List".into(), vec![TypeInfo::named("char")]),
        (Some("string"), _) => TypeInfo::named("string"),
        (Some("fs" | "resource"), _) => TypeInfo::named("string"),
        (None, "Error") => TypeInfo::named("Error"),
        (None, "weak") => TypeInfo::Named(
            "Weak".into(),
            vec![args.first().cloned().unwrap_or(TypeInfo::Unknown)],
        ),
        _ => TypeInfo::Unknown,
    }
}

fn semantic_for_kind(kind: SymKind) -> &'static str {
    match kind {
        SymKind::Import => "namespace",
        other => other.semantic_token(),
    }
}

pub(crate) fn format_generics(generics: &[GenericParam]) -> String {
    if generics.is_empty() {
        return String::new();
    }
    format!(
        "[{}]",
        generics
            .iter()
            .map(|g| g.name.clone())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

pub(crate) fn format_function(f: &Function, owner: Option<&str>) -> String {
    let mut out = String::new();
    if f.public {
        out.push_str("export ");
    }
    out.push_str("func ");
    if let Some(owner) = owner {
        out.push_str(owner);
        out.push('.');
    }
    out.push_str(&f.name);
    out.push_str(&format_generics(&f.generics));
    let params = f
        .params
        .iter()
        .filter(|p| !(p.name == "this" && p.span.start == p.span.end))
        .map(|p| {
            format!(
                "{}{} {}",
                if p.mutable { "ref " } else { "" },
                p.name,
                format_type(&p.ty)
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    out.push('(');
    out.push_str(&params);
    out.push(')');
    let ret = format_type(&f.return_type);
    if !ret.is_empty() {
        out.push(' ');
        out.push_str(&ret);
    }
    if f.throws {
        out.push_str(" throws");
    }
    out
}

fn function_type(f: &Function, owner: Option<&str>) -> TypeInfo {
    let params = f
        .params
        .iter()
        .filter(|p| !(p.name == "this" && p.span.start == p.span.end))
        .map(|p| type_from_ast(&p.ty))
        .collect();
    let ret = match owner {
        Some(_) => type_from_ast(&f.return_type),
        None => type_from_ast(&f.return_type),
    };
    TypeInfo::Function(params, Box::new(ret), f.throws)
}

pub(crate) fn format_variant(enum_name: &str, variant: &Variant) -> String {
    if variant.payload.is_empty() {
        format!("{enum_name}.{}", variant.name)
    } else {
        format!(
            "{enum_name}.{}({})",
            variant.name,
            variant
                .payload
                .iter()
                .map(format_type)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

fn find_decl_name(tokens: &[RawToken<'_>], span: Span, name: &str) -> Option<(usize, usize)> {
    // For func declarations skip the keyword first.
    let after_func = tokens
        .iter()
        .position(|t| t.is("func") && t.start >= span.start && t.end <= span.end);
    if let Some(index) = after_func {
        for token in &tokens[index + 1..] {
            if token.end > span.end {
                break;
            }
            if token.kind == TokKind::Ident && token.text == name {
                return Some((token.start, token.end));
            }
        }
    }
    tokens
        .iter()
        .filter(|t| {
            t.kind == TokKind::Ident && t.text == name && t.start >= span.start && t.end <= span.end
        })
        .min_by_key(|t| t.start)
        .map(|t| (t.start, t.end))
}

struct AnalysisParts {
    outline: Vec<OutlineNode>,
    symbols: Vec<SymbolInfo>,
    occurrences: Vec<Occurrence>,
    scopes: Vec<ScopeInfo>,
    top: HashMap<String, usize>,
    struct_members: HashMap<String, Vec<usize>>,
    interface_members: HashMap<String, Vec<usize>>,
    enum_variants: HashMap<String, Vec<usize>>,
    imports: HashMap<String, usize>,
    import_targets: HashMap<String, ImportTarget>,
}
fn analysis_parts(analyzer: Analyzer<'_, '_>, outline: Vec<OutlineNode>) -> AnalysisParts {
    AnalysisParts {
        outline,
        symbols: analyzer.symbols,
        occurrences: analyzer.occurrences,
        scopes: analyzer.scopes,
        top: analyzer.top,
        struct_members: analyzer.struct_members,
        interface_members: analyzer.interface_members,
        enum_variants: analyzer.enum_variants,
        imports: analyzer.imports,
        import_targets: analyzer.import_targets,
    }
}

pub fn analyze(text: &str, path: &Path, uri: &str) -> DocumentModel {
    let project = ProjectContext::discover(path);
    let mut checked_program: Option<crate::hir::CheckedProgram> = None;
    let mut raw_program: Option<Program> = None;
    match parser::parse(text) {
        Ok(program) => match crate::check::checked(program) {
            Ok(checked) => checked_program = Some(checked),
            Err(_) => {
                if let Ok(program) = parser::parse(text) {
                    raw_program = Some(program);
                }
            }
        },
        Err(_) => {}
    }
    let parts = if let Some(checked) = checked_program.as_ref() {
        let mut analyzer = Analyzer::new(text, &project);
        analyzer.checked = Some(checked.semantics());
        analyzer.run(checked.program());
        let outline = build_outline(text, checked.program(), &analyzer);
        analysis_parts(analyzer, outline)
    } else if let Some(program) = raw_program.as_ref() {
        let mut analyzer = Analyzer::new(text, &project);
        analyzer.run(program);
        let outline = build_outline(text, program, &analyzer);
        analysis_parts(analyzer, outline)
    } else {
        let analyzer = Analyzer::new(text, &project);
        analysis_parts(analyzer, Vec::new())
    };
    let ast = if let Some(checked) = checked_program {
        Some(checked.into_program())
    } else {
        raw_program
    };
    DocumentModel {
        ast,
        symbols: parts.symbols,
        occurrences: parts.occurrences,
        scopes: parts.scopes,
        top: parts.top,
        struct_members: parts.struct_members,
        interface_members: parts.interface_members,
        enum_variants: parts.enum_variants,
        imports: parts.imports,
        import_targets: parts.import_targets,
        outline: parts.outline,
        project,
        text: text.to_string(),
        path: path.to_path_buf(),
        uri: uri.to_string(),
    }
}

fn build_outline(text: &str, program: &Program, analyzer: &Analyzer<'_, '_>) -> Vec<OutlineNode> {
    let index = LineIndex::new(text);
    let _ = index;
    let tokens = &analyzer.tokens;
    let mut out = Vec::new();
    for item in &program.items {
        match item {
            Item::Function(f) => {
                if !is_source_range(text, f.span.start, f.span.end) {
                    continue;
                }
                let (ns, ne) = analyzer.decl_name_span(f.span, &f.name);
                out.push(OutlineNode {
                    name: f.name.clone(),
                    detail: format_function(f, None),
                    kind: SymKind::Function,
                    start: f.span.start,
                    end: f.span.end,
                    name_start: ns,
                    name_end: ne,
                    children: vec![],
                });
            }
            Item::Struct(s) => {
                if !is_source_range(text, s.span.start, s.span.end) {
                    continue;
                }
                let (ns, ne) =
                    find_decl_name(tokens, s.span, &s.name).unwrap_or((s.span.start, s.span.start));
                let mut children = Vec::new();
                for field in &s.fields {
                    if !is_source_range(text, field.span.start, field.span.end) {
                        continue;
                    }
                    let (fns, fne) = find_decl_name(tokens, field.span, &field.name)
                        .unwrap_or((field.span.start, field.span.start));
                    children.push(OutlineNode {
                        name: field.name.clone(),
                        detail: format!("{}: {}", field.name, format_type(&field.ty)),
                        kind: SymKind::Field,
                        start: field.span.start,
                        end: field.span.end,
                        name_start: fns,
                        name_end: fne,
                        children: vec![],
                    });
                }
                if let Some(members) = analyzer.struct_members.get(&s.name) {
                    for &id in members {
                        let symbol = &analyzer.symbols[id];
                        if symbol.kind == SymKind::Method
                            && is_source_range(text, symbol.decl_start, symbol.decl_end)
                        {
                            children.push(OutlineNode {
                                name: symbol.name.clone(),
                                detail: symbol.detail.clone(),
                                kind: symbol.kind,
                                start: symbol.decl_start,
                                end: symbol.decl_end,
                                name_start: symbol.name_start,
                                name_end: symbol.name_end,
                                children: vec![],
                            });
                        }
                    }
                }
                children.sort_by_key(|child| child.start);
                out.push(OutlineNode {
                    name: s.name.clone(),
                    detail: format!("struct {}{}", s.name, format_generics(&s.generics)),
                    kind: SymKind::Struct,
                    start: s.span.start,
                    end: s.span.end,
                    name_start: ns,
                    name_end: ne,
                    children,
                });
            }
            Item::Enum(e) => {
                if !is_source_range(text, e.span.start, e.span.end) {
                    continue;
                }
                let (ns, ne) =
                    find_decl_name(tokens, e.span, &e.name).unwrap_or((e.span.start, e.span.start));
                let mut children = Vec::new();
                for variant in &e.variants {
                    if !is_source_range(text, variant.span.start, variant.span.end) {
                        continue;
                    }
                    let (vns, vne) = find_decl_name(tokens, variant.span, &variant.name)
                        .unwrap_or((variant.span.start, variant.span.start));
                    children.push(OutlineNode {
                        name: variant.name.clone(),
                        detail: format_variant(&e.name, variant),
                        kind: SymKind::Variant,
                        start: variant.span.start,
                        end: variant.span.end,
                        name_start: vns,
                        name_end: vne,
                        children: vec![],
                    });
                }
                out.push(OutlineNode {
                    name: e.name.clone(),
                    detail: format!("enum {}{}", e.name, format_generics(&e.generics)),
                    kind: SymKind::Enum,
                    start: e.span.start,
                    end: e.span.end,
                    name_start: ns,
                    name_end: ne,
                    children,
                });
            }
            Item::Interface(i) => {
                if !is_source_range(text, i.span.start, i.span.end) {
                    continue;
                }
                let (ns, ne) =
                    find_decl_name(tokens, i.span, &i.name).unwrap_or((i.span.start, i.span.start));
                let mut children = Vec::new();
                for method in &i.methods {
                    if !is_source_range(text, method.span.start, method.span.end) {
                        continue;
                    }
                    let (mns, mne) = find_decl_name(tokens, method.span, &method.name)
                        .unwrap_or((method.span.start, method.span.start));
                    children.push(OutlineNode {
                        name: method.name.clone(),
                        detail: format_function(method, Some(&i.name)),
                        kind: SymKind::Method,
                        start: method.span.start,
                        end: method.span.end,
                        name_start: mns,
                        name_end: mne,
                        children: vec![],
                    });
                }
                out.push(OutlineNode {
                    name: i.name.clone(),
                    detail: format!("interface {}{}", i.name, format_generics(&i.generics)),
                    kind: SymKind::Interface,
                    start: i.span.start,
                    end: i.span.end,
                    name_start: ns,
                    name_end: ne,
                    children,
                });
            }
            Item::Use(u) => {
                if !is_source_range(text, u.span.start, u.span.end) {
                    continue;
                }
                if let Some(alias) = use_alias(u) {
                    let span = analyzer.use_alias_span(u, &alias);
                    out.push(OutlineNode {
                        name: alias,
                        detail: format!("use {}", u.path.join(".")),
                        kind: SymKind::Namespace,
                        start: u.span.start,
                        end: u.span.end,
                        name_start: span.0,
                        name_end: span.1,
                        children: vec![],
                    });
                }
            }
            Item::Impl(_) => {}
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Diagnostics
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct FileDiagnostic {
    pub uri: String,
    pub range: Range,
    pub message: String,
    pub severity: u8,
}

fn span_range(text: &str, index: &LineIndex, start: usize, end: usize) -> Range {
    let mut start = clamp_boundary(text, start.min(text.len()));
    let mut end = clamp_boundary(text, end.min(text.len()));
    if end <= start {
        if let Some(ch) = text[start..].chars().next() {
            end = start + ch.len_utf8();
        } else if start > 0 {
            if let Some(ch) = text[..start].chars().next_back() {
                start -= ch.len_utf8();
            }
        }
    }
    index.range(text, start, end)
}

fn diagnostic_from_span(
    uri: &str,
    text: &str,
    index: &LineIndex,
    error: &Diagnostic,
) -> FileDiagnostic {
    FileDiagnostic {
        uri: uri.into(),
        range: span_range(
            text,
            index,
            error.span.start,
            min_end(error.span.start, error.span.end),
        ),
        message: error.message.clone(),
        severity: 1,
    }
}

fn min_end(start: usize, end: usize) -> usize {
    if end < start { start } else { end }
}

fn parse_rendered_error(
    message: &str,
    current_path: &Path,
    current_uri: &str,
    current_text: &str,
) -> FileDiagnostic {
    let current_path_abs = absolute_path(current_path);
    if let Some(split) = message.rfind(": error: ") {
        let prefix = &message[..split];
        let error_message = &message[split + ": error: ".len()..];
        let mut parts = prefix.rsplitn(3, ':');
        let col = parts.next().and_then(|v| v.parse::<usize>().ok());
        let line = parts.next().and_then(|v| v.parse::<usize>().ok());
        let path_part = parts.next();
        if let (Some(col), Some(line), Some(path_part)) = (col, line, path_part) {
            let path = PathBuf::from(path_part);
            let is_current = absolute_path(&path) == current_path_abs
                || path.to_string_lossy() == current_path.to_string_lossy()
                || current_path.ends_with(path_part);
            let (uri, text) = if is_current {
                (current_uri.to_string(), current_text.to_string())
            } else {
                match std::fs::read_to_string(&path) {
                    Ok(text) => (path_to_uri(&path), text),
                    Err(_) => (current_uri.to_string(), current_text.to_string()),
                }
            };
            let index = LineIndex::new(&text);
            let target_line = line.saturating_sub(1) as u32;
            let target_char = col.saturating_sub(1) as u32;
            let start = index.offset(&text, Position::new(target_line, target_char));
            let end = text[start..]
                .chars()
                .next()
                .map(|c| start + c.len_utf8())
                .unwrap_or(start);
            return FileDiagnostic {
                uri,
                range: index.range(&text, start, end),
                message: error_message.to_string(),
                severity: 1,
            };
        }
    }
    let index = LineIndex::new(current_text);
    diagnostics_at_start(current_uri, current_text, &index, message)
}

fn diagnostics_at_start(uri: &str, text: &str, index: &LineIndex, message: &str) -> FileDiagnostic {
    FileDiagnostic {
        uri: uri.into(),
        range: index.range(text, 0, 0),
        message: message.to_string(),
        severity: 1,
    }
}

pub fn diagnostics(text: &str, path: &Path, uri: &str) -> Vec<FileDiagnostic> {
    let project = ProjectContext::discover(path);
    let index = LineIndex::new(text);
    let program = match parser::parse(text) {
        Ok(program) => program,
        Err(error) => return vec![diagnostic_from_span(uri, text, &index, &error)],
    };
    if let Err(error) = stdlib::validate_imports(&program) {
        return vec![diagnostic_from_span(uri, text, &index, &error)];
    }
    let has_own_import = program.items.iter().any(|item| match item {
        Item::Use(u) => u.path.first().map(String::as_str) != Some("std"),
        _ => false,
    });
    if !has_own_import {
        return match crate::check::checked(program) {
            Ok(_) => vec![],
            Err(error) => vec![diagnostic_from_span(uri, text, &index, &error)],
        };
    }
    let manifest_root = project.info.root.clone();
    let source_root = project.info.source_root.clone();
    let entry = absolute_path(&project.info.entry);
    let entry_name = entry.to_string_lossy().into_owned();
    let packages = match project::resolve(
        &manifest_root,
        &source_root,
        &entry,
        &project.info.package_name,
        &project.dependency_decls,
    ) {
        Ok(packages) => packages,
        Err(error) => return vec![parse_rendered_error(&error, path, uri, text)],
    };
    match crate::modules::load_project_with_packages(
        text,
        &entry_name,
        &project.info.package_name,
        packages,
    ) {
        Ok(loaded) => {
            if let Err(error) = stdlib::validate_imports(&loaded.program) {
                return vec![rendered_source_diag(
                    &loaded.sources,
                    &error,
                    path,
                    uri,
                    text,
                )];
            }
            match crate::check::checked(loaded.program) {
                Ok(_) => vec![],
                Err(error) => vec![rendered_source_diag(
                    &loaded.sources,
                    &error,
                    path,
                    uri,
                    text,
                )],
            }
        }
        Err(message) => vec![parse_rendered_error(&message, path, uri, text)],
    }
}

fn rendered_source_diag(
    sources: &crate::sources::SourceMap,
    error: &Diagnostic,
    path: &Path,
    uri: &str,
    text: &str,
) -> FileDiagnostic {
    if let Some(file) = sources.get(error.span.source) {
        let is_current = absolute_path(Path::new(&file.name)) == absolute_path(path)
            || file.name == path.to_string_lossy()
            || Path::new(&file.name).file_name() == path.file_name() && file.text == text;
        let uri = if is_current {
            uri.to_string()
        } else {
            path_to_uri(Path::new(&file.name))
        };
        let index = LineIndex::new(&file.text);
        return diagnostic_from_span(&uri, &file.text, &index, error);
    }
    let index = LineIndex::new(text);
    diagnostic_from_span(uri, text, &index, error)
}
