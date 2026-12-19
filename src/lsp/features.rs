//! Language features built on top of `DocumentModel`.
use super::analysis::*;
use super::text::*;
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

pub const TOKEN_TYPES: &[&str] = &[
    "namespace",
    "class",
    "enum",
    "interface",
    "type",
    "enumMember",
    "function",
    "method",
    "property",
    "variable",
    "parameter",
    "typeParameter",
    "keyword",
    "comment",
    "string",
    "number",
    "operator",
];

// LSP CompletionItemKind values.
const KIND_METHOD: u32 = 2;
const KIND_FUNCTION: u32 = 3;
const KIND_FIELD: u32 = 5;
const KIND_VARIABLE: u32 = 6;
const KIND_INTERFACE: u32 = 8;
const KIND_MODULE: u32 = 9;
const KIND_ENUM: u32 = 13;
const KIND_KEYWORD: u32 = 14;
const KIND_ENUM_MEMBER: u32 = 20;
const KIND_STRUCT: u32 = 22;
const KIND_TYPE_PARAM: u32 = 25;

pub struct CompletionItem(Value);

impl CompletionItem {
    pub fn into_json(self) -> Value {
        self.0
    }
}

fn completion_item(label: &str, kind: u32, detail: &str, doc: Option<&str>, sort: &str) -> CompletionItem {
    let mut value = json!({
        "label": label,
        "kind": kind,
        "detail": detail,
        "sortText": format!("{sort}{label}")
    });
    if let Some(doc) = doc {
        if !doc.is_empty() {
            value["documentation"] = json!({ "kind": "markdown", "value": doc });
        }
    }
    CompletionItem(value)
}

fn completion_kind(kind: SymKind) -> u32 {
    match kind {
        SymKind::Namespace | SymKind::Import => KIND_MODULE,
        SymKind::Function | SymKind::Builtin => KIND_FUNCTION,
        SymKind::Method => KIND_METHOD,
        SymKind::Struct => KIND_STRUCT,
        SymKind::Enum => KIND_ENUM,
        SymKind::Interface => KIND_INTERFACE,
        SymKind::Field => KIND_FIELD,
        SymKind::Variant => KIND_ENUM_MEMBER,
        SymKind::Local | SymKind::Param => KIND_VARIABLE,
        SymKind::TypeParam => KIND_TYPE_PARAM,
    }
}

fn symbol_completion(model: &DocumentModel, id: usize, sort: &str) -> CompletionItem {
    let symbol = &model.symbols[id];
    let doc = if symbol.default_library {
        symbol.std_export.map(|e| e.doc.to_string())
    } else {
        leading_doc(&model.text, symbol.decl_start)
    };
    let detail = if symbol.detail.is_empty() {
        symbol.name.clone()
    } else {
        symbol.detail.clone()
    };
    let kind = if symbol.default_library && symbol.std_export.is_some() && symbol.std_export.unwrap().module.is_some() {
        KIND_FUNCTION
    } else {
        completion_kind(symbol.kind)
    };
    completion_item(&symbol.name, kind, &detail, doc.as_deref(), sort)
}

fn leading_doc(text: &str, decl_start: usize) -> Option<String> {
    let prefix = text.get(..decl_start.min(text.len()))?;
    let mut lines: Vec<&str> = prefix.lines().collect();
    // The declaration usually starts at the beginning of a line; drop the
    // partial line right before the declaration.
    if let Some(last) = lines.last() {
        if !text[..decl_start.min(text.len())].ends_with('\n') && !last.trim().is_empty() {
            lines.pop();
        }
    }
    let mut collected = Vec::new();
    for line in lines.iter().rev() {
        let trimmed = line.trim();
        if let Some(comment) = trimmed.strip_prefix("//") {
            collected.push(comment.trim_start().to_string());
        } else if trimmed.is_empty() && collected.is_empty() {
            continue;
        } else {
            break;
        }
    }
    if collected.is_empty() {
        None
    } else {
        collected.reverse();
        Some(collected.join("\n"))
    }
}

// ---------------------------------------------------------------------------
// Hover / definition / references / rename / symbols
// ---------------------------------------------------------------------------

pub fn hover(model: &DocumentModel, offset: usize) -> Option<Value> {
    let index = LineIndex::new(&model.text);
    let occurrence = model.occurrence_at(offset);
    let mut value = None;
    if let Some(occ) = occurrence {
        let symbol = &model.symbols[occ.symbol];
        let mut markdown = String::new();
        match (&symbol.external, symbol.kind) {
            (Some(External::StdModule(module)), _) => {
                markdown.push_str(&format!("```yuz\nstd.{module}\n```\n\n"));
                markdown.push_str("Standard library module. Exports: ");
                markdown.push_str(
                    &std_module_exports(module)
                        .iter()
                        .map(|e| format!("`{}`", e.name))
                        .collect::<Vec<_>>()
                        .join(", "),
                );
            }
            (Some(External::ModuleFile(file)), _) => {
                markdown.push_str(&format!("```yuz\n{}\n```", symbol.detail));
                markdown.push_str(&format!("\n\nModule file `{}`", file.display()));
            }
            _ => {
                markdown.push_str(&format!("```yuz\n{}\n```", symbol.detail));
                if let Some(export) = symbol.std_export {
                    markdown.push_str("\n\n");
                    markdown.push_str(export.doc);
                } else if symbol.kind == SymKind::Import {
                    markdown.push_str("\n\nImported declaration");
                } else if let Some(doc) = leading_doc(&model.text, symbol.decl_start) {
                    markdown.push_str("\n\n");
                    markdown.push_str(&doc);
                }
                if symbol.kind == SymKind::Struct || symbol.kind == SymKind::Enum {
                    // Show a compact member summary.
                    let members: Vec<String> = if symbol.kind == SymKind::Struct {
                        model
                            .struct_members
                            .get(&symbol.name)
                            .map(|ids| ids.iter().map(|&id| model.symbols[id].detail.clone()).collect())
                            .unwrap_or_default()
                    } else {
                        model
                            .enum_variants
                            .get(&symbol.name)
                            .map(|ids| ids.iter().map(|&id| model.symbols[id].name.clone()).collect())
                            .unwrap_or_default()
                    };
                    if !members.is_empty() {
                        markdown.push_str("\n\n");
                        let limit = 8usize;
                        let shown: Vec<&String> = members.iter().take(limit).collect();
                        markdown.push_str(&shown.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(" · "));
                        if members.len() > limit {
                            markdown.push_str(" …");
                        }
                    }
                }
            }
        }
        let range = index.range(&model.text, occ.start, occ.end);
        value = Some(json!({
            "contents": { "kind": "markdown", "value": markdown },
            "range": range
        }));
    }
    if value.is_some() {
        return value;
    }
    // Keyword / builtin type fallback.
    let (_, _, word) = word_at(&model.text, offset)?;
    let doc = keyword_doc(word).or_else(|| builtin_type_doc(word));
    let doc = doc?;
    Some(json!({
        "contents": { "kind": "markdown", "value": doc }
    }))
}

fn keyword_doc(word: &str) -> Option<String> {
    let text = match word {
        "func" => "`func` declares a function or anonymous function value.",
        "var" => "`var` declares a reassignable local binding.",
        "const" => "`const` declares a binding that cannot be reassigned.",
        "use" => "`use` imports a declaration or standard module.",
        "export" => "`export` makes a declaration visible to other packages.",
        "as" => "`as` introduces an import alias.",
        "struct" => "`struct` declares a data type with fields and methods.",
        "enum" => "`enum` declares a tagged variant type.",
        "interface" => "`interface` declares a set of method signatures.",
        "impl" => "`impl` names interfaces implemented by a struct.",
        "for" => "`for` loops over ranges/collections or uses a three-clause C-style header.",
        "in" => "`in` introduces the loop binding in a for-in loop.",
        "this" => "`this` is the implicit receiver inside a method.",
        "ref" => "`ref` passes an argument by mutable reference.",
        "throws" => "`throws` marks a function that may propagate failures.",
        "throw" => "`throw` raises an error value.",
        "try" => "`try` propagates a fallible call/expression or starts a try/catch block.",
        "catch" => "`catch` handles an error in a try/catch block.",
        "null" => "`null` is the absent value of a nullable type.",
        "true" | "false" => "Boolean literal.",
        "return" => "`return` exits the current function with an optional value.",
        "if" | "else" => "Conditional statement keywords.",
        "while" => "`while` repeats while its condition is true.",
        "loop" => "`loop` repeats a block indefinitely until `break`/`return`.",
        "break" => "`break` exits the nearest loop.",
        "continue" => "`continue` skips to the next loop iteration.",
        "switch" | "case" | "default" => "Scalar or enum switch statement keywords.",
        "parallel" => "`parallel` creates a structured task group scope.",
        "defer" => "`defer` schedules a block to run when leaving scope.",
        "spawn" => "`spawn { ... }` starts a structured task.",
        _ => return None,
    };
    Some(text.to_string())
}

fn builtin_type_doc(word: &str) -> Option<String> {
    let text = match word {
        "int" => "Signed 64-bit integer.",
        "float" => "64-bit floating-point number.",
        "int8" | "int16" | "int32" | "int64" => "Signed fixed-width integer.",
        "uint8" | "uint16" | "uint32" | "uint64" => "Unsigned fixed-width integer.",
        "float32" | "float64" => "Floating-point type with explicit precision.",
        "bool" => "Boolean (`true` or `false`).",
        "string" => "Immutable UTF-8 string.",
        "char" => "Unicode scalar value.",
        "List" => "Growable collection with shared storage: `List[T]`.",
        "Array" => "Fixed-length value-copy array: `Array[T, N]`.",
        "View" => "Shared, non-growing view/slice: `View[T]`.",
        "Weak" => "Non-owning weak reference: `Weak[T]`.",
        "Task" => "Handle to a spawned structured task: `Task[T]`.",
        "Error" => "Language error value with `message() string`.",
        _ => return None,
    };
    Some(format!("```yuz\n{word}\n```\n\n{text}"))
}

pub fn definition(model: &DocumentModel, offset: usize) -> Option<Location> {
    if let Some(occ) = model.occurrence_at(offset) {
        let symbol = &model.symbols[occ.symbol];
        if let Some(external) = &symbol.external {
            if let Some(location) = external_definition(external) {
                return Some(location);
            }
            return None;
        }
        if symbol.kind == SymKind::Builtin || symbol.default_library {
            return None;
        }
        if symbol.kind == SymKind::Import && symbol.external.is_none() {
            return None;
        }
        let index = LineIndex::new(&model.text);
        let (start, end) = if symbol.name_end > symbol.name_start {
            (symbol.name_start, symbol.name_end)
        } else {
            (symbol.decl_start, symbol.decl_end)
        };
        return Some(Location {
            uri: model.uri.clone(),
            range: index.range(&model.text, start, end),
        });
    }
    // Use-path segments are not all recorded as occurrences: resolve prefixes.
    if let Some(location) = definition_in_use(model, offset) {
        return Some(location);
    }
    if let Some((_, _, word)) = word_at(&model.text, offset) {
        if let Some(&id) = model.top.get(word) {
            let symbol = &model.symbols[id];
            let index = LineIndex::new(&model.text);
            return Some(Location {
                uri: model.uri.clone(),
                range: index.range(&model.text, symbol.name_start, symbol.name_end),
            });
        }
    }
    None
}

fn definition_in_use(model: &DocumentModel, offset: usize) -> Option<Location> {
    let tokens: Vec<RawToken<'_>> = tokenize(&model.text)
        .into_iter()
        .filter(|t| t.kind != TokKind::Comment)
        .collect();
    let use_idx = tokens
        .iter()
        .rposition(|t| t.kind == TokKind::Keyword && t.text == "use" && t.start <= offset)?;
    let semi = tokens[use_idx..].iter().position(|t| t.is(";")).map(|i| use_idx + i)?;
    if offset < tokens[use_idx].start || offset > tokens[semi].start {
        return None;
    }
    let mut path: Vec<String> = Vec::new();
    let mut current_index: Option<usize> = None;
    let mut i = use_idx + 1;
    while i < semi {
        let token = &tokens[i];
        if token.kind == TokKind::Keyword && token.is("as") {
            break;
        }
        if token.kind == TokKind::Ident || token.kind == TokKind::Keyword {
            if token.start <= offset && offset <= token.end {
                current_index = Some(path.len());
            }
            path.push(token.text.to_string());
        }
        i += 1;
    }
    let clicked = current_index?;
    let prefix = &path[..=clicked];
    match resolve_import(&model.project, prefix) {
        ImportTarget::ModuleFile(file) => {
            let text = std::fs::read_to_string(&file).unwrap_or_default();
            let index = LineIndex::new(&text);
            Some(Location {
                uri: path_to_uri(&file),
                range: index.range(&text, 0, 0),
            })
        }
        ImportTarget::Declaration { file, name, sub } => external_definition(&External::ModuleSymbol { file, name, sub }),
        _ => {
            // Package prefix: jump to the package root file when possible.
            if prefix.len() == 1 {
                if let Some((root, entry)) = model.project.package_root(&prefix[0]) {
                    let file = if entry.is_file() {
                        entry
                    } else {
                        root.join("index.yuz")
                    };
                    if file.is_file() {
                        let text = std::fs::read_to_string(&file).unwrap_or_default();
                        let index = LineIndex::new(&text);
                        return Some(Location {
                            uri: path_to_uri(&file),
                            range: index.range(&text, 0, 0),
                        });
                    }
                }
            }
            None
        }
    }
}

pub fn references(model: &DocumentModel, offset: usize, include_declaration: bool) -> Vec<Location> {
    let Some(occ) = model.occurrence_at(offset) else {
        return vec![];
    };
    let symbol = &model.symbols[occ.symbol];
    if symbol.default_library || symbol.kind == SymKind::Builtin {
        return vec![];
    }
    if let Some((file, name, sub)) = rename_target(symbol, model) {
        return external_references(model, &file, &name, sub.as_deref(), include_declaration);
    }
    if symbol.external.is_some() || symbol.kind == SymKind::Import {
        return vec![];
    }
    let index = LineIndex::new(&model.text);
    let mut locations: Vec<Location> = model
        .occurrences_of(occ.symbol)
        .into_iter()
        .filter(|o| include_declaration || !o.declaration)
        .map(|o| Location {
            uri: model.uri.clone(),
            range: index.range(&model.text, o.start, o.end),
        })
        .collect();
    locations.sort_by(|a, b| {
        (a.range.start.line, a.range.start.character).cmp(&(b.range.start.line, b.range.start.character))
    });
    locations
}

fn canonical_key(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn rename_target(symbol: &SymbolInfo, model: &DocumentModel) -> Option<(PathBuf, String, Option<String>)> {
    if symbol.default_library || symbol.kind == SymKind::Builtin {
        return None;
    }
    if let Some(External::ModuleSymbol { file, name, sub }) = &symbol.external {
        return Some((file.clone(), name.clone(), sub.clone()));
    }
    if symbol.external.is_none()
        && matches!(symbol.kind, SymKind::Function | SymKind::Struct | SymKind::Enum | SymKind::Interface)
        && model.top.get(&symbol.name) == Some(&symbol.id)
    {
        return Some((model.path.clone(), symbol.name.clone(), None));
    }
    None
}

fn external_matches(external: &External, file: &Path, name: &str, sub: Option<&str>) -> bool {
    match external {
        External::ModuleSymbol { file: ext_file, name: ext_name, sub: ext_sub } => {
            ext_name == name && ext_sub.as_deref() == sub && canonical_key(ext_file) == canonical_key(file)
        }
        _ => false,
    }
}

fn collect_yuz_files(root: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if depth > 16 || out.len() >= 200 {
        return;
    }
    let Ok(entries) = std::fs::read_dir(root) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        if out.len() >= 200 {
            break;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with('.') || name == "target" || name == "node_modules" {
            continue;
        }
        if path.is_dir() {
            collect_yuz_files(&path, depth + 1, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("yuz") {
            out.push(path);
        }
    }
}

fn workspace_models(model: &DocumentModel, extra_file: Option<&Path>) -> Vec<DocumentModel> {
    let mut files = Vec::new();
    files.push(model.path.clone());
    collect_yuz_files(&model.project.info.source_root, 0, &mut files);
    for root in model.project.info.deps.values() {
        collect_yuz_files(root, 0, &mut files);
    }
    if let Some(extra) = extra_file {
        files.push(extra.to_path_buf());
    }
    let mut seen = HashSet::new();
    let current_key = canonical_key(&model.path);
    let mut models = Vec::new();
    for file in files {
        let key = canonical_key(&file);
        if !seen.insert(key.clone()) {
            continue;
        }
        if key == current_key {
            models.push(model.clone());
            continue;
        }
        let Ok(text) = std::fs::read_to_string(&file) else {
            continue;
        };
        let uri = path_to_uri(&file);
        models.push(analyze(&text, &file, &uri));
    }
    models
}

fn push_edit(edits: &mut HashMap<String, Vec<(usize, usize)>>, uri: &str, start: usize, end: usize) {
    if start < end {
        edits.entry(uri.to_string()).or_default().push((start, end));
    }
}

fn target_symbol_occurrences(file_model: &DocumentModel, name: &str, sub: Option<&str>) -> Vec<(usize, usize, bool)> {
    if let Some(sub_name) = sub {
        let mut ids: Vec<usize> = file_model
            .symbols
            .iter()
            .filter(|s| {
                s.name == sub_name
                    && s.owner.as_deref() == Some(name)
                    && matches!(s.kind, SymKind::Field | SymKind::Method | SymKind::Variant)
            })
            .map(|s| s.id)
            .collect();
        ids.sort();
        ids.dedup();
        let mut out = Vec::new();
        for id in ids {
            for occ in file_model.occurrences_of(id) {
                out.push((occ.start, occ.end, occ.declaration));
            }
        }
        out
    } else {
        let Some(&id) = file_model.top.get(name) else {
            return vec![];
        };
        file_model
            .occurrences_of(id)
            .into_iter()
            .map(|o| (o.start, o.end, o.declaration))
            .collect()
    }
}

fn external_references(
    model: &DocumentModel,
    file: &Path,
    name: &str,
    sub: Option<&str>,
    include_declaration: bool,
) -> Vec<Location> {
    let models = workspace_models(model, Some(file));
    let target_key = canonical_key(file);
    let mut locations = Vec::new();
    for file_model in &models {
        let index = LineIndex::new(&file_model.text);
        let is_target = canonical_key(&file_model.path) == target_key;
        if is_target {
            for (start, end, declaration) in target_symbol_occurrences(file_model, name, sub) {
                if !include_declaration && declaration {
                    continue;
                }
                locations.push(Location {
                    uri: file_model.uri.clone(),
                    range: index.range(&file_model.text, start, end),
                });
            }
        }
        // Import aliases and imported member accesses pointing at the target.
        for symbol in &file_model.symbols {
            let Some(external) = &symbol.external else {
                continue;
            };
            if !external_matches(external, file, name, sub) {
                continue;
            }
            for occ in file_model.occurrences_of(symbol.id) {
                locations.push(Location {
                    uri: file_model.uri.clone(),
                    range: index.range(&file_model.text, occ.start, occ.end),
                });
            }
        }
    }
    locations.sort_by(|a, b| {
        (&a.uri, a.range.start.line, a.range.start.character).cmp(&(
            &b.uri,
            b.range.start.line,
            b.range.start.character,
        ))
    });
    locations.dedup_by(|a, b| a.uri == b.uri && a.range == b.range);
    locations
}

fn use_path_segment_span(model: &DocumentModel, use_span: (usize, usize), path_len: usize, segment_index: usize) -> Option<(usize, usize)> {
    let tokens: Vec<RawToken<'_>> = tokenize(&model.text)
        .into_iter()
        .filter(|t| t.kind != TokKind::Comment && t.start >= use_span.0 && t.end <= use_span.1)
        .collect();
    let use_idx = tokens.iter().position(|t| t.kind == TokKind::Keyword && t.is("use"))?;
    let mut path_spans = Vec::new();
    let mut i = use_idx + 1;
    let mut expect_segment = true;
    while i < tokens.len() {
        let token = &tokens[i];
        if token.is(";") || (token.kind == TokKind::Keyword && token.is("as")) {
            break;
        }
        if token.is(".") {
            expect_segment = true;
        } else if expect_segment && (token.kind == TokKind::Ident || token.kind == TokKind::Keyword) {
            path_spans.push((token.start, token.end));
            expect_segment = false;
        }
        i += 1;
    }
    if path_spans.len() != path_len {
        return path_spans.get(segment_index).copied();
    }
    path_spans.get(segment_index).copied()
}

pub fn rename(model: &DocumentModel, offset: usize, new_name: &str) -> Option<Vec<(String, Vec<Value>)>> {
    let occ_index = model.occurrence_at(offset)?;
    let occ = occ_index.clone();
    let symbol = model.symbols[occ.symbol].clone();
    if let Some((file, name, sub)) = rename_target(&symbol, model) {
        let target_key = canonical_key(&file);
        let models = workspace_models(model, Some(&file));
        let mut spans: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
        for file_model in &models {
            let is_target = canonical_key(&file_model.path) == target_key;
            if is_target {
                for (start, end, _) in target_symbol_occurrences(file_model, &name, sub.as_deref()) {
                    push_edit(&mut spans, &file_model.uri, start, end);
                }
            }
            // Imported member accesses such as `cfg.answer`.
            for file_symbol in &file_model.symbols {
                let Some(external) = &file_symbol.external else {
                    continue;
                };
                if file_symbol.kind == SymKind::Import
                    || !external_matches(external, &file, &name, sub.as_deref())
                {
                    continue;
                }
                for occurrence in file_model.occurrences_of(file_symbol.id) {
                    push_edit(&mut spans, &file_model.uri, occurrence.start, occurrence.end);
                }
            }
            // Update `use` paths that import the renamed declaration and rename
            // implicit aliases (where the alias token is the path segment).
            if let Some(program) = &file_model.ast {
                for item in &program.items {
                    let crate::ast::Item::Use(use_decl) = item else {
                        continue;
                    };
                    if use_decl.path.first().map(String::as_str) == Some("std") {
                        continue;
                    }
                    let ImportTarget::Declaration { file: imported_file, name: imported_name, sub: imported_sub } =
                        resolve_import(&file_model.project, &use_decl.path)
                    else {
                        continue;
                    };
                    let matches = canonical_key(&imported_file) == target_key
                        && imported_name == name
                        && imported_sub == sub;
                    if !matches {
                        continue;
                    }
                    let segment_index = use_decl.path.len() - 1;
                    if let Some(span) = use_path_segment_span(
                        file_model,
                        (use_decl.span.start, use_decl.span.end),
                        use_decl.path.len(),
                        segment_index,
                    ) {
                        push_edit(&mut spans, &file_model.uri, span.0, span.1);
                    }
                    if use_decl.alias.is_none() {
                        if let Some(&alias_id) = file_model.imports.get(&imported_name) {
                            for occurrence in file_model.occurrences_of(alias_id) {
                                push_edit(&mut spans, &file_model.uri, occurrence.start, occurrence.end);
                            }
                        }
                    }
                }
            }
        }
        let mut result = Vec::new();
        let mut uris: Vec<String> = spans.keys().cloned().collect();
        uris.sort();
        for uri in uris {
            let text = models
                .iter()
                .find(|m| m.uri == uri)
                .map(|m| m.text.clone())
                .unwrap_or_default();
            let index = LineIndex::new(&text);
            let mut list = spans.remove(&uri).unwrap_or_default();
            list.sort();
            list.dedup();
            let edits: Vec<Value> = list
                .into_iter()
                .map(|(start, end)| {
                    json!({
                        "range": index.range(&text, start, end),
                        "newText": new_name
                    })
                })
                .collect();
            if !edits.is_empty() {
                result.push((uri, edits));
            }
        }
        return if result.is_empty() { None } else { Some(result) };
    }
    // Same-file symbols.
    if let Some(symbol) = rename_symbol(model, offset).map(|(id, _)| model.symbols[id].clone()) {
        let index = LineIndex::new(&model.text);
        let mut spans: Vec<(usize, usize)> = model
            .occurrences_of(symbol.id)
            .into_iter()
            .map(|o| (o.start, o.end))
            .collect();
        spans.sort();
        spans.dedup();
        let edits: Vec<Value> = spans
            .into_iter()
            .map(|(start, end)| {
                json!({
                    "range": index.range(&model.text, start, end),
                    "newText": new_name
                })
            })
            .collect();
        if edits.is_empty() {
            None
        } else {
            Some(vec![(model.uri.clone(), edits)])
        }
    } else {
        None
    }
}

fn rename_symbol(model: &DocumentModel, offset: usize) -> Option<(usize, Range)> {
    let occ = model.occurrence_at(offset)?;
    let symbol = &model.symbols[occ.symbol];
    if let Some(External::ModuleSymbol { .. }) = &symbol.external {
        if symbol.default_library || symbol.kind == SymKind::Builtin {
            return None;
        }
        let index = LineIndex::new(&model.text);
        return Some((occ.symbol, index.range(&model.text, occ.start, occ.end)));
    }
    if !symbol.renameable || symbol.external.is_some() || symbol.default_library || symbol.kind == SymKind::Builtin || symbol.kind == SymKind::Import {
        return None;
    }
    let index = LineIndex::new(&model.text);
    Some((occ.symbol, index.range(&model.text, occ.start, occ.end)))
}

pub fn prepare_rename(model: &DocumentModel, offset: usize) -> Option<(Range, String)> {
    let (id, range) = rename_symbol(model, offset)?;
    let symbol = &model.symbols[id];
    if symbol.name == "this" {
        return None;
    }
    let placeholder = match &symbol.external {
        Some(External::ModuleSymbol { name, sub, .. }) => sub.clone().unwrap_or_else(|| name.clone()),
        _ => symbol.name.clone(),
    };
    Some((range, placeholder))
}

fn symbol_kind_lsp(kind: SymKind) -> u32 {
    match kind {
        SymKind::Namespace | SymKind::Import => 3,
        SymKind::Function | SymKind::Builtin => 12,
        SymKind::Method => 6,
        SymKind::Struct => 23,
        SymKind::Enum => 10,
        SymKind::Interface => 11,
        SymKind::Field => 8,
        SymKind::Variant => 22,
        SymKind::Local | SymKind::Param => 13,
        SymKind::TypeParam => 26,
    }
}

pub fn document_symbols(model: &DocumentModel) -> Vec<Value> {
    let index = LineIndex::new(&model.text);
    fn convert(node: &OutlineNode, text: &str, index: &LineIndex) -> Value {
        let range = index.range(text, node.start.min(node.end), node.end);
        let (mut s, mut e) = (node.name_start, node.name_end);
        if e <= s || e > text.len() {
            s = node.start;
            e = (node.start + node.name.len()).min(text.len());
        }
        let selection = index.range(text, clamp_boundary(text, s), clamp_boundary(text, e));
        let children: Vec<Value> = node.children.iter().map(|c| convert(c, text, index)).collect();
        json!({
            "name": node.name,
            "detail": node.detail,
            "kind": symbol_kind_lsp(node.kind),
            "range": range,
            "selectionRange": selection,
            "children": children
        })
    }
    model.outline.iter().map(|node| convert(node, &model.text, &index)).collect()
}

// ---------------------------------------------------------------------------
// Semantic tokens
// ---------------------------------------------------------------------------

pub fn semantic_tokens(model: &DocumentModel) -> Vec<u32> {
    let index = LineIndex::new(&model.text);
    let mut entries: Vec<(usize, usize, usize, u32)> = Vec::new();
    for occ in &model.occurrences {
        if occ.end <= occ.start || occ.end > model.text.len() {
            continue;
        }
        let symbol = &model.symbols[occ.symbol];
        let Some(type_index) = TOKEN_TYPES.iter().position(|t| *t == symbol.semantic) else {
            continue;
        };
        let mut modifiers = 0u32;
        if occ.declaration {
            modifiers |= 1 << 0;
        }
        if symbol.readonly && matches!(symbol.kind, SymKind::Local | SymKind::Param) {
            modifiers |= 1 << 1;
        }
        if symbol.default_library {
            modifiers |= 1 << 2;
        }
        entries.push((occ.start, occ.end, type_index, modifiers));
    }
    entries.sort_by(|a, b| (a.0, std::cmp::Reverse(a.1)).cmp(&(b.0, std::cmp::Reverse(b.1))));
    let mut data: Vec<u32> = Vec::new();
    let mut last_end = 0usize;
    let mut prev_line = 0u32;
    let mut prev_char = 0u32;
    for (start, end, type_index, modifiers) in entries {
        if start < last_end {
            continue;
        }
        if !model.text.is_char_boundary(start) || !model.text.is_char_boundary(end) {
            continue;
        }
        let span_text = &model.text[start..end];
        if span_text.contains('\n') {
            continue;
        }
        last_end = end;
        let start_pos = index.position(&model.text, start);
        let length = utf16_len(&model.text, start, end);
        let delta_line = start_pos.line - prev_line;
        let delta_start = if delta_line == 0 {
            start_pos.character - prev_char
        } else {
            start_pos.character
        };
        data.push(delta_line);
        data.push(delta_start);
        data.push(length);
        data.push(type_index as u32);
        data.push(modifiers);
        prev_line = start_pos.line;
        prev_char = start_pos.character;
    }
    data
}

// ---------------------------------------------------------------------------
// Completion
// ---------------------------------------------------------------------------

pub fn completion(model: &DocumentModel, offset: usize, root: &Option<PathBuf>) -> Vec<CompletionItem> {
    let text = &model.text;
    let offset = offset.min(text.len());
    let tokens: Vec<RawToken<'_>> = tokenize(text)
        .into_iter()
        .filter(|t| t.kind != TokKind::Comment)
        .collect();
    let mut word_start = offset;
    while word_start > 0 {
        let ch = text[..word_start].chars().next_back().unwrap();
        if ch == '_' || ch.is_alphanumeric() {
            word_start -= ch.len_utf8();
        } else {
            break;
        }
    }
    let prev_idx = tokens.iter().rposition(|t| t.end <= word_start);

    // Member completion: `receiver.` or `receiver.partial`.
    if let Some(idx) = prev_idx {
        let prev = &tokens[idx];
        if prev.is(".") || prev.is("?.") {
            let chain = collect_ident_chain(model, &tokens, idx);
            if let Some(items) = member_completion(model, &chain, &tokens, idx, root) {
                return items;
            }
            return vec![];
        }
    }

    // `use` declaration completion.
    if let Some(items) = use_completion(model, &tokens, word_start, offset, root) {
        return items;
    }

    general_completion(model, offset, word_start)
}

fn collect_ident_chain(model: &DocumentModel, tokens: &[RawToken<'_>], dot_idx: usize) -> Vec<(String, (usize, usize))> {
    let mut chain = Vec::new();
    let mut i = dot_idx;
    while i > 0 {
        let prev = &tokens[i - 1];
        let is_ident = prev.kind == TokKind::Ident || (prev.kind == TokKind::Keyword && prev.is("this"));
        if !is_ident {
            break;
        }
        chain.push((prev.text.to_string(), (prev.start, prev.end)));
        if i >= 2 {
            let separator = &tokens[i - 2];
            if separator.is(".") || separator.is("?.") {
                let across_line = model
                    .text
                    .get(separator.end..prev.start)
                    .is_some_and(|gap| gap.contains('\n'));
                if across_line {
                    break;
                }
                i -= 2;
                continue;
            }
        }
        break;
    }
    chain.reverse();
    chain
}

fn dedup_items(items: Vec<CompletionItem>, seen: &mut HashSet<String>) -> Vec<CompletionItem> {
    let mut out = Vec::new();
    for item in items {
        let label = item.0["label"].as_str().unwrap_or("").to_string();
        if seen.insert(label) {
            out.push(item);
        }
    }
    out
}

fn general_completion(model: &DocumentModel, offset: usize, word_start: usize) -> Vec<CompletionItem> {
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    let _ = word_start;
    if model.ast.is_some() {
        let mut locals: Vec<usize> = model.visible_locals(offset);
        locals.sort_by_key(|id| {
            (
                // Prefer parameters over locals, then most recent declaration.
                matches!(model.symbols[*id].kind, SymKind::Local) as u8,
                model.symbols[*id].name_start,
            )
        });
        let items: Vec<CompletionItem> = locals
            .into_iter()
            .map(|id| symbol_completion(model, id, "0"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
        let mut top_names: Vec<&String> = model.top.keys().collect();
        top_names.sort();
        let items: Vec<CompletionItem> = top_names
            .into_iter()
            .filter_map(|name| model.top.get(name))
            .map(|&id| symbol_completion(model, id, "1"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
        let mut import_names: Vec<&String> = model.imports.keys().collect();
        import_names.sort();
        let items: Vec<CompletionItem> = import_names
            .into_iter()
            .filter_map(|name| model.imports.get(name))
            .map(|&id| symbol_completion(model, id, "2"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
    } else {
        let fallback = build_fallback(model, offset);
        let items: Vec<CompletionItem> = fallback
            .locals
            .iter()
            .rev()
            .map(|local| completion_item(&local.name, KIND_VARIABLE, &local.detail, None, "0"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
        let items: Vec<CompletionItem> = fallback
            .top
            .iter()
            .map(|top| completion_item(&top.name, completion_kind(top.kind), &top.detail, None, "1"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
        let items: Vec<CompletionItem> = fallback
            .imports
            .iter()
            .map(|import| completion_item(&import.alias, KIND_MODULE, &format!("use {}", import.path.join(".")), None, "2"))
            .collect();
        result.extend(dedup_items(items, &mut seen));
    }
    // Root standard-library builtins are available without imports.
    let items: Vec<CompletionItem> = std_root_exports()
        .into_iter()
        .map(|export| completion_item(export.name, KIND_FUNCTION, export.signature, Some(export.doc), "3"))
        .collect();
    result.extend(dedup_items(items, &mut seen));
    // Builtin types.
    let items: Vec<CompletionItem> = BUILTIN_TYPES
        .iter()
        .map(|name| completion_item(name, KIND_TYPE_PARAM, name, builtin_type_doc(name).as_deref(), "3"))
        .collect();
    result.extend(dedup_items(items, &mut seen));
    // Keywords.
    let items: Vec<CompletionItem> = KEYWORDS
        .iter()
        .map(|kw| completion_item(kw, KIND_KEYWORD, "keyword", keyword_doc(kw).as_deref(), "4"))
        .collect();
    result.extend(dedup_items(items, &mut seen));
    result
}

fn items_for_symbol_members(model: &DocumentModel, ids: &[usize], sort: &str) -> Vec<CompletionItem> {
    ids.iter()
        .map(|&id| symbol_completion(model, id, sort))
        .collect()
}

fn items_for_enum(model: &DocumentModel, enum_name: &str) -> Vec<CompletionItem> {
    model
        .enum_variants
        .get(enum_name)
        .map(|ids| items_for_symbol_members(model, ids, "0"))
        .unwrap_or_default()
}

fn items_for_type(model: &DocumentModel, ty: &TypeInfo) -> Vec<CompletionItem> {
    let base = match ty {
        TypeInfo::Nullable(inner) => inner.non_nullable(),
        other => other.clone(),
    };
    let TypeInfo::Named(type_name, args) = base else {
        return vec![];
    };
    let mut seen = HashSet::new();
    let mut items = Vec::new();
    if let Some(ids) = model.struct_members.get(&type_name) {
        items.extend(dedup_items(items_for_symbol_members(model, ids, "0"), &mut seen));
    }
    if let Some(ids) = model.interface_members.get(&type_name) {
        items.extend(dedup_items(items_for_symbol_members(model, ids, "0"), &mut seen));
    }
    if let Some(ids) = model.enum_variants.get(&type_name) {
        // Enums do not expose fields, but keeping variants reachable on the
        // enum type helps in switch/completion contexts.
        let _ = ids;
    }
    let methods: Vec<CompletionItem> = builtin_methods(&type_name)
        .into_iter()
        .map(|method| {
            let (_, detail) = builtin_method_signature(&type_name, &args, method);
            completion_item(method.name, KIND_METHOD, &detail, Some(method.doc), "1")
        })
        .collect();
    items.extend(dedup_items(methods, &mut seen));
    items
}

fn items_for_std_module(module: &str) -> Vec<CompletionItem> {
    std_module_exports(module)
        .into_iter()
        .map(|export| completion_item(export.name, KIND_FUNCTION, export.signature, Some(export.doc), "0"))
        .collect()
}

fn member_type(model: &DocumentModel, ty: &TypeInfo, name: &str) -> TypeInfo {
    let base = ty.non_nullable();
    let TypeInfo::Named(type_name, args) = &base else {
        return TypeInfo::Unknown;
    };
    if let Some(ids) = model.struct_members.get(type_name).or_else(|| model.interface_members.get(type_name)) {
        if let Some(&id) = ids.iter().find(|&&id| model.symbols[id].name == name) {
            return model.symbols[id].ty.clone().unwrap_or(TypeInfo::Unknown);
        }
    }
    if let Some(method) = builtin_methods(type_name).into_iter().find(|m| m.name == name) {
        let (ty, _) = builtin_method_signature(type_name, args, method);
        return ty;
    }
    TypeInfo::Unknown
}

fn member_completion(
    model: &DocumentModel,
    chain: &[(String, (usize, usize))],
    tokens: &[RawToken<'_>],
    dot_idx: usize,
    root: &Option<PathBuf>,
) -> Option<Vec<CompletionItem>> {
    if chain.is_empty() {
        return Some(complex_receiver_completion(model, tokens, dot_idx));
    }
    let first = &chain[0];
    if model.ast.is_some() {
        if let Some(sym_id) = model.local_at(&first.0, first.1 .0) {
            let mut ty = model.symbols[sym_id].ty.clone().unwrap_or(TypeInfo::Unknown);
            for segment in &chain[1..] {
                ty = member_type(model, &ty, &segment.0);
            }
            return Some(items_for_type(model, &ty));
        }
        if chain.len() == 1 {
            if let Some(&id) = model.top.get(&first.0) {
                let symbol = &model.symbols[id];
                return match symbol.kind {
                    SymKind::Enum => Some(items_for_enum(model, &first.0)),
                    _ => Some(vec![]),
                };
            }
            if let Some(target) = model.import_targets.get(&first.0) {
                return Some(items_for_import_target(model, &first.0, target, root));
            }
            if first.0 == "std" {
                let mut items: Vec<CompletionItem> = STD_MODULES
                    .iter()
                    .map(|(name, doc)| completion_item(name, KIND_MODULE, &format!("std.{name}"), Some(doc), "0"))
                    .collect();
                items.extend(
                    std_root_exports()
                        .into_iter()
                        .map(|export| completion_item(export.name, KIND_FUNCTION, export.signature, Some(export.doc), "0")),
                );
                return Some(items);
            }
        } else {
            // e.g. std.io. or imported module namespace chains.
            if first.0 == "std" {
                if chain.len() == 2 && STD_MODULES.iter().any(|(m, _)| *m == chain[1].0) {
                    return Some(items_for_std_module(&chain[1].0));
                }
                return Some(vec![]);
            }
            if let Some(target) = model.import_targets.get(&first.0) {
                return Some(items_for_import_target_chain(model, &first.0, target, &chain[1..], root));
            }
            if let Some(&id) = model.top.get(&first.0) {
                let symbol = &model.symbols[id];
                if symbol.kind == SymKind::Enum && chain.len() == 2 {
                    // Enum variant value: payload isn't a struct namespace.
                    return Some(vec![]);
                }
            }
        }
        return Some(vec![]);
    }
    // Parse failed fallback.
    let fallback = build_fallback(model, first.1 .0);
    fallback_member_completion(model, &fallback, chain, tokens, dot_idx, root)
}

fn items_for_import_target(
    model: &DocumentModel,
    alias: &str,
    target: &ImportTarget,
    _root: &Option<PathBuf>,
) -> Vec<CompletionItem> {
    match target {
        ImportTarget::StdModule(module) => items_for_std_module(module),
        ImportTarget::StdFunction(_) => vec![],
        ImportTarget::ModuleFile(file) => declarations_in_file(file, true),
        ImportTarget::Declaration { file, name, .. } => {
            // Check whether the alias names an enum, struct or interface.
            let kind = model
                .imports
                .get(alias)
                .and_then(|&id| model.symbols.get(id))
                .and_then(|s| match &s.ty {
                    Some(TypeInfo::Named(n, _)) => Some(n.clone()),
                    _ => None,
                });
            if let Some(found) = file_declaration_kind(file, name) {
                match found {
                    SymKind::Enum => return enum_variants_in_file(file, name),
                    SymKind::Struct | SymKind::Interface => return file_members_of_type(file, &kind.unwrap_or_else(|| name.clone())),
                    _ => return vec![],
                }
            }
            vec![]
        }
        ImportTarget::Unknown => vec![],
    }
}

fn items_for_import_target_chain(
    _model: &DocumentModel,
    _alias: &str,
    target: &ImportTarget,
    rest: &[(String, (usize, usize))],
    _root: &Option<PathBuf>,
) -> Vec<CompletionItem> {
    // Only two useful shapes are common: `module.Enum.` (not valid at
    // runtime) and `module.Struct` followed by members; keep it conservative.
    match target {
        ImportTarget::ModuleFile(file) => {
            if rest.len() == 1 {
                if let Some(kind) = file_declaration_kind(file, &rest[0].0) {
                    match kind {
                        SymKind::Enum => return enum_variants_in_file(file, &rest[0].0),
                        SymKind::Struct | SymKind::Interface => return file_members_of_type(file, &rest[0].0),
                        _ => {}
                    }
                }
            }
            vec![]
        }
        ImportTarget::Declaration { file, .. } if rest.len() == 1 => {
            if let Some(kind) = file_declaration_kind(file, &rest[0].0) {
                match kind {
                    SymKind::Enum => return enum_variants_in_file(file, &rest[0].0),
                    SymKind::Struct | SymKind::Interface => return file_members_of_type(file, &rest[0].0),
                    _ => {}
                }
            }
            vec![]
        }
        _ => vec![],
    }
}

fn complex_receiver_completion(model: &DocumentModel, tokens: &[RawToken<'_>], dot_idx: usize) -> Vec<CompletionItem> {
    if dot_idx == 0 {
        return vec![];
    }
    let prev = &tokens[dot_idx - 1];
    if prev.kind == TokKind::String {
        return items_for_type(model, &TypeInfo::named("string"));
    }
    if prev.is(")") {
        // Find the matching '(' and the callee before it.
        let mut depth = 0i32;
        let mut open_idx = None;
        for i in (0..dot_idx).rev() {
            if tokens[i].is(")") {
                depth += 1;
            } else if tokens[i].is("(") {
                depth -= 1;
                if depth == 0 {
                    open_idx = Some(i);
                    break;
                }
            }
        }
        let Some(open) = open_idx else {
            return vec![];
        };
        if open == 0 {
            return vec![];
        }
        let callee = &tokens[open - 1];
        if callee.kind == TokKind::Ident {
            let ret = if let Some(id) = model.local_at(callee.text, callee.start) {
                match model.symbols[id].ty.as_ref() {
                    Some(TypeInfo::Function(_, ret, _)) => Some((**ret).clone()),
                    _ => None,
                }
            } else if let Some(&id) = model.top.get(callee.text) {
                match model.symbols[id].ty.as_ref() {
                    Some(TypeInfo::Function(_, ret, _)) => Some((**ret).clone()),
                    _ => None,
                }
            } else if let Some(&id) = model.imports.get(callee.text) {
                match model.symbols[id].ty.as_ref() {
                    Some(TypeInfo::Function(_, ret, _)) => Some((**ret).clone()),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(ret) = ret {
                return items_for_type(model, &ret);
            }
        }
        return vec![];
    }
    if prev.is("]") {
        let mut depth = 0i32;
        let mut open_idx = None;
        for i in (0..dot_idx).rev() {
            if tokens[i].is("]") {
                depth += 1;
            } else if tokens[i].is("[") {
                depth -= 1;
                if depth == 0 {
                    open_idx = Some(i);
                    break;
                }
            }
        }
        let Some(open) = open_idx else {
            return vec![];
        };
        if open > 0 {
            let base = &tokens[open - 1];
            if base.kind == TokKind::Ident {
                if let Some(id) = model.local_at(base.text, base.start) {
                    if let Some(elem) = model.symbols[id].ty.as_ref().and_then(TypeInfo::element) {
                        return items_for_type(model, &elem);
                    }
                }
            }
        }
    }
    vec![]
}

// ---------------------------------------------------------------------------
// File helpers
// ---------------------------------------------------------------------------

fn file_declaration_kind(file: &Path, name: &str) -> Option<SymKind> {
    let text = std::fs::read_to_string(file).ok()?;
    let program = crate::parser::parse(&text).ok()?;
    for item in &program.items {
        match item {
            crate::ast::Item::Function(f) if f.name == name => return Some(SymKind::Function),
            crate::ast::Item::Struct(s) if s.name == name => return Some(SymKind::Struct),
            crate::ast::Item::Enum(e) if e.name == name => return Some(SymKind::Enum),
            crate::ast::Item::Interface(i) if i.name == name => return Some(SymKind::Interface),
            _ => {}
        }
    }
    None
}

fn file_function_detail(f: &crate::ast::Function) -> String {
    format_function(f, None)
}

fn declarations_in_file(file: &Path, exported_only: bool) -> Vec<CompletionItem> {
    let Ok(text) = std::fs::read_to_string(file) else {
        return vec![];
    };
    let Ok(program) = crate::parser::parse(&text) else {
        return vec![];
    };
    let mut items = Vec::new();
    for item in &program.items {
        match item {
            crate::ast::Item::Function(f) if !exported_only || f.public => {
                items.push(completion_item(&f.name, KIND_FUNCTION, &file_function_detail(f), None, "0"));
            }
            crate::ast::Item::Struct(s) if !exported_only || s.public => {
                items.push(completion_item(&s.name, KIND_STRUCT, &format!("struct {}{}", s.name, format_generics(&s.generics)), None, "0"));
            }
            crate::ast::Item::Enum(e) if !exported_only || e.public => {
                items.push(completion_item(&e.name, KIND_ENUM, &format!("enum {}{}", e.name, format_generics(&e.generics)), None, "0"));
            }
            crate::ast::Item::Interface(i) if !exported_only || i.public => {
                items.push(completion_item(&i.name, KIND_INTERFACE, &format!("interface {}{}", i.name, format_generics(&i.generics)), None, "0"));
            }
            _ => {}
        }
    }
    items
}

fn enum_variants_in_file(file: &Path, name: &str) -> Vec<CompletionItem> {
    let Ok(text) = std::fs::read_to_string(file) else {
        return vec![];
    };
    let Ok(program) = crate::parser::parse(&text) else {
        return vec![];
    };
    for item in &program.items {
        if let crate::ast::Item::Enum(e) = item {
            if e.name == name {
                return e
                    .variants
                    .iter()
                    .map(|v| completion_item(&v.name, KIND_ENUM_MEMBER, &format_variant(name, v), None, "0"))
                    .collect();
            }
        }
    }
    vec![]
}

fn file_members_of_type(file: &Path, name: &str) -> Vec<CompletionItem> {
    let Ok(text) = std::fs::read_to_string(file) else {
        return vec![];
    };
    let Ok(program) = crate::parser::parse(&text) else {
        return vec![];
    };
    let mut items = Vec::new();
    for item in &program.items {
        match item {
            crate::ast::Item::Struct(s) if s.name == name => {
                for field in &s.fields {
                    items.push(completion_item(&field.name, KIND_FIELD, &format!("{}: {}", field.name, format_type(&field.ty)), None, "0"));
                }
            }
            crate::ast::Item::Interface(i) if i.name == name => {
                for method in &i.methods {
                    items.push(completion_item(&method.name, KIND_METHOD, &format_function(method, Some(name)), None, "0"));
                }
            }
            crate::ast::Item::Impl(imp) => {
                if let crate::ast::Type::Named(target, _) = &imp.target {
                    if target.rsplit("::").next() == Some(name) {
                        for method in &imp.methods {
                            items.push(completion_item(&method.name, KIND_METHOD, &format_function(method, Some(name)), None, "0"));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    items
}

// ---------------------------------------------------------------------------
// `use` completion
// ---------------------------------------------------------------------------

fn use_completion(
    model: &DocumentModel,
    tokens: &[RawToken<'_>],
    word_start: usize,
    offset: usize,
    _root: &Option<PathBuf>,
) -> Option<Vec<CompletionItem>> {
    let use_idx = tokens
        .iter()
        .rposition(|t| t.kind == TokKind::Keyword && t.is("use") && t.start < offset)?;
    // No statement boundary between `use` and the cursor.
    if tokens[use_idx + 1..]
        .iter()
        .any(|t| (t.is(";") || t.is("{") || t.is("}")) && t.start < offset)
    {
        return None;
    }
    let prev_idx = tokens.iter().rposition(|t| t.end <= word_start);
    let trailing_dot = prev_idx.is_some_and(|i| i > use_idx && (tokens[i].is(".") || tokens[i].is("?.")));
    let scan_end = if trailing_dot { prev_idx.unwrap() } else { prev_idx.map(|i| i + 1).unwrap_or(use_idx + 1) };
    let mut segments: Vec<String> = Vec::new();
    let mut i = use_idx + 1;
    while i < scan_end {
        let token = &tokens[i];
        if token.kind == TokKind::Keyword && token.is("as") {
            return Some(vec![]);
        }
        if token.kind == TokKind::Ident {
            segments.push(token.text.to_string());
        } else if !token.is(".") {
            return None;
        }
        i += 1;
    }
    let items = use_candidates(model, &segments, trailing_dot);
    Some(items)
}

fn use_candidates(model: &DocumentModel, segments: &[String], trailing_dot: bool) -> Vec<CompletionItem> {
    if segments.is_empty() {
        if trailing_dot {
            return vec![];
        }
        let mut items = vec![completion_item("std", KIND_MODULE, "standard library", None, "0")];
        items.push(completion_item(
            &model.project.info.package_name,
            KIND_MODULE,
            "current package",
            None,
            "0",
        ));
        for dep in model.project.info.deps.keys() {
            items.push(completion_item(dep, KIND_MODULE, "dependency package", None, "0"));
        }
        return items;
    }
    let first = &segments[0];
    if first == "std" {
        if segments.len() == 1 {
            let mut items: Vec<CompletionItem> = STD_MODULES
                .iter()
                .map(|(name, doc)| completion_item(name, KIND_MODULE, &format!("std.{name}"), Some(doc), "0"))
                .collect();
            items.extend(
                std_root_exports()
                    .into_iter()
                    .map(|export| completion_item(export.name, KIND_FUNCTION, export.signature, Some(export.doc), "0")),
            );
            return items;
        }
        if segments.len() == 2 {
            let module = &segments[1];
            if STD_MODULES.iter().any(|(m, _)| m == module) {
                return items_for_std_module(module);
            }
        }
        return vec![];
    }
    let Some((source_root, entry)) = model.project.package_root(first) else {
        return vec![];
    };
    let rest = &segments[1..];
    if rest.is_empty() {
        if !trailing_dot {
            return vec![];
        }
        let mut items = Vec::new();
        if let Ok(entries) = std::fs::read_dir(&source_root) {
            let mut names: Vec<(String, bool)> = Vec::new();
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("yuz") {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                        if stem != "main" && stem != "index" {
                            names.push((stem.to_string(), false));
                        }
                    }
                } else if path.is_dir() {
                    if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                        if path.join("index.yuz").is_file()
                            || std::fs::read_dir(&path).ok().is_some_and(|mut it| {
                                it.any(|e| e.ok().is_some_and(|e| e.path().extension().and_then(|x| x.to_str()) == Some("yuz")))
                            })
                        {
                            names.push((name.to_string(), true));
                        }
                    }
                }
            }
            names.sort();
            names.dedup();
            for (name, dir) in names {
                items.push(completion_item(&name, KIND_MODULE, if dir { "module directory" } else { "module file" }, None, "0"));
            }
        }
        // Declarations in the package root entry module.
        if !model.project.has_manifest || entry.file_name().and_then(|n| n.to_str()).is_some_and(|n| n == "main.yuz" || n == "index.yuz") {
            let root_entry = entry.clone();
            if root_entry.is_file() {
                for mut item in declarations_in_file(&root_entry, true) {
                    if let Some(obj) = item.0.as_object_mut() {
                        obj.insert("sortText".into(), json!("1"));
                    }
                    items.push(item);
                }
            }
        }
        return items;
    }
    // Descend into modules: find the longest prefix that is a module file.
    for length in (1..=rest.len()).rev() {
        if let Some(file) = locate_module_file(&source_root, &rest[..length]) {
            if length == rest.len() {
                return declarations_in_file(&file, true);
            }
            // Only enum/struct declarations have members; list them if the
            // next segment is a declaration at the end of the path.
            if length + 1 == rest.len() {
                let decl = &rest[length];
                if let Some(kind) = file_declaration_kind(&file, decl) {
                    return match kind {
                        SymKind::Enum => enum_variants_in_file(&file, decl),
                        SymKind::Struct | SymKind::Interface => vec![],
                        _ => vec![],
                    };
                }
            }
            return vec![];
        }
    }
    vec![]
}

// ---------------------------------------------------------------------------
// Tolerant fallback index (used while the file has syntax errors)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct FallbackIndex {
    top: Vec<FallbackTop>,
    containers: HashMap<String, (SymKind, Vec<FallbackMember>)>,
    imports: Vec<FallbackImport>,
    locals: Vec<FallbackLocal>,
}

struct FallbackTop {
    name: String,
    kind: SymKind,
    detail: String,
}

struct FallbackMember {
    name: String,
    kind: SymKind,
    detail: String,
}

struct FallbackImport {
    alias: String,
    path: Vec<String>,
    target: ImportTarget,
}

struct FallbackLocal {
    name: String,
    ty: TypeInfo,
    detail: String,
}

fn build_fallback(model: &DocumentModel, offset: usize) -> FallbackIndex {
    let text = &model.text;
    let all = tokenize(text);
    let tokens: Vec<&RawToken<'_>> = all.iter().filter(|t| t.kind != TokKind::Comment).collect();
    let mut index = FallbackIndex::default();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i < tokens.len() {
        let token = tokens[i];
        if token.kind == TokKind::Punct {
            if token.is("{") {
                depth += 1;
            } else if token.is("}") {
                depth = depth.saturating_sub(1);
            }
            i += 1;
            continue;
        }
        if depth == 0 && token.kind == TokKind::Keyword && token.is("use") {
            let mut path = Vec::new();
            let mut alias = None;
            let mut j = i + 1;
            while j < tokens.len() && !tokens[j].is(";") {
                if tokens[j].kind == TokKind::Keyword && tokens[j].is("as") {
                    if let Some(next) = tokens.get(j + 1) {
                        if next.kind == TokKind::Ident {
                            alias = Some(next.text.to_string());
                        }
                    }
                    break;
                }
                if tokens[j].kind == TokKind::Ident {
                    path.push(tokens[j].text.to_string());
                }
                j += 1;
            }
            if let Some(last) = path.last() {
                let alias = alias.unwrap_or_else(|| last.clone());
                let target = resolve_import(&model.project, &path);
                index.imports.push(FallbackImport { alias, path, target });
            }
            i = j + 1;
            continue;
        }
        if depth == 0 && token.kind == TokKind::Keyword && matches!(token.text, "func" | "struct" | "enum" | "interface") {
            let next = tokens.get(i + 1).copied();
            let Some(next) = next else { break };
            if next.kind != TokKind::Ident {
                i += 1;
                continue;
            }
            let name = next.text.to_string();
            let (kind, detail) = match token.text {
                "func" => (SymKind::Function, format!("func {name}(...)")),
                "struct" => (SymKind::Struct, format!("struct {name}")),
                "enum" => (SymKind::Enum, format!("enum {name}")),
                _ => (SymKind::Interface, format!("interface {name}")),
            };
            index.top.push(FallbackTop { name: name.clone(), kind, detail });
            if matches!(token.text, "struct" | "enum" | "interface") {
                // Find the body opening brace.
                if let Some(open) = (i + 2..tokens.len()).find(|&j| tokens[j].is("{")) {
                    let close = matching_close(&tokens, open).unwrap_or(tokens.len().saturating_sub(1));
                    let members = parse_fallback_members(&tokens, open, close, token.text);
                    index.containers.insert(name, (kind, members));
                    i = close + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    index.locals = collect_fallback_locals(text, &tokens, offset);
    index
}

fn matching_close(tokens: &[&RawToken<'_>], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate().skip(open) {
        if token.is("{") {
            depth += 1;
        } else if token.is("}") {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(index);
            }
        }
    }
    None
}

fn parse_fallback_members(tokens: &[&RawToken<'_>], open: usize, close: usize, kind: &str) -> Vec<FallbackMember> {
    let mut members = Vec::new();
    let mut depth = 0usize;
    let mut expect = true;
    let mut in_header = false;
    let mut i = open + 1;
    while i < close {
        let token = tokens[i];
        if token.kind == TokKind::Punct {
            if token.is("{") {
                depth += 1;
                if depth == 1 {
                    in_header = false;
                }
                i += 1;
                continue;
            }
            if token.is("}") {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    expect = true;
                }
                i += 1;
                continue;
            }
            if depth == 0 && (token.is(";") || token.is(",")) {
                expect = true;
                in_header = false;
                i += 1;
                continue;
            }
            i += 1;
            continue;
        }
        if depth == 0 {
            if token.kind == TokKind::Keyword && token.is("export") {
                i += 1;
                continue;
            }
            if in_header {
                i += 1;
                continue;
            }
            if token.kind == TokKind::Keyword && token.is("func") {
                if let Some(next) = tokens.get(i + 1) {
                    if next.kind == TokKind::Ident {
                        let name = next.text.to_string();
                        members.push(FallbackMember {
                            name: name.clone(),
                            kind: SymKind::Method,
                            detail: format!("func {name}(...)"),
                        });
                    }
                }
                in_header = true;
                i += 1;
                continue;
            }
            match kind {
                "struct" if expect && token.kind == TokKind::Ident => {
                    let name = token.text.to_string();
                    let mut j = i + 1;
                    let mut type_text = String::new();
                    while j < close
                        && !(tokens[j].kind == TokKind::Punct && (tokens[j].is(";") || tokens[j].is("{") || tokens[j].is("}")))
                    {
                        if !type_text.is_empty() && tokens[j].kind == TokKind::Ident {
                            type_text.push(' ');
                        }
                        type_text.push_str(tokens[j].text);
                        j += 1;
                    }
                    members.push(FallbackMember {
                        name: name.clone(),
                        kind: SymKind::Field,
                        detail: format!("{name} {type_text}").trim().to_string(),
                    });
                    expect = false;
                    i = j;
                    continue;
                }
                "enum" if expect && token.kind == TokKind::Ident => {
                    let name = token.text.to_string();
                    members.push(FallbackMember {
                        name: name.clone(),
                        kind: SymKind::Variant,
                        detail: name,
                    });
                    expect = false;
                }
                "interface" if token.kind == TokKind::Ident && !in_header => {
                    // Interface methods are handled by `func`; ignore stray idents.
                }
                _ => {}
            }
        }
        i += 1;
    }
    members
}

fn parse_type_tokens(tokens: &[&RawToken<'_>]) -> TypeInfo {
    let mut iter = tokens.iter().peekable();
    while let Some(token) = iter.peek() {
        if token.kind == TokKind::Keyword && (token.is("ref") || token.is("var") || token.is("const")) {
            iter.next();
        } else {
            break;
        }
    }
    let Some(first) = iter.next() else {
        return TypeInfo::Unknown;
    };
    let name = first.text;
    let mut args = Vec::new();
    let mut nullable = false;
    if iter.peek().is_some_and(|t| t.is("[")) {
        iter.next();
        let mut current: Vec<&RawToken<'_>> = Vec::new();
        let mut depth = 1usize;
        for token in iter.by_ref() {
            if token.is("[") {
                depth += 1;
                current.push(token);
            } else if token.is("]") {
                depth -= 1;
                if depth == 0 {
                    break;
                }
                current.push(token);
            } else if token.is(",") && depth == 1 {
                args.push(parse_type_tokens(&current));
                current.clear();
            } else {
                current.push(token);
            }
        }
        if !current.is_empty() {
            args.push(parse_type_tokens(&current));
        }
        if name == "Array" && args.len() > 1 {
            // Drop the length argument.
            args.truncate(1);
        }
    }
    if iter.peek().is_some_and(|t| t.is("?")) {
        nullable = true;
    }
    if !is_builtin_type(name) && !name.chars().next().is_some_and(|c| c.is_uppercase()) {
        return TypeInfo::Unknown;
    }
    let ty = TypeInfo::Named(name.to_string(), args);
    if nullable {
        TypeInfo::Nullable(Box::new(ty))
    } else {
        ty
    }
}

fn collect_fallback_locals(text: &str, tokens: &[&RawToken<'_>], offset: usize) -> Vec<FallbackLocal> {
    let mut locals = Vec::new();
    // Parameters of every enclosing `func` signature whose body contains offset.
    for (i, token) in tokens.iter().enumerate() {
        if token.kind != TokKind::Keyword || !token.is("func") || token.start > offset {
            continue;
        }
        let mut open = i + 1;
        if tokens.get(open).is_some_and(|t| t.kind == TokKind::Ident) {
            open += 1;
        }
        if !tokens.get(open).is_some_and(|t| t.is("(")) {
            continue;
        }
        let Some(close) = matching_paren_tokens(tokens, open) else {
            continue;
        };
        let Some(body_open) = (close + 1..tokens.len().min(close + 40)).find(|&j| tokens[j].is("{")) else {
            continue;
        };
        let Some(body_close) = matching_close(tokens, body_open) else {
            continue;
        };
        if tokens[body_open].start <= offset && offset <= tokens[body_close].end {
            for chunk in split_top_level_commas(&tokens[open + 1..close]) {
                let mut iter = chunk.iter().copied();
                let mut first_ident = None;
                for token in iter.by_ref() {
                    if token.kind == TokKind::Keyword && token.is("ref") {
                        continue;
                    }
                    if token.kind == TokKind::Ident {
                        first_ident = Some(token);
                    }
                    break;
                }
                let Some(name_token) = first_ident else { continue };
                let type_tokens: Vec<&RawToken<'_>> = iter.collect();
                let ty = parse_type_tokens(&type_tokens);
                let detail = format!("param {}: {}", name_token.text, ty.display());
                locals.push(FallbackLocal {
                    name: name_token.text.to_string(),
                    ty,
                    detail,
                });
            }
        }
    }
    // `var` / `const` declarations before the cursor.
    for (i, token) in tokens.iter().enumerate() {
        if token.start > offset {
            break;
        }
        if token.kind == TokKind::Keyword && (token.is("var") || token.is("const")) {
            let Some(name_token) = tokens.get(i + 1).filter(|t| t.kind == TokKind::Ident) else {
                continue;
            };
            // Find `=` and the end of the statement at the same nesting level.
            let mut j = i + 2;
            let mut type_tokens = Vec::new();
            while j < tokens.len() && tokens[j].start <= offset && !tokens[j].is("=") && !tokens[j].is(";") {
                if !tokens[j].is(":") {
                    type_tokens.push(tokens[j]);
                }
                j += 1;
            }
            if j >= tokens.len() || !tokens[j].is("=") {
                continue;
            }
            let mut k = j + 1;
            let mut paren = 0i32;
            let mut bracket = 0i32;
            let mut value_tokens = Vec::new();
            while k < tokens.len() && tokens[k].start <= offset {
                let t = tokens[k];
                if t.is("(") {
                    paren += 1;
                } else if t.is(")") {
                    paren -= 1;
                } else if t.is("[") {
                    bracket += 1;
                } else if t.is("]") {
                    bracket -= 1;
                }
                if paren < 0 || bracket < 0 || (t.is(";") && paren == 0 && bracket == 0) {
                    break;
                }
                value_tokens.push(t);
                k += 1;
            }
            let mut ty = parse_type_tokens(&type_tokens);
            if matches!(ty, TypeInfo::Unknown) {
                ty = infer_simple_type(&value_tokens);
            }
            let readonly = token.is("const");
            let detail = format!(
                "{} {}: {}",
                if readonly { "const" } else { "var" },
                name_token.text,
                ty.display()
            );
            locals.push(FallbackLocal {
                name: name_token.text.to_string(),
                ty,
                detail,
            });
        }
        if token.kind == TokKind::Keyword && token.is("for") {
            if let Some(name) = tokens.get(i + 1).filter(|t| t.kind == TokKind::Ident) {
                if tokens.get(i + 2).is_some_and(|t| t.kind == TokKind::Keyword && t.is("in")) {
                    locals.push(FallbackLocal {
                        name: name.text.to_string(),
                        ty: TypeInfo::Unknown,
                        detail: format!("{}: ?", name.text),
                    });
                }
            }
        }
        if token.kind == TokKind::Keyword && token.is("catch") {
            if let Some(name) = tokens.get(i + 1).filter(|t| t.kind == TokKind::Ident) {
                locals.push(FallbackLocal {
                    name: name.text.to_string(),
                    ty: TypeInfo::named("Error"),
                    detail: format!("{}: Error", name.text),
                });
            }
        }
    }
    let _ = text;
    locals
}

fn infer_simple_type(value_tokens: &[&RawToken<'_>]) -> TypeInfo {
    let Some(first) = value_tokens.first() else {
        return TypeInfo::Unknown;
    };
    match first.kind {
        TokKind::Number => {
            if first.text.contains('.') || first.text.contains('e') || first.text.contains('E') {
                TypeInfo::named("float")
            } else {
                TypeInfo::named("int")
            }
        }
        TokKind::String => TypeInfo::named("string"),
        TokKind::Char => TypeInfo::named("char"),
        TokKind::Keyword if first.is("true") || first.is("false") => TypeInfo::named("bool"),
        TokKind::Punct if first.is("[") => TypeInfo::Named("List".into(), vec![TypeInfo::Unknown]),
        TokKind::Punct if first.is("-") => value_tokens
            .get(1)
            .map(|_| infer_simple_type(&value_tokens[1..]))
            .unwrap_or(TypeInfo::Unknown),
        TokKind::Ident => {
            if value_tokens.get(1).is_some_and(|t| t.is("{")) {
                TypeInfo::named(first.text)
            } else if value_tokens.get(1).is_some_and(|t| t.is("(")) {
                if is_builtin_type(first.text) {
                    TypeInfo::named(first.text)
                } else {
                    TypeInfo::Unknown
                }
            } else {
                TypeInfo::Unknown
            }
        }
        _ => TypeInfo::Unknown,
    }
}

fn matching_paren_tokens(tokens: &[&RawToken<'_>], open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, token) in tokens.iter().enumerate().skip(open) {
        if token.is("(") {
            depth += 1;
        } else if token.is(")") {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(index);
            }
        }
    }
    None
}

fn split_top_level_commas<'a>(tokens: &[&'a RawToken<'a>]) -> Vec<Vec<&'a RawToken<'a>>> {
    let mut chunks = vec![Vec::new()];
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut angle = 0i32;
    for &token in tokens {
        if token.is("(") {
            paren += 1;
        } else if token.is(")") {
            paren -= 1;
        } else if token.is("[") {
            bracket += 1;
        } else if token.is("]") {
            bracket -= 1;
        } else if token.is("<") {
            angle += 1;
        } else if token.is(">") {
            angle -= 1;
        }
        if token.is(",") && paren == 0 && bracket == 0 && angle == 0 {
            chunks.push(Vec::new());
        } else if let Some(last) = chunks.last_mut() {
            last.push(token);
        }
    }
    chunks.into_iter().filter(|c| !c.is_empty()).collect()
}

fn fallback_member_completion(
    model: &DocumentModel,
    fallback: &FallbackIndex,
    chain: &[(String, (usize, usize))],
    tokens: &[RawToken<'_>],
    dot_idx: usize,
    _root: &Option<PathBuf>,
) -> Option<Vec<CompletionItem>> {
    let first = &chain[0];
    if let Some(local) = fallback.locals.iter().rev().find(|l| l.name == first.0) {
        let mut ty = local.ty.clone();
        for segment in &chain[1..] {
            ty = fallback_member_type(fallback, &ty, &segment.0);
        }
        return Some(fallback_items_for_type(fallback, &ty));
    }
    if chain.len() == 1 {
        if let Some((kind, members)) = fallback.containers.get(&first.0) {
            if *kind == SymKind::Enum {
                return Some(fallback_member_items(members, "0"));
            }
        }
        if let Some(import) = fallback.imports.iter().find(|imp| imp.alias == first.0) {
            return Some(fallback_items_for_import(import, model));
        }
        if first.0 == "std" {
            let mut items: Vec<CompletionItem> = STD_MODULES
                .iter()
                .map(|(name, doc)| completion_item(name, KIND_MODULE, &format!("std.{name}"), Some(doc), "0"))
                .collect();
            items.extend(
                std_root_exports()
                    .into_iter()
                    .map(|export| completion_item(export.name, KIND_FUNCTION, export.signature, Some(export.doc), "0")),
            );
            return Some(items);
        }
    } else if first.0 == "std" && chain.len() == 2 {
        if STD_MODULES.iter().any(|(m, _)| *m == chain[1].0) {
            return Some(items_for_std_module(&chain[1].0));
        }
    }
    let _ = (tokens, dot_idx);
    Some(complex_receiver_completion(model, tokens, dot_idx))
}

fn fallback_member_type(fallback: &FallbackIndex, ty: &TypeInfo, name: &str) -> TypeInfo {
    let TypeInfo::Named(type_name, _) = ty.non_nullable() else {
        return TypeInfo::Unknown;
    };
    if let Some((_, members)) = fallback.containers.get(&type_name) {
        if let Some(member) = members.iter().find(|m| m.name == name) {
            // Parse simple type from the member detail where possible.
            if let Some(after) = member.detail.split_once(':') {
                let _ = after;
            }
            if member.kind == SymKind::Field {
                let tokens = tokenize(&member.detail);
                let part: Vec<&RawToken<'_>> = tokens.iter().skip(1).collect();
                return parse_type_tokens(&part);
            }
        }
    }
    TypeInfo::Unknown
}

fn fallback_items_for_type(fallback: &FallbackIndex, ty: &TypeInfo) -> Vec<CompletionItem> {
    let TypeInfo::Named(type_name, args) = ty.non_nullable() else {
        return vec![];
    };
    let mut seen = HashSet::new();
    let mut items = Vec::new();
    if let Some((_, members)) = fallback.containers.get(&type_name) {
        items.extend(dedup_items(fallback_member_items(members, "0"), &mut seen));
    }
    let methods: Vec<CompletionItem> = builtin_methods(&type_name)
        .into_iter()
        .map(|method| {
            let (_, detail) = builtin_method_signature(&type_name, &args, method);
            completion_item(method.name, KIND_METHOD, &detail, Some(method.doc), "1")
        })
        .collect();
    items.extend(dedup_items(methods, &mut seen));
    items
}

fn fallback_member_items(members: &[FallbackMember], sort: &str) -> Vec<CompletionItem> {
    members
        .iter()
        .map(|m| completion_item(&m.name, completion_kind(m.kind), &m.detail, None, sort))
        .collect()
}

fn fallback_items_for_import(import: &FallbackImport, model: &DocumentModel) -> Vec<CompletionItem> {
    match &import.target {
        ImportTarget::StdModule(module) => items_for_std_module(module),
        ImportTarget::StdFunction(_) => vec![],
        ImportTarget::ModuleFile(file) => declarations_in_file(file, true),
        ImportTarget::Declaration { file, name, .. } => {
            if let Some(kind) = file_declaration_kind(file, name) {
                match kind {
                    SymKind::Enum => enum_variants_in_file(file, name),
                    SymKind::Struct | SymKind::Interface => file_members_of_type(file, name),
                    _ => vec![],
                }
            } else {
                let _ = model;
                vec![]
            }
        }
        ImportTarget::Unknown => vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fallback_index_sees_imports() {
        let source = "use std.io;\nstruct Point {\n    x int;\n}\nfunc main() {\n    var point = Point { x: 1 };\n    point.\n    io.\n";
        let path = std::path::Path::new("C:/tmp/fallback.yuz");
        let model = analyze(source, path, "file:///C:/tmp/fallback.yuz");
        assert!(model.ast.is_none());
        let offset = source.find("io.\n").unwrap();
        let index = build_fallback(&model, offset);
        assert!(index.imports.iter().any(|i| i.alias == "io"));
        assert!(index.containers.contains_key("Point"));
        assert!(index.locals.iter().any(|l| l.name == "point" && l.ty.display() == "Point"));
    }
}
