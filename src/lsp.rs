//! Built-in `yuz lsp` language server (JSON-RPC over stdio).
mod analysis;
mod features;
mod format;
mod text;

use analysis::{DocumentModel, FileDiagnostic, uri_to_path};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::rc::Rc;
use text::{LineIndex, Position};
use features::TOKEN_TYPES;

const TOKEN_MODIFIERS: &[&str] = &["declaration", "readonly", "defaultLibrary", "static"];

#[derive(Clone)]
struct DocState {
    uri: String,
    path: PathBuf,
    text: String,
    version: Option<i64>,
}

struct Server {
    docs: HashMap<String, DocState>,
    models: HashMap<String, Rc<DocumentModel>>,
    root: Option<PathBuf>,
    shutdown: bool,
    exit_requested: bool,
    extra_diag_uris: HashSet<String>,
}

impl Server {
    fn new() -> Self {
        Self {
            docs: HashMap::new(),
            models: HashMap::new(),
            root: None,
            shutdown: false,
            exit_requested: false,
            extra_diag_uris: HashSet::new(),
        }
    }

    fn model(&mut self, uri: &str) -> Option<Rc<DocumentModel>> {
        if let Some(model) = self.models.get(uri) {
            return Some(model.clone());
        }
        let doc = self.docs.get(uri)?.clone();
        let model = Rc::new(analysis::analyze(&doc.text, &doc.path, &doc.uri));
        self.models.insert(uri.to_string(), model.clone());
        Some(model)
    }

    fn publish_diagnostics(&mut self, uri: &str, out: &mut Vec<Value>) {
        let Some(doc) = self.docs.get(uri).cloned() else {
            return;
        };
        let diags = analysis::diagnostics(&doc.text, &doc.path, &doc.uri);
        let mut grouped: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        for diag in diags {
            grouped
                .entry(diag.uri.clone())
                .or_default()
                .push(diag_to_json(&diag));
        }
        let current = grouped.remove(uri).unwrap_or_default();
        out.push(publish_notification(uri, current));
        let new_extras: HashSet<String> = grouped.keys().cloned().collect();
        for (target, items) in grouped {
            if target == uri {
                continue;
            }
            out.push(publish_notification(&target, items));
        }
        let stale: Vec<String> = self
            .extra_diag_uris
            .iter()
            .filter(|old| !new_extras.contains(*old) && old.as_str() != uri)
            .cloned()
            .collect();
        for old in stale {
            self.extra_diag_uris.remove(&old);
            if !self.docs.contains_key(&old) {
                out.push(publish_notification(&old, vec![]));
            }
        }
        for extra in new_extras {
            self.extra_diag_uris.insert(extra);
        }
    }

    fn handle(&mut self, message: Value) -> Vec<Value> {
        let mut out = Vec::new();
        let method = message
            .get("method")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let id = message.get("id").cloned();
        let params = message.get("params").cloned().unwrap_or(Value::Null);

        if let Some(id) = id {
            if method == "exit" {
                self.exit_requested = true;
                return out;
            }
            let result = self.request(&method, &params, &mut out);
            match result {
                Ok(result) => out.insert(
                    0,
                    json!({ "jsonrpc": "2.0", "id": id, "result": result }),
                ),
                Err((code, message)) => out.insert(
                    0,
                    json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "error": { "code": code, "message": message }
                    }),
                ),
            }
            return out;
        }

        match method.as_str() {
            "initialized" => {}
            "exit" => {
                self.exit_requested = true;
            }
            "textDocument/didOpen" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentItem,
                }
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct TextDocumentItem {
                    uri: String,
                    #[serde(default)]
                    version: Option<i64>,
                    text: String,
                }
                if let Ok(params) = serde_json::from_value::<Params>(params) {
                    let item = params.text_document;
                    let path = uri_to_path(&item.uri);
                    self.docs.insert(
                        item.uri.clone(),
                        DocState {
                            uri: item.uri.clone(),
                            path,
                            text: item.text,
                            version: item.version,
                        },
                    );
                    self.models.remove(&item.uri);
                    self.publish_diagnostics(&item.uri, &mut out);
                }
            }
            "textDocument/didChange" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: VersionedIdentifier,
                    content_changes: Vec<Change>,
                }
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct VersionedIdentifier {
                    uri: String,
                    #[serde(default)]
                    version: Option<i64>,
                }
                #[derive(Deserialize)]
                struct Change {
                    text: String,
                }
                if let Ok(params) = serde_json::from_value::<Params>(params) {
                    let uri = params.text_document.uri;
                    if let Some(change) = params.content_changes.last() {
                        if let Some(doc) = self.docs.get_mut(&uri) {
                            doc.text = change.text.clone();
                            doc.version = params.text_document.version;
                            self.models.remove(&uri);
                            self.publish_diagnostics(&uri, &mut out);
                        }
                    }
                }
            }
            "textDocument/didSave" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentIdentifier,
                    #[serde(default)]
                    text: Option<String>,
                }
                if let Ok(params) = serde_json::from_value::<Params>(params) {
                    let uri = params.text_document.uri;
                    if let Some(doc) = self.docs.get_mut(&uri) {
                        if let Some(text) = params.text {
                            doc.text = text;
                        }
                        self.models.remove(&uri);
                    }
                    // Saving one file may fix diagnostics in other open files.
                    let uris: Vec<String> = self.docs.keys().cloned().collect();
                    let mut published = HashSet::new();
                    let target = uri.clone();
                    if self.docs.contains_key(&target) {
                        self.publish_diagnostics(&target, &mut out);
                        published.insert(target);
                    }
                    for open in uris {
                        if !published.contains(&open) {
                            self.publish_diagnostics(&open, &mut out);
                        }
                    }
                }
            }
            "textDocument/didClose" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentIdentifier,
                }
                if let Ok(params) = serde_json::from_value::<Params>(params) {
                    let uri = params.text_document.uri;
                    self.docs.remove(&uri);
                    self.models.remove(&uri);
                    self.extra_diag_uris.remove(&uri);
                    out.push(publish_notification(&uri, vec![]));
                }
            }
            "textDocument/didChangeWatchedFiles" | "$/cancelRequest" | "$/setTrace" => {}
            _ => {}
        }
        out
    }

    fn request(&mut self, method: &str, params: &Value, _out: &mut Vec<Value>) -> Result<Value, (i64, String)> {
        match method {
            "initialize" => self.initialize(params),
            "shutdown" => {
                self.shutdown = true;
                Ok(Value::Null)
            }
            "textDocument/completion" => {
                let (uri, position) = text_position(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, position);
                let items: Vec<Value> = features::completion(&model, offset, &self.root)
                    .into_iter()
                    .map(|item| item.into_json())
                    .collect();
                Ok(json!({ "isIncomplete": false, "items": items }))
            }
            "textDocument/hover" => {
                let (uri, position) = text_position(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, position);
                match features::hover(&model, offset) {
                    Some(value) => Ok(value),
                    None => Ok(Value::Null),
                }
            }
            "textDocument/definition" => {
                let (uri, position) = text_position(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, position);
                match features::definition(&model, offset) {
                    Some(location) => Ok(serde_json::to_value(location).unwrap_or(Value::Null)),
                    None => Ok(Value::Null),
                }
            }
            "textDocument/references" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentIdentifier,
                    position: Position,
                    #[serde(default)]
                    context: ReferenceContext,
                }
                #[derive(Deserialize)]
                struct ReferenceContext {
                    #[serde(default = "default_true", rename = "includeDeclaration")]
                    include_declaration: bool,
                }
                impl Default for ReferenceContext {
                    fn default() -> Self {
                        Self { include_declaration: true }
                    }
                }
                let params: Params = serde_json::from_value(params.clone()).map_err(|e| (-32602, e.to_string()))?;
                let uri = params.text_document.uri;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, params.position);
                let locations = features::references(&model, offset, params.context.include_declaration);
                Ok(serde_json::to_value(locations).unwrap_or(Value::Null))
            }
            "textDocument/documentSymbol" => {
                let uri = text_document_uri(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                Ok(Value::Array(features::document_symbols(&model)))
            }
            "textDocument/prepareRename" => {
                let (uri, position) = text_position(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, position);
                match features::prepare_rename(&model, offset) {
                    Some((range, placeholder)) => Ok(json!({ "range": range, "placeholder": placeholder })),
                    None => Ok(Value::Null),
                }
            }
            "textDocument/rename" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentIdentifier,
                    position: Position,
                    new_name: String,
                }
                let params: Params = serde_json::from_value(params.clone()).map_err(|e| (-32602, e.to_string()))?;
                let uri = params.text_document.uri;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let index = LineIndex::new(&model.text);
                let offset = index.offset(&model.text, params.position);
                if !is_valid_identifier(&params.new_name) {
                    return Ok(Value::Null);
                }
                match features::rename(&model, offset, &params.new_name) {
                    Some(changes) => {
                        let mut map = serde_json::Map::new();
                        for (uri, edits) in changes {
                            map.insert(uri, Value::Array(edits));
                        }
                        Ok(json!({ "changes": Value::Object(map) }))
                    }
                    None => Ok(Value::Null),
                }
            }
            "textDocument/formatting" => {
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct Params {
                    text_document: TextDocumentIdentifier,
                    #[serde(default)]
                    options: FormatOptions,
                }
                #[derive(Deserialize)]
                #[serde(rename_all = "camelCase")]
                struct FormatOptions {
                    #[serde(default = "default_tab_size")]
                    tab_size: u32,
                    #[serde(default = "default_true")]
                    insert_spaces: bool,
                }
                impl Default for FormatOptions {
                    fn default() -> Self {
                        Self { tab_size: 4, insert_spaces: true }
                    }
                }
                let params: Params = serde_json::from_value(params.clone()).map_err(|e| (-32602, e.to_string()))?;
                let uri = params.text_document.uri;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let unit = if params.options.insert_spaces {
                    " ".repeat(params.options.tab_size.max(1) as usize)
                } else {
                    "\t".into()
                };
                let formatted = format::format_source(&model.text, &unit);
                if formatted == model.text {
                    return Ok(Value::Array(vec![]));
                }
                let index = LineIndex::new(&model.text);
                let range = index.range(&model.text, 0, model.text.len());
                Ok(json!([{ "range": range, "newText": formatted }]))
            }
            "textDocument/semanticTokens/full" => {
                let uri = text_document_uri(params)?;
                let model = self
                    .model(&uri)
                    .ok_or_else(|| (-32602, "document is not open".into()))?;
                let data = features::semantic_tokens(&model);
                Ok(json!({ "data": data }))
            }
            _ => Err((-32601, format!("method not found: {method}"))),
        }
    }

    fn initialize(&mut self, params: &Value) -> Result<Value, (i64, String)> {
        let root_uri = params
            .get("rootUri")
            .and_then(Value::as_str)
            .map(str::to_string)
            .or_else(|| {
                params
                    .get("rootPath")
                    .and_then(Value::as_str)
                    .map(str::to_string)
            })
            .or_else(|| {
                params
                    .get("workspaceFolders")
                    .and_then(Value::as_array)
                    .and_then(|folders| folders.first())
                    .and_then(|folder| folder.get("uri"))
                    .and_then(Value::as_str)
                    .map(str::to_string)
            });
        if let Some(uri) = root_uri {
            self.root = if uri.starts_with("file://") {
                Some(uri_to_path(&uri))
            } else {
                Some(PathBuf::from(uri))
            };
        }
        Ok(json!({
            "capabilities": {
                "textDocumentSync": {
                    "openClose": true,
                    "change": 1,
                    "save": { "includeText": true }
                },
                "completionProvider": {
                    "triggerCharacters": ["."],
                    "resolveProvider": false
                },
                "hoverProvider": true,
                "definitionProvider": true,
                "referencesProvider": true,
                "documentSymbolProvider": true,
                "renameProvider": { "prepareProvider": true },
                "documentFormattingProvider": true,
                "semanticTokensProvider": {
                    "legend": {
                        "tokenTypes": TOKEN_TYPES,
                        "tokenModifiers": TOKEN_MODIFIERS
                    },
                    "full": true
                }
            },
            "serverInfo": {
                "name": "yuz-lsp",
                "version": env!("CARGO_PKG_VERSION")
            }
        }))
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct TextDocumentIdentifier {
    uri: String,
}

fn default_true() -> bool {
    true
}
fn default_tab_size() -> u32 {
    4
}

fn text_document_uri(params: &Value) -> Result<String, (i64, String)> {
    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase")]
    struct Params {
        text_document: TextDocumentIdentifier,
    }
    serde_json::from_value::<Params>(params.clone())
        .map(|p| p.text_document.uri)
        .map_err(|e| (-32602, e.to_string()))
}

fn text_position(params: &Value) -> Result<(String, Position), (i64, String)> {
    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase")]
    struct Params {
        text_document: TextDocumentIdentifier,
        position: Position,
    }
    let parsed: Params =
        serde_json::from_value(params.clone()).map_err(|e| (-32602, e.to_string()))?;
    Ok((parsed.text_document.uri, parsed.position))
}

fn is_valid_identifier(name: &str) -> bool {
    if name.is_empty() || text::is_keyword(name) {
        return false;
    }
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first == '_' || first.is_alphabetic()) && chars.all(|c| c == '_' || c.is_alphanumeric())
}

fn diag_to_json(diag: &FileDiagnostic) -> Value {
    json!({
        "range": diag.range,
        "severity": diag.severity,
        "source": "yuz",
        "message": diag.message
    })
}

fn publish_notification(uri: &str, diagnostics: Vec<Value>) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": { "uri": uri, "diagnostics": diagnostics }
    })
}

// ---------------------------------------------------------------------------
// Transport
// ---------------------------------------------------------------------------

fn read_message<R: BufRead>(reader: &mut R) -> io::Result<Option<Value>> {
    let mut length: Option<usize> = None;
    loop {
        let mut line = String::new();
        let read = reader.read_line(&mut line)?;
        if read == 0 {
            return Ok(None);
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if length.is_some() {
                break;
            }
            continue;
        }
        if let Some((name, value)) = trimmed.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse::<usize>().ok();
            }
        }
    }
    let Some(length) = length else {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length"));
    };
    let mut body = vec![0u8; length];
    reader.read_exact(&mut body)?;
    let value = serde_json::from_slice(&body)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
    Ok(Some(value))
}

fn write_message<W: Write>(writer: &mut W, value: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(value).map_err(|e| io::Error::other(e.to_string()))?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}

/// Run the JSON-RPC server on stdin/stdout. Returns the process exit code.
pub fn run_stdio() -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    let mut server = Server::new();
    loop {
        match read_message(&mut reader) {
            Ok(Some(message)) => {
                let responses = server.handle(message);
                for response in responses {
                    if write_message(&mut writer, &response).is_err() {
                        return 1;
                    }
                }
                if server.exit_requested {
                    return if server.shutdown { 0 } else { 1 };
                }
            }
            Ok(None) => return if server.shutdown { 0 } else { 0 },
            Err(error) => {
                eprintln!("yuz lsp: {error}");
                return 1;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn open(server: &mut Server, uri: &str, text: &str) -> Vec<Value> {
        server.handle(json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": { "uri": uri, "languageId": "yuz", "version": 1, "text": text }
            }
        }))
    }

    fn request(server: &mut Server, id: i64, method: &str, params: Value) -> Value {
        let responses = server.handle(json!({
            "jsonrpc": "2.0", "id": id, "method": method, "params": params
        }));
        responses
            .into_iter()
            .find(|v| v.get("id") == Some(&json!(id)))
            .expect("response")
    }

    #[test]
    fn protocol_lifecycle_and_diagnostics() {
        let mut server = Server::new();
        let init = request(&mut server, 1, "initialize", json!({}));
        assert!(init["result"]["capabilities"]["hoverProvider"] == json!(true));
        let uri = "file:///C%3A/tmp/lsp-test/main.yuz";
        let out = open(&mut server, uri, "func main() { var x = ; }");
        assert!(out.iter().any(|v| v["method"] == "textDocument/publishDiagnostics"));
        let hover = request(
            &mut server,
            2,
            "textDocument/hover",
            json!({ "textDocument": { "uri": uri }, "position": { "line": 0, "character": 4 } }),
        );
        assert!(hover["result"].is_null() || hover["result"]["contents"].is_object());
        let shutdown = request(&mut server, 3, "shutdown", Value::Null);
        assert!(shutdown["result"].is_null());
        server.handle(json!({ "jsonrpc": "2.0", "method": "exit" }));
        assert!(server.exit_requested);
    }

    #[test]
    fn semantic_tokens_hover_definition_rename_document() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/sample.yuz";
        let source = "struct Point {\n    x int;\n    y int;\n    func sum() int {\n        return this.x + this.y;\n    }\n}\nfunc add(a int, b int) int {\n    return a + b;\n}\nfunc main() {\n    var point = Point { x: 1, y: 2 };\n    var total = add(point.sum(), 3);\n    point.x = 5;\n}\n";
        let diagnostics = open(&mut server, uri, source);
        let publish = diagnostics
            .iter()
            .find(|v| v["method"] == "textDocument/publishDiagnostics")
            .unwrap();
        assert_eq!(publish["params"]["diagnostics"], json!([]));
        let tokens = request(
            &mut server,
            1,
            "textDocument/semanticTokens/full",
            json!({ "textDocument": { "uri": uri } }),
        );
        assert!(!tokens["result"]["data"].as_array().unwrap().is_empty());
        let hover = request(
            &mut server,
            2,
            "textDocument/hover",
            json!({ "textDocument": { "uri": uri }, "position": { "line": 11, "character": 8 } }),
        );
        let text = hover["result"]["contents"]["value"].as_str().unwrap_or("");
        assert!(text.contains("var point: Point"), "{text}");
        // point.x on line 13: definition goes to field declaration on line 1.
        let definition = request(
            &mut server,
            3,
            "textDocument/definition",
            json!({ "textDocument": { "uri": uri }, "position": { "line": 13, "character": 10 } }),
        );
        assert_eq!(definition["result"]["range"]["start"]["line"], json!(1));
        let rename = request(
            &mut server,
            4,
            "textDocument/rename",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 9 },
                "newName": "sum"
            }),
        );
        let edits = rename["result"]["changes"][uri].as_array().unwrap();
        assert!(edits.len() >= 2, "{rename}");
        let symbols = request(
            &mut server,
            5,
            "textDocument/documentSymbol",
            json!({ "textDocument": { "uri": uri } }),
        );
        let names: Vec<&str> = symbols["result"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s["name"].as_str().unwrap())
            .collect();
        assert_eq!(names, vec!["Point", "add", "main"]);
    }

    fn completion_labels(server: &mut Server, uri: &str, line: u32, character: u32) -> Vec<String> {
        let response = request(
            server,
            99,
            "textDocument/completion",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": line, "character": character }
            }),
        );
        response["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap().to_string())
            .collect()
    }

    #[test]
    fn completion_members_locals_imports_and_use_paths() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/complete.yuz";
        let source = "use std.io;\nuse std.string as text;\n\nstruct Point {\n    x int;\n    y int;\n    func sum() int {\n        return this.x + this.y;\n    }\n}\n\nfunc main() {\n    var point = Point { x: 1, y: 2 };\n    point.x;\n    var values = [1, 2, 3];\n    values.len();\n    io.print(\"hi\");\n    text.trim(\" a \");\n}\n";
        open(&mut server, uri, source);
        // Between `.` and `x` on line 13 (0-based): AST-based member completion.
        let labels = completion_labels(&mut server, uri, 13, 10);
        assert!(labels.contains(&"x".into()), "{labels:?}");
        assert!(labels.contains(&"y".into()), "{labels:?}");
        assert!(labels.contains(&"sum".into()), "{labels:?}");
        // After `values.` on line 15.
        let labels = completion_labels(&mut server, uri, 15, 11);
        assert!(labels.contains(&"len".into()), "{labels:?}");
        assert!(labels.contains(&"push".into()), "{labels:?}");
        // `io.` on line 16.
        let labels = completion_labels(&mut server, uri, 16, 7);
        assert!(labels.contains(&"println".into()), "{labels:?}");
        assert!(labels.contains(&"print".into()), "{labels:?}");
        // `text.` alias on line 17.
        let labels = completion_labels(&mut server, uri, 17, 9);
        assert!(labels.contains(&"trim".into()), "{labels:?}");
        assert!(labels.contains(&"split".into()), "{labels:?}");
        // Locals and keywords in general position (line 15 indentation).
        let labels = completion_labels(&mut server, uri, 15, 4);
        assert!(labels.contains(&"point".into()), "{labels:?}");
        assert!(labels.contains(&"values".into()), "{labels:?}");
        assert!(labels.contains(&"struct".into()), "{labels:?}");
        assert!(labels.contains(&"Error".into()), "{labels:?}");
    }

    #[test]
    fn completion_while_editing_with_syntax_errors() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/typing.yuz";
        let source = "use std.io;\nstruct Point {\n    x int;\n    y int;\n    func sum() int {\n        return this.x + this.y;\n    }\n}\nfunc main() {\n    var point = Point { x: 1, y: 2 };\n    point.\n    io.\n    var done = 1;\n    \n";
        open(&mut server, uri, source);
        let labels = completion_labels(&mut server, uri, 10, 10);
        assert!(labels.contains(&"x".into()), "{labels:?}");
        assert!(labels.contains(&"y".into()), "{labels:?}");
        assert!(labels.contains(&"sum".into()), "{labels:?}");
        let labels = completion_labels(&mut server, uri, 11, 7);
        assert!(labels.contains(&"println".into()), "{labels:?}");
        let labels = completion_labels(&mut server, uri, 13, 4);
        assert!(labels.contains(&"point".into()), "{labels:?}");
        assert!(labels.contains(&"done".into()), "{labels:?}");
        assert!(labels.contains(&"struct".into()), "{labels:?}");
    }

    #[test]
    fn use_path_completion() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/use.yuz";
        let source = "use std.\nuse std.string.\nfunc main() {}\n";
        open(&mut server, uri, source);
        let labels = completion_labels(&mut server, uri, 0, 9);
        assert!(labels.contains(&"io".into()), "{labels:?}");
        assert!(labels.contains(&"string".into()), "{labels:?}");
        assert!(labels.contains(&"math".into()), "{labels:?}");
        let labels = completion_labels(&mut server, uri, 1, 17);
        assert!(labels.contains(&"trim".into()), "{labels:?}");
        assert!(labels.contains(&"join".into()), "{labels:?}");
    }

    #[test]
    fn diagnostics_semantic_and_formatting_edit() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/format.yuz";
        let source = "func main(){var x=1;var y=unknownName(x);}\n";
        let out = open(&mut server, uri, source);
        let publish = out
            .iter()
            .find(|v| v["method"] == "textDocument/publishDiagnostics")
            .unwrap();
        let diags = publish["params"]["diagnostics"].as_array().unwrap();
        assert_eq!(diags.len(), 1, "{publish}");
        assert!(diags[0]["message"].as_str().unwrap().contains("unknownName"));
        assert_eq!(diags[0]["range"]["start"]["line"], json!(0));
        let formatted = request(
            &mut server,
            1,
            "textDocument/formatting",
            json!({
                "textDocument": { "uri": uri },
                "options": { "tabSize": 4, "insertSpaces": true }
            }),
        );
        let edits = formatted["result"].as_array().unwrap();
        assert_eq!(edits.len(), 1);
        let new_text = edits[0]["newText"].as_str().unwrap();
        assert!(new_text.starts_with("func main() {\n    var x = 1;\n"), "{new_text}");
        assert!(new_text.ends_with("\n"));
    }

    #[test]
    fn references_and_prepare_rename() {
        let mut server = Server::new();
        let uri = "file:///tmp/lsp-test/refs.yuz";
        let source = "func add(a int, b int) int {\n    return a + b;\n}\nfunc main() {\n    var total = add(1, 2);\n    var other = add(total, 3);\n}\n";
        open(&mut server, uri, source);
        let refs = request(
            &mut server,
            1,
            "textDocument/references",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": 5 },
                "context": { "includeDeclaration": true }
            }),
        );
        assert_eq!(refs["result"].as_array().unwrap().len(), 3);
        let prepare = request(
            &mut server,
            2,
            "textDocument/prepareRename",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": 5 }
            }),
        );
        assert_eq!(prepare["result"]["placeholder"], json!("add"));
        let bad_rename = request(
            &mut server,
            3,
            "textDocument/rename",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": 5 },
                "newName": "func"
            }),
        );
        assert!(bad_rename["result"].is_null());
    }

    #[test]
    fn module_project_diagnostics_and_definition() {
        let dir = std::env::temp_dir().join(format!("yuz-lsp-test-{}", std::process::id()));
        let src = dir.join("src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(dir.join("yuz.toml"), "[package]\nname = \"app\"\n").unwrap();
        std::fs::write(src.join("config.yuz"), "export func answer() int32 {\n    return 42;\n}\n").unwrap();
        let main_path = src.join("main.yuz");
        let main_text = "use std.io;\nuse app.config.answer;\nfunc main() {\n    io.println(answer());\n}\n";
        std::fs::write(&main_path, main_text).unwrap();
        let mut server = Server::new();
        let uri = analysis::path_to_uri(&main_path);
        let out = open(&mut server, &uri, main_text);
        let publish = out
            .iter()
            .find(|v| v["method"] == "textDocument/publishDiagnostics" && v["params"]["uri"] == json!(uri))
            .unwrap();
        assert_eq!(publish["params"]["diagnostics"], json!([]), "{publish}");
        let def = request(
            &mut server,
            1,
            "textDocument/definition",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 16 }
            }),
        );
        let location = &def["result"];
        assert!(location["uri"].as_str().unwrap().contains("config.yuz"), "{location}");
        assert_eq!(location["range"]["start"]["line"], json!(0));
        let refs = request(
            &mut server,
            2,
            "textDocument/references",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 16 },
                "context": { "includeDeclaration": true }
            }),
        );
        let list = refs["result"].as_array().unwrap();
        assert!(list.len() >= 3, "{refs}");
        assert!(list.iter().any(|loc| loc["uri"].as_str().unwrap().contains("config.yuz")));
        let prepare = request(
            &mut server,
            3,
            "textDocument/prepareRename",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 16 }
            }),
        );
        assert_eq!(prepare["result"]["placeholder"], json!("answer"));
        let rename = request(
            &mut server,
            4,
            "textDocument/rename",
            json!({
                "textDocument": { "uri": uri },
                "position": { "line": 3, "character": 16 },
                "newName": "answer2"
            }),
        );
        let changes = rename["result"]["changes"].as_object().unwrap();
        assert_eq!(changes.len(), 2, "{rename}");
        let config_uri = changes.keys().find(|u| u.contains("config.yuz")).unwrap().clone();
        let main_edits = &changes[&uri];
        assert_eq!(main_edits.as_array().unwrap().len(), 2, "{rename}");
        assert_eq!(changes[&config_uri].as_array().unwrap().len(), 1, "{rename}");
        // Rename from the declaration side must update importers as well.
        let config_text = std::fs::read_to_string(src.join("config.yuz")).unwrap();
        open(&mut server, &config_uri, &config_text);
        let rename_decl = request(
            &mut server,
            5,
            "textDocument/rename",
            json!({
                "textDocument": { "uri": config_uri },
                "position": { "line": 0, "character": 12 },
                "newName": "answer2"
            }),
        );
        let decl_changes = rename_decl["result"]["changes"].as_object().unwrap();
        assert_eq!(decl_changes.len(), 2, "{rename_decl}");
        assert_eq!(decl_changes[&config_uri].as_array().unwrap().len(), 1, "{rename_decl}");
        assert_eq!(decl_changes[&uri].as_array().unwrap().len(), 2, "{rename_decl}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
