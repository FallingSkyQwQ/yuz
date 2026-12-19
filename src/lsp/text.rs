//! Text utilities, LSP positions and tolerant scanning shared by the server.
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}
impl Position {
    pub fn new(line: u32, character: u32) -> Self {
        Self { line, character }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}
impl Range {
    pub fn new(start: Position, end: Position) -> Self {
        Self { start, end }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Location {
    pub uri: String,
    pub range: Range,
}

/// Maps byte offsets to LSP UTF-16 positions and back.
#[derive(Debug, Clone)]
pub struct LineIndex {
    starts: Vec<usize>,
}

impl LineIndex {
    pub fn new(text: &str) -> Self {
        let mut starts = vec![0usize];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i + 1);
            }
        }
        Self { starts }
    }

    pub fn position(&self, text: &str, offset: usize) -> Position {
        let offset = clamp_boundary(text, offset.min(text.len()));
        let line = match self.starts.binary_search(&offset) {
            Ok(index) => index,
            Err(index) => index.saturating_sub(1),
        };
        let start = self.starts.get(line).copied().unwrap_or(0);
        let character = text
            .get(start..offset)
            .map(|s| s.encode_utf16().count())
            .unwrap_or(0);
        Position::new(line as u32, character as u32)
    }

    pub fn offset(&self, text: &str, position: Position) -> usize {
        let line = position.line as usize;
        let Some(&start) = self.starts.get(line) else {
            return text.len();
        };
        let end = self
            .starts
            .get(line + 1)
            .copied()
            .unwrap_or(text.len())
            .min(text.len());
        let mut units = 0u32;
        let mut offset = start;
        for ch in text[start..end].chars() {
            if units >= position.character {
                break;
            }
            let next = units + ch.len_utf16() as u32;
            if next > position.character {
                break;
            }
            units = next;
            offset += ch.len_utf8();
        }
        offset
    }

    pub fn range(&self, text: &str, start: usize, end: usize) -> Range {
        Range::new(self.position(text, start), self.position(text, end))
    }
}

pub fn clamp_boundary(text: &str, mut offset: usize) -> usize {
    offset = offset.min(text.len());
    while offset > 0 && !text.is_char_boundary(offset) {
        offset -= 1;
    }
    offset
}

pub fn utf16_len(text: &str, start: usize, end: usize) -> u32 {
    text.get(start..end)
        .map(|s| s.encode_utf16().count() as u32)
        .unwrap_or(0)
}

pub const KEYWORDS: &[&str] = &[
    "func",
    "const",
    "var",
    "use",
    "export",
    "as",
    "struct",
    "enum",
    "impl",
    "interface",
    "for",
    "in",
    "this",
    "ref",
    "throws",
    "throw",
    "try",
    "catch",
    "null",
    "true",
    "false",
    "return",
    "if",
    "else",
    "while",
    "loop",
    "break",
    "continue",
    "switch",
    "case",
    "default",
    "parallel",
    "defer",
    "spawn",
];

pub fn is_keyword(word: &str) -> bool {
    KEYWORDS.contains(&word)
}

pub const BUILTIN_TYPES: &[&str] = &[
    "int", "float", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64",
    "float32", "float64", "bool", "string", "char", "List", "Array", "View", "Weak", "Task",
    "Error",
];

pub fn is_builtin_type(name: &str) -> bool {
    BUILTIN_TYPES.contains(&name)
}

pub fn is_primitive_type(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "float"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "float32"
            | "float64"
            | "bool"
            | "string"
            | "char"
    )
}

#[derive(Debug, Clone, Copy)]
pub struct StdExport {
    pub module: Option<&'static str>,
    pub name: &'static str,
    pub signature: &'static str,
    pub doc: &'static str,
}

pub const STD_MODULES: &[(&str, &str)] = &[
    ("io", "Console input/output"),
    ("math", "Mathematical functions"),
    ("string", "Unicode string operations"),
    ("fs", "File system access"),
    ("resource", "Embedded project resources"),
];

pub const STD_EXPORTS: &[StdExport] = &[
    StdExport {
        module: Some("io"),
        name: "print",
        signature: "io.print(value any)",
        doc: "Write a value to standard output without a newline.",
    },
    StdExport {
        module: Some("io"),
        name: "println",
        signature: "io.println(value any)",
        doc: "Write a value to standard output followed by a newline.",
    },
    StdExport {
        module: Some("io"),
        name: "eprint",
        signature: "io.eprint(value any)",
        doc: "Write a value to standard error without a newline.",
    },
    StdExport {
        module: Some("io"),
        name: "eprintln",
        signature: "io.eprintln(value any)",
        doc: "Write a value to standard error followed by a newline.",
    },
    StdExport {
        module: Some("io"),
        name: "flush",
        signature: "io.flush()",
        doc: "Flush standard output and standard error.",
    },
    StdExport {
        module: Some("io"),
        name: "readLine",
        signature: "io.readLine() string? throws",
        doc: "Read one line from standard input, stripping its line ending. Returns null at EOF.",
    },
    StdExport {
        module: Some("io"),
        name: "readText",
        signature: "io.readText() string throws",
        doc: "Read all remaining UTF-8 text from standard input. May throw.",
    },
    StdExport {
        module: Some("math"),
        name: "abs",
        signature: "math.abs(x T) T",
        doc: "Absolute value; preserves the input numeric type.",
    },
    StdExport {
        module: Some("math"),
        name: "sqrt",
        signature: "math.sqrt(x numeric) float64",
        doc: "Square root.",
    },
    StdExport {
        module: Some("math"),
        name: "min",
        signature: "math.min(a T, b T) T",
        doc: "Minimum of two values with the same numeric type.",
    },
    StdExport {
        module: Some("math"),
        name: "max",
        signature: "math.max(a T, b T) T",
        doc: "Maximum of two values with the same numeric type.",
    },
    StdExport {
        module: Some("math"),
        name: "floor",
        signature: "math.floor(x numeric) float64",
        doc: "Largest integer not greater than x.",
    },
    StdExport {
        module: Some("math"),
        name: "ceil",
        signature: "math.ceil(x numeric) float64",
        doc: "Smallest integer not less than x.",
    },
    StdExport {
        module: Some("math"),
        name: "round",
        signature: "math.round(x numeric) float64",
        doc: "Round to nearest, ties away from zero.",
    },
    StdExport {
        module: Some("math"),
        name: "pow",
        signature: "math.pow(base numeric, exp numeric) float64",
        doc: "Raise base to the power exp.",
    },
    StdExport {
        module: Some("math"),
        name: "sin",
        signature: "math.sin(x numeric) float64",
        doc: "Sine in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "cos",
        signature: "math.cos(x numeric) float64",
        doc: "Cosine in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "tan",
        signature: "math.tan(x numeric) float64",
        doc: "Tangent in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "asin",
        signature: "math.asin(x numeric) float64",
        doc: "Arcsine in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "acos",
        signature: "math.acos(x numeric) float64",
        doc: "Arccosine in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "atan",
        signature: "math.atan(x numeric) float64",
        doc: "Arctangent in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "atan2",
        signature: "math.atan2(y numeric, x numeric) float64",
        doc: "Four-quadrant arctangent of y/x in radians.",
    },
    StdExport {
        module: Some("math"),
        name: "exp",
        signature: "math.exp(x numeric) float64",
        doc: "e raised to x.",
    },
    StdExport {
        module: Some("math"),
        name: "log",
        signature: "math.log(x numeric) float64",
        doc: "Natural logarithm.",
    },
    StdExport {
        module: Some("math"),
        name: "log10",
        signature: "math.log10(x numeric) float64",
        doc: "Base-10 logarithm.",
    },
    StdExport {
        module: Some("math"),
        name: "log2",
        signature: "math.log2(x numeric) float64",
        doc: "Base-2 logarithm.",
    },
    StdExport {
        module: Some("math"),
        name: "sinh",
        signature: "math.sinh(x numeric) float64",
        doc: "Hyperbolic sine.",
    },
    StdExport {
        module: Some("math"),
        name: "cosh",
        signature: "math.cosh(x numeric) float64",
        doc: "Hyperbolic cosine.",
    },
    StdExport {
        module: Some("math"),
        name: "tanh",
        signature: "math.tanh(x numeric) float64",
        doc: "Hyperbolic tangent.",
    },
    StdExport {
        module: Some("math"),
        name: "trunc",
        signature: "math.trunc(x numeric) float64",
        doc: "Integer part of x, rounding toward zero.",
    },
    StdExport {
        module: Some("math"),
        name: "isFinite",
        signature: "math.isFinite(x numeric) bool",
        doc: "Whether x is finite.",
    },
    StdExport {
        module: Some("math"),
        name: "isNaN",
        signature: "math.isNaN(x numeric) bool",
        doc: "Whether x is NaN.",
    },
    StdExport {
        module: Some("string"),
        name: "contains",
        signature: "string.contains(s string, part string) bool",
        doc: "Whether s contains part (literal match).",
    },
    StdExport {
        module: Some("string"),
        name: "startsWith",
        signature: "string.startsWith(s string, prefix string) bool",
        doc: "Whether s begins with prefix.",
    },
    StdExport {
        module: Some("string"),
        name: "endsWith",
        signature: "string.endsWith(s string, suffix string) bool",
        doc: "Whether s ends with suffix.",
    },
    StdExport {
        module: Some("string"),
        name: "indexOf",
        signature: "string.indexOf(s string, needle string) int",
        doc: "Unicode scalar index of the first literal occurrence of needle, or -1.",
    },
    StdExport {
        module: Some("string"),
        name: "lastIndexOf",
        signature: "string.lastIndexOf(s string, needle string) int",
        doc: "Unicode scalar index of the last literal occurrence of needle, or -1.",
    },
    StdExport {
        module: Some("string"),
        name: "trim",
        signature: "string.trim(s string) string",
        doc: "Remove leading and trailing Unicode whitespace.",
    },
    StdExport {
        module: Some("string"),
        name: "trimStart",
        signature: "string.trimStart(s string) string",
        doc: "Remove leading Unicode whitespace.",
    },
    StdExport {
        module: Some("string"),
        name: "trimEnd",
        signature: "string.trimEnd(s string) string",
        doc: "Remove trailing Unicode whitespace.",
    },
    StdExport {
        module: Some("string"),
        name: "toLower",
        signature: "string.toLower(s string) string",
        doc: "Unicode lowercase conversion.",
    },
    StdExport {
        module: Some("string"),
        name: "toUpper",
        signature: "string.toUpper(s string) string",
        doc: "Unicode uppercase conversion.",
    },
    StdExport {
        module: Some("string"),
        name: "replace",
        signature: "string.replace(s string, from string, to string) string",
        doc: "Replace all literal occurrences of from with to.",
    },
    StdExport {
        module: Some("string"),
        name: "split",
        signature: "string.split(s string, sep string) List[string]",
        doc: "Split s on the literal separator sep.",
    },
    StdExport {
        module: Some("string"),
        name: "chars",
        signature: "string.chars(s string) List[char]",
        doc: "List of the Unicode scalars in s, in order.",
    },
    StdExport {
        module: Some("string"),
        name: "join",
        signature: "string.join(parts View[string], sep string) string",
        doc: "Join string parts with sep.",
    },
    StdExport {
        module: Some("fs"),
        name: "readText",
        signature: "fs.readText(path string) string throws",
        doc: "Read a UTF-8 text file. May throw.",
    },
    StdExport {
        module: Some("resource"),
        name: "readText",
        signature: "resource.readText(name string) string throws",
        doc: "Read an embedded project resource. May throw.",
    },
    StdExport {
        module: None,
        name: "Error",
        signature: "Error(message string) Error",
        doc: "Construct a language error value.",
    },
    StdExport {
        module: None,
        name: "panic",
        signature: "panic(message any) never",
        doc: "Abort the program with a diagnostic.",
    },
    StdExport {
        module: None,
        name: "weak",
        signature: "weak(value T) Weak[T]",
        doc: "Create a non-owning weak handle.",
    },
    StdExport {
        module: None,
        name: "assert",
        signature: "assert(condition bool)",
        doc: "Fail if condition is false.",
    },
    StdExport {
        module: None,
        name: "assert_eq",
        signature: "assert_eq(a T, b T)",
        doc: "Fail if the two values are not equal.",
    },
];

pub fn std_module_exports(module: &str) -> Vec<&'static StdExport> {
    STD_EXPORTS
        .iter()
        .filter(|export| export.module == Some(module))
        .collect()
}

pub fn std_root_exports() -> Vec<&'static StdExport> {
    STD_EXPORTS
        .iter()
        .filter(|export| export.module.is_none())
        .collect()
}

/// Find a builtin by module+name, accepting both `std.io.println` and `io.println`.
pub fn find_std_export(path: &[&str]) -> Option<&'static StdExport> {
    let path = path.strip_prefix(&["std"]).unwrap_or(path);
    match path {
        [name] => std_root_exports().into_iter().find(|e| e.name == *name),
        [module, name] => std_module_exports(module)
            .into_iter()
            .find(|e| e.name == *name),
        _ => None,
    }
}

pub struct BuiltinMethod {
    pub name: &'static str,
    pub signature: &'static str,
    pub doc: &'static str,
}

pub const METHOD_LEN: BuiltinMethod = BuiltinMethod {
    name: "len",
    signature: "len() int",
    doc: "Number of elements or Unicode scalars.",
};
pub const METHOD_GET: BuiltinMethod = BuiltinMethod {
    name: "get",
    signature: "get(index int) T?",
    doc: "Bounds-checked element lookup; returns null when out of range.",
};
pub const METHOD_CLONE: BuiltinMethod = BuiltinMethod {
    name: "clone",
    signature: "clone()",
    doc: "Deep copy for collections, or a new handle for weak values.",
};
pub const METHOD_PUSH: BuiltinMethod = BuiltinMethod {
    name: "push",
    signature: "push(value T)",
    doc: "Append a value to a List.",
};
pub const METHOD_POP: BuiltinMethod = BuiltinMethod {
    name: "pop",
    signature: "pop() T?",
    doc: "Remove and return the last element, or null when empty.",
};
pub const METHOD_MAP: BuiltinMethod = BuiltinMethod {
    name: "map",
    signature: "map(f func(T) U) List[U]",
    doc: "Transform each element into a new List.",
};
pub const METHOD_FILTER: BuiltinMethod = BuiltinMethod {
    name: "filter",
    signature: "filter(f func(T) bool) List[T]",
    doc: "Keep elements for which the predicate returns true.",
};
pub const METHOD_WAIT: BuiltinMethod = BuiltinMethod {
    name: "wait",
    signature: "wait() T",
    doc: "Wait for a spawned task and return its result.",
};
pub const METHOD_MESSAGE: BuiltinMethod = BuiltinMethod {
    name: "message",
    signature: "message() string",
    doc: "Return the error message.",
};

pub fn builtin_methods(type_name: &str) -> Vec<&'static BuiltinMethod> {
    match type_name {
        "List" => vec![
            &METHOD_LEN,
            &METHOD_PUSH,
            &METHOD_POP,
            &METHOD_GET,
            &METHOD_CLONE,
            &METHOD_MAP,
            &METHOD_FILTER,
        ],
        "Array" | "View" => vec![
            &METHOD_LEN,
            &METHOD_GET,
            &METHOD_CLONE,
            &METHOD_MAP,
            &METHOD_FILTER,
        ],
        "string" => vec![&METHOD_LEN, &METHOD_GET],
        "Weak" => vec![&METHOD_GET, &METHOD_CLONE],
        "Task" => vec![&METHOD_WAIT],
        "Error" => vec![&METHOD_MESSAGE],
        _ => vec![],
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokKind {
    Ident,
    Keyword,
    Number,
    String,
    Char,
    Comment,
    Punct,
}

#[derive(Debug, Clone)]
pub struct RawToken<'a> {
    pub kind: TokKind,
    pub text: &'a str,
    pub start: usize,
    pub end: usize,
}

impl RawToken<'_> {
    pub fn is(&self, text: &str) -> bool {
        self.text == text
    }
}

const MULTI_PUNCT: &[&str] = &[
    "<<=", ">>=", "..=", "?.", "??", "=>", "..", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
];

/// Tolerant scanner: unlike the compiler lexer it never stops at the first
/// malformed construct, so highlighting and completion keep working while a
/// file is being edited.
pub fn tokenize(source: &str) -> Vec<RawToken<'_>> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        let start = i;
        let ch = source[i..].chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if source[i..].starts_with("//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            tokens.push(RawToken {
                kind: TokKind::Comment,
                text: &source[start..i],
                start,
                end: i,
            });
            continue;
        }
        if source[i..].starts_with("/*") {
            i += 2;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if source[i..].starts_with("/*") {
                    depth += 1;
                    i += 2;
                } else if source[i..].starts_with("*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += source[i..].chars().next().map(char::len_utf8).unwrap_or(1);
                }
            }
            tokens.push(RawToken {
                kind: TokKind::Comment,
                text: &source[start..i],
                start,
                end: i,
            });
            continue;
        }
        if ch == '_' || ch.is_alphabetic() {
            i += ch.len_utf8();
            while i < bytes.len() {
                let c = source[i..].chars().next().unwrap();
                if c == '_' || c.is_alphanumeric() {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let word = &source[start..i];
            let kind = if is_keyword(word) {
                TokKind::Keyword
            } else {
                TokKind::Ident
            };
            tokens.push(RawToken {
                kind,
                text: word,
                start,
                end: i,
            });
            continue;
        }
        if ch.is_ascii_digit() {
            if source[i..].starts_with("0x")
                || source[i..].starts_with("0X")
                || source[i..].starts_with("0b")
                || source[i..].starts_with("0B")
                || source[i..].starts_with("0o")
                || source[i..].starts_with("0O")
            {
                i += 2;
                while i < bytes.len() {
                    let c = source[i..].chars().next().unwrap();
                    if c.is_ascii_alphanumeric() || c == '_' {
                        i += c.len_utf8();
                    } else {
                        break;
                    }
                }
            } else {
                while i < bytes.len() {
                    let c = source[i..].chars().next().unwrap();
                    if c.is_ascii_digit() || c == '_' {
                        i += c.len_utf8();
                    } else if c == '.'
                        && source[i + 1..]
                            .chars()
                            .next()
                            .is_some_and(|n| n.is_ascii_digit())
                    {
                        i += 1;
                    } else if (c == 'e' || c == 'E') && i > start {
                        i += 1;
                        if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                            i += 1;
                        }
                    } else {
                        break;
                    }
                }
            }
            tokens.push(RawToken {
                kind: TokKind::Number,
                text: &source[start..i],
                start,
                end: i,
            });
            continue;
        }
        if ch == '"' || ch == '\'' {
            let quote = ch;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c = source[i..].chars().next().unwrap();
                if c == '\\' {
                    i += c.len_utf8();
                    if i < bytes.len() {
                        let escaped = source[i..].chars().next().unwrap();
                        i += escaped.len_utf8();
                    }
                } else if c == quote {
                    i += c.len_utf8();
                    break;
                } else if (c == '\n' || c == '\r') && quote == '\'' {
                    break;
                } else if c == '\n' && quote == '"' {
                    // Unterminated string: stop at the end of line so the rest
                    // of the file still highlights sensibly.
                    break;
                } else {
                    i += c.len_utf8();
                }
            }
            tokens.push(RawToken {
                kind: if quote == '"' {
                    TokKind::String
                } else {
                    TokKind::Char
                },
                text: &source[start..i],
                start,
                end: i,
            });
            continue;
        }
        if let Some(punct) = MULTI_PUNCT
            .iter()
            .find(|punct| source[i..].starts_with(**punct))
        {
            i += punct.len();
            tokens.push(RawToken {
                kind: TokKind::Punct,
                text: &source[start..i],
                start,
                end: i,
            });
            continue;
        }
        i += ch.len_utf8();
        tokens.push(RawToken {
            kind: TokKind::Punct,
            text: &source[start..i],
            start,
            end: i,
        });
    }
    tokens
}

/// Identifier-like word at a byte offset, if any.
pub fn word_at(source: &str, offset: usize) -> Option<(usize, usize, &str)> {
    let offset = clamp_boundary(source, offset.min(source.len()));
    let mut start = offset;
    for (idx, ch) in source[..offset].char_indices().rev() {
        if ch == '_' || ch.is_alphanumeric() {
            start = idx;
        } else {
            break;
        }
        if idx == 0 {
            break;
        }
    }
    let mut end = offset;
    if start == offset {
        // Cursor sits at the beginning of a word.
        if let Some(ch) = source[offset..].chars().next() {
            if ch == '_' || ch.is_alphabetic() {
                end = offset + ch.len_utf8();
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    while end < source.len() {
        let ch = source[end..].chars().next()?;
        if ch == '_' || ch.is_alphanumeric() {
            end += ch.len_utf8();
        } else {
            break;
        }
    }
    let word = &source[start..end];
    if word.is_empty() {
        None
    } else {
        Some((start, end, word))
    }
}
