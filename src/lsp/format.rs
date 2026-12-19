//! Token-based formatter. It keeps comments and layout-independent semantics,
//! and never depends on the parser succeeding (so formatting works mid-edit).
use super::text::{tokenize, RawToken, TokKind};

struct Formatter<'a> {
    source: &'a str,
    tokens: Vec<RawToken<'a>>,
    out: String,
    unit: String,
    indent: usize,
    at_line_start: bool,
    paren: usize,
    bracket: usize,
    prev_kind: Option<TokKind>,
    prev_text: String,
    pending_switch: bool,
    in_case_label: bool,
    braces: Vec<BraceCtx>,
    last_raw_end: Option<usize>,
}

struct BraceCtx {
    is_switch: bool,
    in_case_body: bool,
}

impl<'a> Formatter<'a> {
    fn new(source: &'a str, unit: String) -> Self {
        Self {
            source,
            tokens: tokenize(source),
            out: String::new(),
            unit,
            indent: 0,
            at_line_start: true,
            paren: 0,
            bracket: 0,
            prev_kind: None,
            prev_text: String::new(),
            pending_switch: false,
            in_case_label: false,
            braces: Vec::new(),
            last_raw_end: None,
        }
    }

    fn next_non_comment(&self, index: usize) -> Option<&RawToken<'a>> {
        self.tokens[index + 1..]
            .iter()
            .find(|t| t.kind != TokKind::Comment)
    }

    fn newline(&mut self) {
        while self.out.ends_with(' ') || self.out.ends_with('\t') {
            self.out.pop();
        }
        if !self.out.is_empty() && !self.out.ends_with('\n') {
            self.out.push('\n');
        }
        self.at_line_start = true;
    }

    fn maybe_blank_line(&mut self, raw_start: usize) {
        if !self.at_line_start || self.out.is_empty() || !self.out.ends_with('\n') || self.out.ends_with("\n\n") {
            return;
        }
        if let Some(prev_end) = self.last_raw_end {
            if prev_end <= raw_start {
                let gap = &self.source[prev_end..raw_start];
                if gap.matches('\n').count() >= 2 {
                    self.out.push('\n');
                }
            }
        }
    }

    fn write_indent(&mut self) {
        if self.at_line_start {
            for _ in 0..self.indent {
                self.out.push_str(&self.unit);
            }
            self.at_line_start = false;
        }
    }

    fn emit(&mut self, text: &str) {
        self.write_indent();
        self.out.push_str(text);
    }

    fn space(&mut self) {
        if self.at_line_start || self.out.is_empty() {
            return;
        }
        let last = self.out.chars().last();
        if !matches!(last, Some(' ' | '\t' | '\n')) {
            self.out.push(' ');
        }
    }

    fn prev_is_word(&self) -> bool {
        matches!(
            self.prev_kind,
            Some(TokKind::Ident | TokKind::Keyword | TokKind::Number | TokKind::String | TokKind::Char)
        )
    }

    fn prev_is_operand(&self) -> bool {
        if matches!(
            self.prev_kind,
            Some(TokKind::Ident | TokKind::Number | TokKind::String | TokKind::Char)
        ) {
            return true;
        }
        if self.prev_kind == Some(TokKind::Keyword)
            && matches!(self.prev_text.as_str(), "true" | "false" | "null" | "this")
        {
            return true;
        }
        matches!(self.prev_text.as_str(), ")" | "]" | "}")
    }

    fn is_binary_operator(text: &str) -> bool {
        matches!(
            text,
            "=" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "*" | "/" | "%" | "&&" | "||"
                | "&" | "|" | "^" | "<<" | ">>" | "+=" | "-=" | "*=" | "/=" | "%=" | "&="
                | "|=" | "^=" | "<<=" | ">>=" | "=>" | "??"
        )
    }

    fn format(&mut self) {
        let mut index = 0usize;
        while index < self.tokens.len() {
            let token = self.tokens[index].clone();
            let next = self.next_non_comment(index).cloned();
            let prev_was_punct = matches!(self.prev_text.as_str(), "." | "?.");
            match token.kind {
                TokKind::Comment => self.comment(&token, next.as_ref()),
                TokKind::Punct => self.punct(&token, next.as_ref()),
                TokKind::Keyword => self.keyword(&token, next.as_ref()),
                TokKind::Ident | TokKind::Number | TokKind::String | TokKind::Char => {
                    if self.at_line_start {
                        self.maybe_blank_line(token.start);
                    }
                    if self.prev_is_word() || ((self.prev_text == ")" || self.prev_text == "]") && matches!(token.kind, TokKind::Ident | TokKind::Keyword)) {
                        self.space();
                    } else if prev_was_punct {
                        // no space after member access
                    }
                    self.emit(token.text);
                    self.prev_kind = Some(token.kind);
                    self.prev_text = token.text.to_string();
                    self.last_raw_end = Some(token.end);
                    index += 1;
                    continue;
                }
            }
            if token.kind != TokKind::Comment {
                self.prev_kind = Some(token.kind);
                self.prev_text = token.text.to_string();
                self.last_raw_end = Some(token.end);
            } else {
                self.last_raw_end = Some(token.end);
            }
            index += 1;
        }
        while self.out.ends_with(' ') || self.out.ends_with('\t') || self.out.ends_with('\n') {
            self.out.pop();
        }
        if !self.out.is_empty() {
            self.out.push('\n');
        }
    }

    fn keyword(&mut self, token: &RawToken<'a>, next: Option<&RawToken<'a>>) {
        match token.text {
            "switch" => {
                self.emit_word_spaced(token);
                self.pending_switch = true;
            }
            "case" | "default" => {
                let top_switch = self.braces.last().is_some_and(|ctx| ctx.is_switch);
                if top_switch {
                    if let Some(ctx) = self.braces.last_mut() {
                        if ctx.in_case_body {
                            self.indent = self.indent.saturating_sub(1);
                            ctx.in_case_body = false;
                        }
                    }
                    if !self.at_line_start {
                        self.newline();
                    }
                    self.maybe_blank_line(token.start);
                    self.emit(token.text);
                    self.in_case_label = true;
                } else {
                    self.emit_word_spaced(token);
                }
            }
            "else" | "catch" => {
                // `}` handler leaves a space when followed by else/catch.
                self.emit_word_spaced(token);
            }
            _ => {
                self.emit_word_spaced(token);
            }
        }
        let _ = next;
    }

    fn emit_word_spaced(&mut self, token: &RawToken<'a>) {
        if self.at_line_start {
            self.maybe_blank_line(token.start);
        }
        if self.prev_is_word()
            || matches!(self.prev_text.as_str(), ")" | "]")
        {
            self.space();
        }
        self.emit(token.text);
    }

    fn comment(&mut self, token: &RawToken<'a>, next: Option<&RawToken<'a>>) {
        let text = token.text.replace("\r\n", "\n").replace('\r', "\n");
        if token.text.starts_with("//") {
            if self.at_line_start {
                self.maybe_blank_line(token.start);
                self.emit(text.trim_end());
            } else {
                self.space();
                self.emit(text.trim_end());
            }
            self.newline();
            return;
        }
        // Block comment.
        let multiline = text.contains('\n');
        if self.at_line_start {
            self.maybe_blank_line(token.start);
            self.emit(&text);
        } else {
            self.space();
            self.emit(&text);
        }
        let next_on_new_line = match next {
            None => true,
            Some(next) => next.start > token.end
                && self.source[token.end..next.start].contains('\n'),
        };
        if multiline || next_on_new_line {
            self.newline();
        } else {
            self.space();
        }
    }

    fn punct(&mut self, token: &RawToken<'a>, next: Option<&RawToken<'a>>) {
        let text = token.text;
        match text {
            "{" => {
                if !self.at_line_start {
                    self.space();
                }
                let empty = next.is_some_and(|n| n.is("}"));
                let is_switch = self.pending_switch;
                self.pending_switch = false;
                self.emit("{");
                self.braces.push(BraceCtx {
                    is_switch,
                    in_case_body: false,
                });
                self.indent += 1;
                if !empty {
                    self.newline();
                }
            }
            "}" => {
                let ctx = self.braces.pop();
                if let Some(ctx) = &ctx {
                    if ctx.in_case_body {
                        self.indent = self.indent.saturating_sub(1);
                    }
                }
                self.indent = self.indent.saturating_sub(1);
                let was_empty = self.prev_text == "{";
                if !self.at_line_start && !was_empty {
                    self.newline();
                }
                if was_empty {
                    // `{}` stays tight.
                }
                self.write_indent();
                self.out.push('}');
                let next_text = next.map(|n| n.text).unwrap_or("");
                let next_kind = next.map(|n| n.kind);
                match next_text {
                    ";" | "," | ")" | "]" | "." | "?." => {}
                    "else" | "catch" => self.space(),
                    _ if next_kind == Some(TokKind::Comment) => {
                        let same_line = next.is_some_and(|n| n.start >= token.end && !self.source[token.end..n.start].contains('\n'));
                        if same_line {
                            self.space();
                        } else {
                            self.newline();
                        }
                    }
                    _ => self.newline(),
                }
            }
            ";" => {
                self.emit(";");
                if self.paren > 0 {
                    self.space();
                } else {
                    self.newline();
                }
            }
            "," => {
                self.emit(",");
                if self.paren == 0 && self.bracket == 0 && !self.braces.is_empty() {
                    self.newline();
                } else {
                    self.space();
                }
            }
            "(" => {
                let prev_keyword = self.prev_kind == Some(TokKind::Keyword)
                    && self.prev_text != "func";
                if prev_keyword || matches!(self.prev_text.as_str(), ")" | "]") && false {
                    self.space();
                }
                self.emit("(");
                self.paren += 1;
            }
            ")" => {
                self.emit(")");
                self.paren = self.paren.saturating_sub(1);
            }
            "[" => {
                self.emit("[");
                self.bracket += 1;
            }
            "]" => {
                self.emit("]");
                self.bracket = self.bracket.saturating_sub(1);
            }
            "." | "?." | "?" => {
                self.emit(text);
            }
            ":" => {
                if self.in_case_label && self.paren == 0 && self.bracket == 0 {
                    self.emit(":");
                    self.in_case_label = false;
                    if let Some(ctx) = self.braces.last_mut() {
                        if ctx.is_switch {
                            ctx.in_case_body = true;
                        }
                    }
                    self.indent += 1;
                    self.newline();
                } else if self.bracket > 0 || ties_to_previous(text) {
                    self.emit(":");
                } else {
                    self.emit(":");
                    self.space();
                }
            }
            ".." | "..=" => {
                self.emit(text);
            }
            "!" => {
                // `!=` is a distinct token; this is unary not.
                if self.prev_is_word() {
                    self.space();
                }
                self.emit("!");
            }
            "-" | "+" => {
                if self.prev_is_operand() {
                    self.space();
                    self.emit(text);
                    self.space();
                } else {
                    if self.prev_is_word() {
                        self.space();
                    }
                    self.emit(text);
                }
            }
            _ if Self::is_binary_operator(text) => {
                self.space();
                self.emit(text);
                self.space();
            }
            _ => {
                // Unknown punctuation: keep it tight.
                self.emit(text);
            }
        }
    }
}

fn ties_to_previous(_text: &str) -> bool {
    false
}

pub fn format_source(source: &str, indent_unit: &str) -> String {
    let unit = if indent_unit.is_empty() {
        "    ".into()
    } else {
        indent_unit.to_string()
    };
    let mut formatter = Formatter::new(source, unit);
    formatter.format();
    formatter.out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_examples_idempotently() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        for name in ["hello.yuz", "tests.yuz", "nullable.yuz", "errors.yuz", "switch-smoke.yuz", "stdlib-smoke.yuz", "mutation.yuz"] {
            let path = root.join("examples").join(name);
            let Ok(source) = std::fs::read_to_string(&path) else {
                continue;
            };
            let formatted = format_source(&source, "    ");
            crate::parser::parse(&formatted).unwrap_or_else(|e| panic!("{name}: {e:?}\n{formatted}"));
            assert_eq!(formatted, format_source(&formatted, "    "), "{name} is not idempotent\n{formatted}");
            println!("--- {name} ---\n{formatted}");
        }
    }

    #[test]
    fn formats_control_flow_and_comments() {
        let source = "func main(){\nvar state = State.idle;\nswitch state{\ncase State.running(progress):\nio.println(progress);\ncase State.idle:\n// idle\nio.println(\"idle\");\ndefault:\nbreak;\n}\nfor(var i=0;i<3;i+=1){defer{io.println(i);}}\n}\n";
        let formatted = format_source(source, "    ");
        println!("{formatted}");
        crate::parser::parse(&formatted).unwrap();
        assert!(formatted.contains("case State.running(progress):"));
    }
}
