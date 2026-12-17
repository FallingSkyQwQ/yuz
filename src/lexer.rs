//! UTF-8 lexer. All spans are half-open byte offsets into the original source.
use crate::ast::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    Ident(String),
    Int(u64),
    Float(f64),
    String(String),
    Char(char),
    Func,
    Const,
    Var,
    Use,
    Export,
    As,
    Struct,
    Enum,
    Impl,
    Interface,
    For,
    In,
    This,
    Ref,
    Throws,
    Throw,
    Try,
    Catch,
    Null,
    True,
    False,
    Return,
    If,
    Else,
    While,
    Loop,
    Break,
    Continue,
    Switch,
    Case,
    Default,
    Parallel,
    Defer,
    Spawn,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semicolon,
    Colon,
    Dot,
    DotDot,
    DotDotEqual,
    FatArrow,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Bang,
    Question,
    SafeDot,
    Coalesce,
    Equal,
    EqualEqual,
    BangEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    AndAnd,
    Or,
    OrOr,
    Caret,
    Shl,
    Shr,
    PlusEqual,
    MinusEqual,
    StarEqual,
    SlashEqual,
    PercentEqual,
    AndEqual,
    OrEqual,
    CaretEqual,
    ShlEqual,
    ShrEqual,
    Eof,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Tokenize the entire input, including a zero-width EOF token.
pub fn lex(source: &str) -> Result<Vec<Token>, Diagnostic> {
    Lexer { source, offset: 0 }.run()
}

/// Alias for callers that prefer a descriptive entry point.
pub fn tokenize(source: &str) -> Result<Vec<Token>, Diagnostic> {
    lex(source)
}

struct Lexer<'a> {
    source: &'a str,
    offset: usize,
}
impl Lexer<'_> {
    fn peek(&self) -> Option<char> {
        self.source[self.offset..].chars().next()
    }
    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.offset += ch.len_utf8();
        Some(ch)
    }
    fn error(&self, start: usize, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(message, Span::new(start, self.offset))
    }
    fn run(mut self) -> Result<Vec<Token>, Diagnostic> {
        let mut tokens = Vec::new();
        while let Some(ch) = self.peek() {
            if ch.is_whitespace() {
                self.bump();
                continue;
            }
            if self.source[self.offset..].starts_with("//") {
                while self.peek().is_some_and(|c| c != '\n') {
                    self.bump();
                }
                continue;
            }
            if self.source[self.offset..].starts_with("/*") {
                let start = self.offset;
                self.offset += 2;
                let mut depth = 1usize;
                while depth > 0 {
                    let rest = &self.source[self.offset..];
                    if rest.starts_with("/*") {
                        depth += 1;
                        self.offset += 2;
                    } else if rest.starts_with("*/") {
                        depth -= 1;
                        self.offset += 2;
                    } else if self.bump().is_none() {
                        return Err(self.error(start, "unterminated block comment"));
                    }
                }
                continue;
            }
            let start = self.offset;
            let kind = if ch == '_' || ch.is_alphabetic() {
                self.bump();
                while self.peek().is_some_and(|c| c == '_' || c.is_alphanumeric()) {
                    self.bump();
                }
                let word = &self.source[start..self.offset];
                match word {
                    "func" => TokenKind::Func,
                    "const" => TokenKind::Const,
                    "var" => TokenKind::Var,
                    "use" => TokenKind::Use,
                    "export" => TokenKind::Export,
                    "as" => TokenKind::As,
                    "struct" => TokenKind::Struct,
                    "enum" => TokenKind::Enum,
                    "impl" => TokenKind::Impl,
                    "interface" => TokenKind::Interface,
                    "for" => TokenKind::For,
                    "in" => TokenKind::In,
                    "this" => TokenKind::This,
                    "ref" => TokenKind::Ref,
                    "throws" => TokenKind::Throws,
                    "throw" => TokenKind::Throw,
                    "try" => TokenKind::Try,
                    "catch" => TokenKind::Catch,
                    "null" => TokenKind::Null,
                    "true" => TokenKind::True,
                    "false" => TokenKind::False,
                    "return" => TokenKind::Return,
                    "if" => TokenKind::If,
                    "else" => TokenKind::Else,
                    "while" => TokenKind::While,
                    "loop" => TokenKind::Loop,
                    "break" => TokenKind::Break,
                    "continue" => TokenKind::Continue,
                    "switch" => TokenKind::Switch,
                    "case" => TokenKind::Case,
                    "default" => TokenKind::Default,
                    "parallel" => TokenKind::Parallel,
                    "defer" => TokenKind::Defer,
                    "spawn" => TokenKind::Spawn,
                    "fn" | "let" | "pub" | "mut" | "self" | "dyn" | "match" | "scope" | "vec" => {
                        return Err(
                            self.error(start, format!("legacy keyword '{word}' is not supported"))
                        );
                    }
                    _ => TokenKind::Ident(word.to_owned()),
                }
            } else if ch.is_ascii_digit() {
                self.number()?
            } else if ch == '"' || ch == '\'' {
                self.quoted(ch)?
            } else {
                if self.source[self.offset..].starts_with("::")
                    || self.source[self.offset..].starts_with("->")
                {
                    self.offset += 2;
                    return Err(self.error(start, "legacy path/return syntax is not supported"));
                }
                const SYMBOLS: &[(&str, TokenKind)] = &[
                    ("<<=", TokenKind::ShlEqual),
                    (">>=", TokenKind::ShrEqual),
                    ("..=", TokenKind::DotDotEqual),
                    ("?.", TokenKind::SafeDot),
                    ("??", TokenKind::Coalesce),
                    ("=>", TokenKind::FatArrow),
                    ("..", TokenKind::DotDot),
                    ("==", TokenKind::EqualEqual),
                    ("!=", TokenKind::BangEqual),
                    ("<=", TokenKind::LessEqual),
                    (">=", TokenKind::GreaterEqual),
                    ("&&", TokenKind::AndAnd),
                    ("||", TokenKind::OrOr),
                    ("<<", TokenKind::Shl),
                    (">>", TokenKind::Shr),
                    ("+=", TokenKind::PlusEqual),
                    ("-=", TokenKind::MinusEqual),
                    ("*=", TokenKind::StarEqual),
                    ("/=", TokenKind::SlashEqual),
                    ("%=", TokenKind::PercentEqual),
                    ("&=", TokenKind::AndEqual),
                    ("|=", TokenKind::OrEqual),
                    ("^=", TokenKind::CaretEqual),
                    ("(", TokenKind::LParen),
                    (")", TokenKind::RParen),
                    ("{", TokenKind::LBrace),
                    ("}", TokenKind::RBrace),
                    ("[", TokenKind::LBracket),
                    ("]", TokenKind::RBracket),
                    (",", TokenKind::Comma),
                    (";", TokenKind::Semicolon),
                    (":", TokenKind::Colon),
                    (".", TokenKind::Dot),
                    ("+", TokenKind::Plus),
                    ("-", TokenKind::Minus),
                    ("*", TokenKind::Star),
                    ("/", TokenKind::Slash),
                    ("%", TokenKind::Percent),
                    ("!", TokenKind::Bang),
                    ("?", TokenKind::Question),
                    ("=", TokenKind::Equal),
                    ("<", TokenKind::Less),
                    (">", TokenKind::Greater),
                    ("&", TokenKind::And),
                    ("|", TokenKind::Or),
                    ("^", TokenKind::Caret),
                ];
                if let Some((text, kind)) = SYMBOLS
                    .iter()
                    .find(|(text, _)| self.source[self.offset..].starts_with(text))
                {
                    self.offset += text.len();
                    kind.clone()
                } else {
                    self.bump();
                    return Err(self.error(start, format!("unexpected character {ch:?}")));
                }
            };
            tokens.push(Token {
                kind,
                span: Span::new(start, self.offset),
            });
        }
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(self.offset, self.offset),
        });
        Ok(tokens)
    }
    fn digits(&mut self, radix: u32) {
        while self
            .peek()
            .is_some_and(|c| c == '_' || c.is_ascii() && c.is_digit(radix))
        {
            self.bump();
        }
    }
    fn valid_digits(&self, text: &str) -> bool {
        !text.is_empty() && !text.starts_with('_') && !text.ends_with('_') && !text.contains("__")
    }
    fn number(&mut self) -> Result<TokenKind, Diagnostic> {
        let start = self.offset;
        let rest = &self.source[start..];
        let radix = if rest.starts_with("0x") || rest.starts_with("0X") {
            16
        } else if rest.starts_with("0b") || rest.starts_with("0B") {
            2
        } else if rest.starts_with("0o") || rest.starts_with("0O") {
            8
        } else {
            10
        };
        if radix != 10 {
            self.offset += 2;
            let digits_start = self.offset;
            self.digits(radix);
            if self.peek().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                while self.peek().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                    self.bump();
                }
                return Err(self.error(start, "invalid digit or suffix in integer literal"));
            }
            let digits = &self.source[digits_start..self.offset];
            if !self.valid_digits(digits) {
                return Err(self.error(start, "invalid integer literal"));
            }
            let value = u64::from_str_radix(&digits.replace('_', ""), radix)
                .map_err(|_| self.error(start, "integer literal is too large"))?;
            return Ok(TokenKind::Int(value));
        }
        self.digits(10);
        if !self.valid_digits(&self.source[start..self.offset]) {
            return Err(self.error(start, "invalid underscores in number literal"));
        }
        let mut float = false;
        // A dot is a decimal point only when followed by a digit, not for a range or field.
        if self.peek() == Some('.')
            && self.source[self.offset + 1..]
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_digit())
        {
            float = true;
            self.bump();
            let part = self.offset;
            self.digits(10);
            if !self.valid_digits(&self.source[part..self.offset]) {
                return Err(self.error(start, "invalid fraction in float literal"));
            }
        }
        if self.peek().is_some_and(|c| c == 'e' || c == 'E') {
            float = true;
            self.bump();
            if self.peek().is_some_and(|c| c == '+' || c == '-') {
                self.bump();
            }
            let part = self.offset;
            self.digits(10);
            if !self.valid_digits(&self.source[part..self.offset]) {
                return Err(self.error(start, "expected digits in float exponent"));
            }
        }
        if self.peek().is_some_and(|c| c.is_alphabetic() || c == '_') {
            while self.peek().is_some_and(|c| c.is_alphanumeric() || c == '_') {
                self.bump();
            }
            return Err(self.error(start, "numeric suffixes are not supported"));
        }
        let text = self.source[start..self.offset].replace('_', "");
        if float {
            let value: f64 = text
                .parse()
                .map_err(|_| self.error(start, "invalid float literal"))?;
            if !value.is_finite() {
                return Err(self.error(start, "float literal is out of range"));
            }
            Ok(TokenKind::Float(value))
        } else {
            Ok(TokenKind::Int(text.parse().map_err(|_| {
                self.error(start, "integer literal is too large")
            })?))
        }
    }
    fn quoted(&mut self, quote: char) -> Result<TokenKind, Diagnostic> {
        let start = self.offset;
        self.bump();
        let mut value = String::new();
        loop {
            match self.peek() {
                None => {
                    return Err(self.error(
                        start,
                        if quote == '"' {
                            "unterminated string literal"
                        } else {
                            "unterminated character literal"
                        },
                    ));
                }
                Some(c) if c == quote => {
                    self.bump();
                    break;
                }
                Some('\\') => {
                    let escaped = self.escape()?;
                    value.push(escaped);
                }
                Some('\n' | '\r') if quote == '\'' => {
                    return Err(self.error(start, "newline in character literal"));
                }
                Some(c) => {
                    self.bump();
                    value.push(c);
                }
            }
        }
        if quote == '"' {
            Ok(TokenKind::String(value))
        } else {
            let mut chars = value.chars();
            match (chars.next(), chars.next()) {
                (Some(c), None) => Ok(TokenKind::Char(c)),
                _ => Err(self.error(
                    start,
                    "character literal must contain exactly one Unicode scalar value",
                )),
            }
        }
    }
    fn escape(&mut self) -> Result<char, Diagnostic> {
        let start = self.offset;
        self.bump();
        match self.bump() {
            Some('n') => Ok('\n'),
            Some('r') => Ok('\r'),
            Some('t') => Ok('\t'),
            Some('0') => Ok('\0'),
            Some('\\') => Ok('\\'),
            Some('"') => Ok('"'),
            Some('\'') => Ok('\''),
            Some('x') => {
                let mut value = 0u32;
                for _ in 0..2 {
                    if let Some(c) = self.peek().filter(|c| c.is_ascii_hexdigit()) {
                        self.bump();
                        value = value * 16 + c.to_digit(16).unwrap_or(0);
                    } else {
                        return Err(self.error(start, "expected two hexadecimal digits after \\x"));
                    }
                }
                if value > 0x7f {
                    return Err(
                        self.error(start, "\\x escapes must be ASCII; use \\u{...} for Unicode")
                    );
                }
                char::from_u32(value).ok_or_else(|| self.error(start, "invalid character escape"))
            }
            Some('u') => {
                if self.peek() != Some('{') {
                    return Err(self.error(start, "expected '{' after \\u"));
                }
                self.bump();
                let mut value = 0u32;
                let mut count = 0;
                while self.peek().is_some_and(|c| c.is_ascii_hexdigit()) {
                    let c = self.bump().unwrap_or('\0');
                    count += 1;
                    if count > 6 {
                        return Err(self.error(start, "Unicode escape has more than six digits"));
                    }
                    value = value * 16 + c.to_digit(16).unwrap_or(0);
                }
                if count == 0 || self.peek() != Some('}') {
                    return Err(self.error(
                        start,
                        "expected hexadecimal digits and '}' in Unicode escape",
                    ));
                }
                self.bump();
                char::from_u32(value)
                    .ok_or_else(|| self.error(start, "Unicode escape is not a scalar value"))
            }
            Some(c) => Err(self.error(start, format!("unknown escape sequence \\{c}"))),
            None => Err(self.error(start, "unterminated escape sequence")),
        }
    }
}
