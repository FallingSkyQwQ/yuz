//! Recursive-descent declarations/statements and a Pratt expression parser.
use crate::ast::*;
use crate::lexer::{self, Token, TokenKind as K};

/// Parse an entire Yuz source file. This does not perform semantic checking.
pub fn parse(source: &str) -> std::result::Result<Program, Diagnostic> {
    Parser {
        tokens: lexer::lex(source)?,
        pos: 0,
        depth: 0,
        last_end: 0,
    }
    .program()
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    last_end: usize,
}
type Result<T> = std::result::Result<T, Diagnostic>;
enum SyntaxNode<'a> {
    Expr(&'a Expr),
    Stmt(&'a Stmt),
}
const MAX_DEPTH: usize = 48;
const MAX_EXPR_DEPTH: usize = 128;

impl Parser {
    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }
    fn at(&self, kind: &K) -> bool {
        std::mem::discriminant(&self.current().kind) == std::mem::discriminant(kind)
    }
    fn peek_at(&self, distance: usize, kind: &K) -> bool {
        self.tokens
            .get(self.pos + distance)
            .is_some_and(|t| std::mem::discriminant(&t.kind) == std::mem::discriminant(kind))
    }
    fn bump(&mut self) -> Token {
        let token = self.current().clone();
        self.last_end = token.span.end;
        if !self.at(&K::Eof) {
            self.pos += 1;
        }
        token
    }
    fn eat(&mut self, kind: &K) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }
    fn error(&self, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(message, self.current().span)
    }
    fn expect(&mut self, kind: &K, description: &str) -> Result<Token> {
        if self.at(kind) {
            Ok(self.bump())
        } else {
            Err(self.error(format!("expected {description}, found {}", self.describe())))
        }
    }
    fn describe(&self) -> String {
        match &self.current().kind {
            K::Eof => "end of input".into(),
            K::Ident(name) => format!("identifier '{name}'"),
            other => format!("{other:?}"),
        }
    }
    fn ident(&mut self) -> Result<(String, Span)> {
        match self.current().kind.clone() {
            K::Ident(name) => {
                let span = self.bump().span;
                Ok((name, span))
            }
            _ => Err(self.error("expected identifier")),
        }
    }
    fn end(&self) -> usize {
        self.last_end
    }
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= MAX_DEPTH {
            return Err(self.error("syntax nesting limit exceeded"));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }
    fn program(&mut self) -> Result<Program> {
        let mut items = Vec::new();
        while !self.at(&K::Eof) {
            let start = self.current().span.start;
            let public = self.eat(&K::Export).is_some();
            match &self.current().kind {
                K::Func => items.push(Item::Function(self.function(start, public, false, false)?)),
                K::Use => items.push(Item::Use(self.use_decl(start, public)?)),
                K::Struct => items.extend(self.struct_items(start, public)?),
                K::Enum => items.push(Item::Enum(self.enum_def(start, public)?)),
                K::Interface => items.push(Item::Interface(self.interface_def(start, public)?)),
                K::Const | K::Var => {
                    return Err(
                        self.error("top-level const/var bindings are not representable by the AST")
                    );
                }
                K::Impl => {
                    return Err(self.error(
                        "standalone impl blocks are not supported; put methods inside a struct",
                    ));
                }
                _ => {
                    return Err(
                        self.error("expected func, use, struct, enum, or interface declaration")
                    );
                }
            }
        }
        Ok(Program { items })
    }
    fn path(&mut self) -> Result<Vec<String>> {
        let mut path = vec![self.ident()?.0];
        while self.eat(&K::Dot).is_some() {
            path.push(self.ident()?.0);
        }
        Ok(path)
    }
    fn use_decl(&mut self, start: usize, public: bool) -> Result<UseDecl> {
        self.bump();
        let path = self.path()?;
        let alias = if self.eat(&K::As).is_some() {
            Some(self.ident()?.0)
        } else {
            None
        };
        self.expect(&K::Semicolon, "';' after use declaration")?;
        Ok(UseDecl {
            path,
            alias,
            public,
            span: Span::new(start, self.end()),
        })
    }
    fn generics(&mut self) -> Result<Vec<GenericParam>> {
        if self.eat(&K::LBracket).is_none() {
            return Ok(vec![]);
        }
        let mut params = Vec::new();
        loop {
            let name = self.ident()?.0;
            let mut bounds = Vec::new();
            if !self.at(&K::Comma) && !self.at(&K::RBracket) {
                bounds.push(self.ty()?);
                while self.eat(&K::Plus).is_some() {
                    bounds.push(self.ty()?);
                }
            }
            params.push(GenericParam { name, bounds });
            if self.eat(&K::Comma).is_none() || self.at(&K::RBracket) {
                break;
            }
        }
        self.expect(&K::RBracket, "']' after generic parameters")?;
        Ok(params)
    }
    fn type_args(&mut self) -> Result<Vec<Type>> {
        self.expect(&K::LBracket, "'[' before type arguments")?;
        let mut args = vec![self.ty()?];
        while self.eat(&K::Comma).is_some() {
            if self.at(&K::RBracket) {
                break;
            }
            args.push(self.ty()?);
        }
        self.expect(&K::RBracket, "']' after type arguments")?;
        Ok(args)
    }
    fn ty(&mut self) -> Result<Type> {
        self.nested(Self::ty_inner)
    }
    fn ty_inner(&mut self) -> Result<Type> {
        let mut ty = if self.eat(&K::Func).is_some() {
            self.expect(&K::LParen, "'(' after func type")?;
            let mut params = Vec::new();
            if !self.at(&K::RParen) {
                loop {
                    let mutable = self.eat(&K::Ref).is_some();
                    params.push(FunctionParameter {
                        ty: self.ty()?,
                        mutable,
                    });
                    if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                        break;
                    }
                }
            }
            self.expect(&K::RParen, "')' after function type parameters")?;
            let return_type = if self.type_start() {
                self.ty()?
            } else {
                Type::Unit
            };
            let throws = self.eat(&K::Throws).is_some();
            Type::Function(FunctionType {
                params,
                return_type: Box::new(return_type),
                throws,
            })
        } else if self.eat(&K::LParen).is_some() {
            if self.eat(&K::RParen).is_some() {
                Type::Unit
            } else {
                let inner = self.ty()?;
                self.expect(
                    &K::RParen,
                    "')' after grouped type; tuple types are not supported",
                )?;
                inner
            }
        } else {
            let name = self.path()?.join("::");
            if name == "_" {
                Type::Infer
            } else if name == "Array" {
                self.expect(&K::LBracket, "'[' after Array")?;
                let element = self.ty()?;
                self.expect(&K::Comma, "',' before Array length")?;
                let token = self.bump();
                let size = match token.kind {
                    K::Int(value) => usize::try_from(value)
                        .map_err(|_| Diagnostic::new("array length is too large", token.span))?,
                    _ => {
                        return Err(Diagnostic::new(
                            "expected non-negative integer Array length",
                            token.span,
                        ));
                    }
                };
                self.expect(&K::RBracket, "']' after Array length")?;
                Type::Array(Box::new(element), size)
            } else {
                let args = if self.at(&K::LBracket) {
                    self.type_args()?
                } else {
                    vec![]
                };
                match name.as_str() {
                    "View" if args.len() == 1 => {
                        Type::Slice(Box::new(args.into_iter().next().unwrap()))
                    }
                    "View" | "List" if args.len() != 1 => {
                        return Err(self.error("List/View require exactly one element type"));
                    }
                    _ => Type::Named(name, args),
                }
            }
        };
        if self.eat(&K::Question).is_some() {
            ty = Type::Nullable(Box::new(ty));
        }
        Ok(ty)
    }
    fn type_start(&self) -> bool {
        matches!(self.current().kind, K::Ident(_) | K::LParen | K::Func)
    }
    fn parameters(&mut self, closure: bool) -> Result<Vec<Parameter>> {
        let mut params = Vec::new();
        if self.eat(&K::RParen).is_some() {
            return Ok(params);
        }
        loop {
            let start = self.current().span.start;
            let mutable = self.eat(&K::Ref).is_some();
            let name = self.ident()?.0;
            let ty = if self.type_start() {
                self.ty()?
            } else if closure {
                Type::Infer
            } else {
                return Err(self.error("expected parameter type after name"));
            };
            params.push(Parameter {
                name,
                ty,
                mutable,
                span: Span::new(start, self.end()),
            });
            if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                break;
            }
        }
        self.expect(&K::RParen, "')' after parameters")?;
        Ok(params)
    }
    fn function(
        &mut self,
        start: usize,
        public: bool,
        receiver: bool,
        signature: bool,
    ) -> Result<Function> {
        self.expect(&K::Func, "'func'")?;
        let name = self.ident()?.0;
        let generics = self.generics()?;
        self.expect(&K::LParen, "'(' after function name")?;
        let mut params = self.parameters(false)?;
        if receiver {
            params.insert(
                0,
                Parameter {
                    name: "this".into(),
                    ty: Type::named("Self"),
                    mutable: true,
                    span: Span::new(start, start),
                },
            );
        }
        let return_type = if self.type_start() {
            self.ty()?
        } else {
            Type::Unit
        };
        let throws = self.eat(&K::Throws).is_some();
        let body = if signature {
            self.expect(&K::Semicolon, "';' after interface method signature")?;
            vec![]
        } else {
            self.block()?
        };
        Ok(Function {
            name,
            public,
            generics,
            params,
            return_type,
            throws,
            body,
            span: Span::new(start, self.end()),
        })
    }
    fn struct_items(&mut self, start: usize, public: bool) -> Result<Vec<Item>> {
        self.bump();
        let name = self.ident()?.0;
        let generics = self.generics()?;
        let mut interfaces = Vec::new();
        if self.eat(&K::Impl).is_some() {
            interfaces.push(self.ty()?);
            while self.eat(&K::Comma).is_some() {
                interfaces.push(self.ty()?);
            }
        }
        self.expect(&K::LBrace, "'{' after struct header")?;
        let mut fields = Vec::new();
        let mut methods = Vec::new();
        while !self.at(&K::RBrace) {
            let member_start = self.current().span.start;
            let public = self.eat(&K::Export).is_some();
            if self.at(&K::Func) {
                methods.push(self.function(member_start, public, true, false)?);
            } else {
                let name = self.ident()?.0;
                let ty = self.ty()?;
                self.expect(&K::Semicolon, "';' after struct field")?;
                fields.push(FieldDef {
                    name,
                    ty,
                    public,
                    span: Span::new(member_start, self.end()),
                });
            }
        }
        self.bump();
        let span = Span::new(start, self.end());
        let target = Type::Named(
            name.clone(),
            generics.iter().map(|g| Type::named(&g.name)).collect(),
        );
        let mut items = vec![Item::Struct(StructDef {
            name,
            public,
            generics: generics.clone(),
            fields,
            span,
        })];
        if !methods.is_empty() {
            items.push(Item::Impl(ImplDef {
                target: target.clone(),
                interface: None,
                generics: generics.clone(),
                methods,
                span,
            }));
        }
        for interface in interfaces {
            items.push(Item::Impl(ImplDef {
                target: target.clone(),
                interface: Some(interface),
                generics: generics.clone(),
                methods: vec![],
                span,
            }));
        }
        Ok(items)
    }
    fn enum_def(&mut self, start: usize, public: bool) -> Result<EnumDef> {
        self.bump();
        let name = self.ident()?.0;
        let generics = self.generics()?;
        self.expect(&K::LBrace, "'{' after enum name")?;
        let mut variants = Vec::new();
        while !self.at(&K::RBrace) {
            let start = self.current().span.start;
            let name = self.ident()?.0;
            let mut payload = Vec::new();
            if self.eat(&K::LParen).is_some() {
                if !self.at(&K::RParen) {
                    loop {
                        payload.push(self.ty()?);
                        if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                            break;
                        }
                    }
                }
                self.expect(&K::RParen, "')' after enum payload types")?;
            }
            self.expect(&K::Semicolon, "';' after enum variant")?;
            variants.push(Variant {
                name,
                payload,
                span: Span::new(start, self.end()),
            });
        }
        self.bump();
        Ok(EnumDef {
            name,
            public,
            generics,
            variants,
            span: Span::new(start, self.end()),
        })
    }
    fn interface_def(&mut self, start: usize, public: bool) -> Result<InterfaceDef> {
        self.bump();
        let name = self.ident()?.0;
        let generics = self.generics()?;
        self.expect(&K::LBrace, "'{' before interface methods")?;
        let mut methods = Vec::new();
        while !self.at(&K::RBrace) {
            let start = self.current().span.start;
            let public = self.eat(&K::Export).is_some();
            methods.push(self.function(start, public, true, true)?);
        }
        self.bump();
        Ok(InterfaceDef {
            name,
            public,
            generics,
            methods,
            span: Span::new(start, self.end()),
        })
    }
    fn block(&mut self) -> Result<Vec<Stmt>> {
        self.nested(Self::block_inner)
    }
    fn block_inner(&mut self) -> Result<Vec<Stmt>> {
        self.expect(&K::LBrace, "'{'")?;
        let mut body = Vec::new();
        while !self.at(&K::RBrace) {
            if self.at(&K::Eof) {
                return Err(self.error("expected '}' to close block"));
            }
            body.push(self.statement()?);
        }
        self.bump();
        Ok(body)
    }
    fn statement(&mut self) -> Result<Stmt> {
        self.nested(Self::statement_inner)
    }
    fn statement_inner(&mut self) -> Result<Stmt> {
        let start = self.current().span.start;
        let kind = match &self.current().kind {
            K::Const | K::Var => {
                let mutable = self.bump().kind == K::Var;
                let name = self.ident()?.0;
                let ty = if self.type_start() {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.expect(&K::Equal, "'=' and initializer in binding")?;
                let value = self.expression()?;
                self.expect(&K::Semicolon, "';' after binding")?;
                StmtKind::Let {
                    name,
                    mutable,
                    ty,
                    value,
                }
            }
            K::Return => {
                self.bump();
                let value = if self.at(&K::Semicolon) {
                    None
                } else {
                    Some(self.expression()?)
                };
                self.expect(&K::Semicolon, "';' after return")?;
                StmtKind::Return(value)
            }
            K::Throw => {
                self.bump();
                let value = self.expression()?;
                self.expect(&K::Semicolon, "';' after throw")?;
                StmtKind::Throw(value)
            }
            K::Try if self.peek_at(1, &K::LBrace) => {
                self.bump();
                let body = self.block()?;
                self.expect(&K::Catch, "'catch' after try block")?;
                let error = self.ident()?.0;
                let catch_body = self.block()?;
                StmtKind::TryCatch {
                    body,
                    error,
                    catch_body,
                }
            }
            K::If => self.if_statement()?,
            K::While => {
                self.bump();
                let condition = self.expression_bp(0, false)?;
                let body = self.block()?;
                StmtKind::While { condition, body }
            }
            K::For => self.for_statement()?,
            K::Loop => {
                self.bump();
                StmtKind::Loop(self.block()?)
            }
            K::Break => {
                self.bump();
                self.expect(
                    &K::Semicolon,
                    "';' after break (break values are not supported)",
                )?;
                StmtKind::Break
            }
            K::Continue => {
                self.bump();
                self.expect(&K::Semicolon, "';' after continue")?;
                StmtKind::Continue
            }
            K::LBrace => StmtKind::Block(self.block()?),
            K::Parallel => {
                self.bump();
                StmtKind::Scope(self.block()?)
            }
            K::Defer => {
                self.bump();
                StmtKind::Defer(self.block()?)
            }
            K::Switch => self.switch_statement()?,
            _ => {
                let target = self.expression()?;
                if let Some(op) = self.assignment_op() {
                    if !matches!(
                        target.kind,
                        ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
                    ) {
                        return Err(Diagnostic::new("invalid assignment target", target.span));
                    }
                    self.bump();
                    let value = self.expression()?;
                    self.expect(&K::Semicolon, "';' after assignment")?;
                    StmtKind::Assign { target, op, value }
                } else {
                    self.expect(
                        &K::Semicolon,
                        "';' after expression; tail expressions are not supported (use return)",
                    )?;
                    StmtKind::Expr(target)
                }
            }
        };
        Ok(Stmt {
            id: Default::default(),
            kind,
            span: Span::new(start, self.end()),
        })
    }
    fn for_statement(&mut self) -> Result<StmtKind> {
        self.expect(&K::For, "'for'")?;
        // Keep range/collection for exactly as before; the three-clause form
        // has an independent node so continue and deferred cleanup keep their order.
        if matches!(self.current().kind, K::Ident(_)) && self.peek_at(1, &K::In) {
            let name = self.ident()?.0;
            self.expect(&K::In, "'in' after for binding")?;
            let iterable = self.expression_bp(0, false)?;
            return Ok(StmtKind::For {
                name,
                iterable,
                body: self.block()?,
            });
        }
        let wrapped = self.eat(&K::LParen).is_some();
        let init = if self.eat(&K::Semicolon).is_some() {
            None
        } else {
            let statement = self.statement()?;
            if !matches!(
                statement.kind,
                StmtKind::Let { .. } | StmtKind::Assign { .. } | StmtKind::Expr(_)
            ) {
                return Err(Diagnostic::new(
                    "for initializer must be a binding, assignment or expression",
                    statement.span,
                ));
            }
            Some(statement)
        };
        let condition = if self.eat(&K::Semicolon).is_some() {
            None
        } else {
            let expression = self.expression_bp(0, wrapped)?;
            self.expect(&K::Semicolon, "';' after for condition")?;
            Some(expression)
        };
        let end_header = if wrapped { K::RParen } else { K::LBrace };
        let step = if self.at(&end_header) || self.at(&K::Semicolon) {
            None
        } else {
            Some(self.for_step(wrapped)?)
        };
        // The issue's example terminates the step with ';'. Accept that
        // optional spelling as well as the ordinary two-separator form.
        self.eat(&K::Semicolon);
        if wrapped {
            self.expect(&K::RParen, "')' after for clauses")?;
        }
        let body = self.block()?;
        Ok(StmtKind::CFor {
            init: init.map(Box::new),
            condition,
            step: step.map(Box::new),
            body,
        })
    }
    fn for_step(&mut self, structs: bool) -> Result<Stmt> {
        let start = self.current().span.start;
        let target = self.expression_bp(0, structs)?;
        let kind = if let Some(op) = self.assignment_op() {
            if !matches!(
                target.kind,
                ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Index { .. }
            ) {
                return Err(Diagnostic::new(
                    "invalid for step assignment target",
                    target.span,
                ));
            }
            self.bump();
            let value = self.expression_bp(0, structs)?;
            StmtKind::Assign { target, op, value }
        } else {
            StmtKind::Expr(target)
        };
        Ok(Stmt {
            id: Default::default(),
            kind,
            span: Span::new(start, self.end()),
        })
    }
    fn if_statement(&mut self) -> Result<StmtKind> {
        self.expect(&K::If, "'if'")?;
        let condition = self.expression_bp(0, false)?;
        let then_body = self.block()?;
        let else_body = if self.eat(&K::Else).is_some() {
            if self.at(&K::If) {
                // Preserve else-if as the existing nested statement representation.
                let start = self.current().span.start;
                let nested = self.nested(Self::if_statement)?;
                vec![Stmt {
                    id: Default::default(),
                    kind: nested,
                    span: Span::new(start, self.end()),
                }]
            } else {
                self.block()?
            }
        } else {
            vec![]
        };
        Ok(StmtKind::If {
            condition,
            then_body,
            else_body,
        })
    }
    fn switch_statement(&mut self) -> Result<StmtKind> {
        self.bump();
        let value = self.expression_bp(0, false)?;
        self.expect(&K::LBrace, "'{' before switch cases")?;
        let mut arms = Vec::new();
        let mut has_default = false;
        while !self.at(&K::RBrace) {
            let start = self.current().span.start;
            let pattern = if self.eat(&K::Case).is_some() {
                self.pattern()?
            } else if self.eat(&K::Default).is_some() {
                if has_default {
                    return Err(self.error("duplicate default case"));
                }
                has_default = true;
                Pattern::Wildcard
            } else {
                return Err(self.error("expected case or default in switch"));
            };
            self.expect(&K::Colon, "':' after switch case")?;
            let mut body = Vec::new();
            while !self.at(&K::Case) && !self.at(&K::Default) && !self.at(&K::RBrace) {
                if self.at(&K::Eof) {
                    return Err(self.error("expected '}' to close switch"));
                }
                body.push(self.statement()?);
            }
            arms.push(MatchArm {
                pattern,
                body,
                span: Span::new(start, self.end()),
            });
        }
        self.bump();
        Ok(StmtKind::Match { value, arms })
    }
    fn pattern(&mut self) -> Result<Pattern> {
        self.nested(Self::pattern_inner)
    }
    fn pattern_inner(&mut self) -> Result<Pattern> {
        match self.current().kind.clone() {
            K::Ident(name) if name == "_" => {
                self.bump();
                Ok(Pattern::Wildcard)
            }
            K::Ident(_) => {
                let path = self.path()?;
                if self.eat(&K::LParen).is_some() {
                    let mut payload = Vec::new();
                    if !self.at(&K::RParen) {
                        loop {
                            payload.push(self.pattern()?);
                            if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                                break;
                            }
                        }
                    }
                    self.expect(&K::RParen, "')' after variant pattern")?;
                    Ok(Pattern::Variant(path, payload))
                } else if path.len() > 1 {
                    Ok(Pattern::Variant(path, vec![]))
                } else {
                    Ok(Pattern::Binding(path[0].clone()))
                }
            }
            K::Int(value) => {
                let token = self.bump();
                let value = i64::try_from(value).map_err(|_| {
                    Diagnostic::new("integer pattern is out of i64 range", token.span)
                })?;
                Ok(Pattern::Int(value))
            }
            K::Minus => {
                let start = self.bump().span.start;
                let token = self.bump();
                if let K::Int(value) = token.kind {
                    let value = if value == 1u64 << 63 {
                        i64::MIN
                    } else {
                        -i64::try_from(value).map_err(|_| {
                            Diagnostic::new(
                                "integer pattern is out of i64 range",
                                Span::new(start, token.span.end),
                            )
                        })?
                    };
                    Ok(Pattern::Int(value))
                } else {
                    Err(Diagnostic::new(
                        "expected integer after '-' in pattern",
                        token.span,
                    ))
                }
            }
            K::True => {
                self.bump();
                Ok(Pattern::Bool(true))
            }
            K::False => {
                self.bump();
                Ok(Pattern::Bool(false))
            }
            K::String(value) => {
                self.bump();
                Ok(Pattern::String(value))
            }
            _ => Err(self
                .error("expected wildcard, binding, variant, integer, boolean, or string pattern")),
        }
    }
    fn assignment_op(&self) -> Option<Option<BinaryOp>> {
        use BinaryOp::*;
        Some(match self.current().kind {
            K::Equal => None,
            K::PlusEqual => Some(Add),
            K::MinusEqual => Some(Sub),
            K::StarEqual => Some(Mul),
            K::SlashEqual => Some(Div),
            K::PercentEqual => Some(Rem),
            K::AndEqual => Some(BitAnd),
            K::OrEqual => Some(BitOr),
            K::CaretEqual => Some(BitXor),
            K::ShlEqual => Some(Shl),
            K::ShrEqual => Some(Shr),
            _ => return None,
        })
    }
    fn expression(&mut self) -> Result<Expr> {
        self.expression_bp(0, true)
    }
    fn expression_bp(&mut self, min: u8, structs: bool) -> Result<Expr> {
        self.nested(|p| p.expression_inner(min, structs))
    }
    fn expression_inner(&mut self, min: u8, structs: bool) -> Result<Expr> {
        let mut left = self.prefix(structs)?;
        let mut comparison_chain = false;
        loop {
            Self::check_expr_depth(&left)?;
            // Postfix operations all bind more tightly than prefix and binary operations.
            if 14 >= min {
                if self.at(&K::LParen) {
                    left = self.call(left, vec![])?;
                    continue;
                }
                if self.at(&K::LBracket) && self.looks_like_generic_call() {
                    let args = self.type_args()?;
                    left = self.call(left, args)?;
                    continue;
                }
                if self.eat(&K::Dot).is_some() {
                    let (name, span) = self.ident()?;
                    let start = left.span.start;
                    left = Expr {
                        id: Default::default(),
                        kind: ExprKind::Field {
                            base: Box::new(left),
                            name,
                        },
                        span: Span::new(start, span.end),
                    };
                    if structs && self.at(&K::LBrace) {
                        let name = Self::expression_path(&left)
                            .ok_or_else(|| self.error("expected a type path before constructor"))?;
                        self.bump();
                        left = Expr {
                            id: Default::default(),
                            kind: ExprKind::Struct {
                                name,
                                fields: self.constructor_fields()?,
                            },
                            span: Span::new(start, self.end()),
                        };
                    }
                    continue;
                }
                if self.eat(&K::LBracket).is_some() {
                    let index = self.index_or_slice()?;
                    let end = self
                        .expect(&K::RBracket, "']' after index or slice range")?
                        .span
                        .end;
                    let start = left.span.start;
                    left = Expr {
                        id: Default::default(),
                        kind: ExprKind::Index {
                            base: Box::new(left),
                            index: Box::new(index),
                        },
                        span: Span::new(start, end),
                    };
                    continue;
                }
                if self.eat(&K::SafeDot).is_some() {
                    let (name, span) = self.ident()?;
                    let start = left.span.start;
                    left = Expr {
                        id: Default::default(),
                        kind: ExprKind::SafeField {
                            base: Box::new(left),
                            name,
                        },
                        span: Span::new(start, span.end),
                    };
                    continue;
                }
            }
            if self.at(&K::Coalesce) && min == 0 {
                self.bump();
                let right = self.expression_bp(0, structs)?;
                let span = Span::new(left.span.start, right.span.end);
                left = Expr {
                    id: Default::default(),
                    kind: ExprKind::Coalesce {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    span,
                };
                continue;
            }
            if matches!(self.current().kind, K::DotDot | K::DotDotEqual) && 1 >= min {
                if matches!(left.kind, ExprKind::Range { .. }) {
                    return Err(self.error("range operators cannot be chained"));
                }
                let inclusive = self.bump().kind == K::DotDotEqual;
                let end = if self.expression_start() {
                    Some(Box::new(self.expression_bp(2, structs)?))
                } else {
                    None
                };
                if inclusive && end.is_none() {
                    return Err(self.error("inclusive range requires an end expression"));
                }
                let start = left.span.start;
                left = Expr {
                    id: Default::default(),
                    kind: ExprKind::Range {
                        start: Some(Box::new(left)),
                        end,
                        inclusive,
                    },
                    span: Span::new(start, self.end()),
                };
                continue;
            }
            let Some((op, bp)) = self.binary_op() else {
                break;
            };
            if bp < min {
                break;
            }
            if Self::comparison(op) && comparison_chain {
                return Err(self.error("comparison operators cannot be chained; use '&&'"));
            }
            self.bump();
            let right = self.expression_bp(bp + 1, structs)?;
            let span = Span::new(left.span.start, right.span.end);
            left = Expr {
                id: Default::default(),
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
            comparison_chain = Self::comparison(op);
        }
        Ok(left)
    }
    fn index_or_slice(&mut self) -> Result<Expr> {
        let start_pos = self.current().span.start;
        let start = if self.at(&K::Colon) {
            None
        } else {
            Some(Box::new(self.expression()?))
        };
        if self.eat(&K::Colon).is_none() {
            return Ok(*start.unwrap());
        }
        if start
            .as_ref()
            .is_some_and(|e| matches!(e.kind, ExprKind::Range { .. }))
        {
            return Err(self.error("cannot mix ':' and '..' slice syntax"));
        }
        if self.at(&K::Colon) {
            return Err(self.error("slice step syntax is not supported; use one ':'"));
        }
        let end = if self.at(&K::RBracket) {
            None
        } else {
            Some(Box::new(self.expression()?))
        };
        if self.at(&K::Colon) {
            return Err(self.error("slice step syntax is not supported; use one ':'"));
        }
        if end
            .as_ref()
            .is_some_and(|e| matches!(e.kind, ExprKind::Range { .. }))
        {
            return Err(self.error("cannot mix ':' and '..' slice syntax"));
        }
        Ok(Expr {
            id: Default::default(),
            kind: ExprKind::Range {
                start,
                end,
                inclusive: false,
            },
            span: Span::new(start_pos, self.end()),
        })
    }
    fn comparison(op: BinaryOp) -> bool {
        matches!(
            op,
            BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
        )
    }
    fn binary_op(&self) -> Option<(BinaryOp, u8)> {
        use BinaryOp::*;
        Some(match self.current().kind {
            K::OrOr => (Or, 2),
            K::AndAnd => (And, 3),
            K::Or => (BitOr, 4),
            K::Caret => (BitXor, 5),
            K::And => (BitAnd, 6),
            K::EqualEqual => (Eq, 7),
            K::BangEqual => (Ne, 7),
            K::Less => (Lt, 8),
            K::LessEqual => (Le, 8),
            K::Greater => (Gt, 8),
            K::GreaterEqual => (Ge, 8),
            K::Shl => (Shl, 9),
            K::Shr => (Shr, 9),
            K::Plus => (Add, 10),
            K::Minus => (Sub, 10),
            K::Star => (Mul, 11),
            K::Slash => (Div, 11),
            K::Percent => (Rem, 11),
            _ => return None,
        })
    }
    fn expression_start(&self) -> bool {
        matches!(
            self.current().kind,
            K::Int(_)
                | K::Float(_)
                | K::String(_)
                | K::Char(_)
                | K::True
                | K::False
                | K::Ident(_)
                | K::This
                | K::LParen
                | K::LBracket
                | K::Minus
                | K::Bang
                | K::Func
                | K::Null
                | K::Try
                | K::Spawn
        )
    }
    fn prefix(&mut self, structs: bool) -> Result<Expr> {
        let start = self.current().span.start;
        let token = self.current().clone();
        let kind = match token.kind {
            K::Int(value) => {
                self.bump();
                match i64::try_from(value) {
                    Ok(value) => ExprKind::Int(value),
                    Err(_) => ExprKind::UInt(value),
                }
            }
            K::Float(value) => {
                self.bump();
                ExprKind::Float(value)
            }
            K::String(value) => {
                self.bump();
                ExprKind::String(value)
            }
            K::Char(value) => {
                self.bump();
                ExprKind::Char(value)
            }
            K::True => {
                self.bump();
                ExprKind::Bool(true)
            }
            K::False => {
                self.bump();
                ExprKind::Bool(false)
            }
            K::Null => {
                self.bump();
                ExprKind::Null
            }
            K::Ident(ref name) if name == "Array" && self.peek_at(1, &K::LBracket) => {
                let ty = self.ty()?;
                self.expect(&K::LParen, "'(' after Array type")?;
                let expr = self.expression()?;
                self.expect(&K::RParen, "')' after Array constructor value")?;
                ExprKind::Cast {
                    expr: Box::new(expr),
                    ty,
                }
            }
            K::Ident(_) if self.peek_at(1, &K::FatArrow) => {
                let (name, span) = self.ident()?;
                return self.arrow_closure(
                    start,
                    vec![Parameter {
                        name,
                        ty: Type::Infer,
                        mutable: false,
                        span,
                    }],
                    structs,
                );
            }
            K::Ident(_) | K::This => {
                let path = if self.eat(&K::This).is_some() {
                    vec!["this".to_owned()]
                } else {
                    vec![self.ident()?.0]
                };
                if structs && self.eat(&K::LBrace).is_some() {
                    ExprKind::Struct {
                        name: path,
                        fields: self.constructor_fields()?,
                    }
                } else {
                    ExprKind::Path(path)
                }
            }
            K::LParen if self.looks_like_arrow_closure() => {
                self.bump();
                let mut params = Vec::new();
                if !self.at(&K::RParen) {
                    loop {
                        let (name, span) = self.ident()?;
                        params.push(Parameter {
                            name,
                            ty: Type::Infer,
                            mutable: false,
                            span,
                        });
                        if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                            break;
                        }
                    }
                }
                self.expect(&K::RParen, "')' after closure parameters")?;
                return self.arrow_closure(start, params, structs);
            }
            K::LParen => {
                self.bump();
                if self.eat(&K::RParen).is_some() {
                    ExprKind::Unit
                } else {
                    let mut expr = self.expression()?;
                    let end = self
                        .expect(&K::RParen, "')' after expression; tuples are not supported")?
                        .span
                        .end;
                    expr.span = Span::new(start, end);
                    return Ok(expr);
                }
            }
            K::LBracket => {
                self.bump();
                ExprKind::Vec(self.elements()?)
            }
            K::Try => {
                self.bump();
                ExprKind::Try(Box::new(self.expression_bp(13, structs)?))
            }
            K::Minus | K::Bang => {
                let op = if self.bump().kind == K::Minus {
                    UnaryOp::Neg
                } else {
                    UnaryOp::Not
                };
                let expr = self.expression_bp(13, structs)?;
                // Fold only the signed minimum, including a parenthesized magnitude.
                // Larger negative magnitudes remain unary expressions for checker rejection.
                if op == UnaryOp::Neg
                    && matches!(expr.kind, ExprKind::UInt(value) if value == 1u64 << 63)
                {
                    ExprKind::Int(i64::MIN)
                } else {
                    ExprKind::Unary {
                        op,
                        expr: Box::new(expr),
                    }
                }
            }
            K::DotDot | K::DotDotEqual => {
                let inclusive = self.bump().kind == K::DotDotEqual;
                let end = if self.expression_start() {
                    Some(Box::new(self.expression_bp(2, structs)?))
                } else {
                    None
                };
                if inclusive && end.is_none() {
                    return Err(self.error("inclusive range requires an end expression"));
                }
                ExprKind::Range {
                    start: None,
                    end,
                    inclusive,
                }
            }
            K::Or | K::OrOr => {
                return Err(self.error("pipe closures are not supported; use => or func"));
            }
            K::Func => {
                self.bump();
                self.expect(&K::LParen, "'(' after anonymous func")?;
                let params = self.parameters(true)?;
                let return_type = if self.type_start() {
                    self.ty()?
                } else {
                    Type::Infer
                };
                let throws = self.eat(&K::Throws).is_some();
                let body = self.block()?;
                ExprKind::Closure {
                    params,
                    return_type,
                    throws,
                    body,
                }
            }
            K::Spawn => {
                self.bump();
                ExprKind::Spawn(self.block()?)
            }
            K::If | K::Switch => {
                return Err(self.error("if/switch are statements, not expressions"));
            }
            K::LBrace => {
                return Err(self.error(
                    "blocks are statements, not expressions; use a closure or spawn block",
                ));
            }
            _ => return Err(self.error(format!("expected expression, found {}", self.describe()))),
        };
        Ok(Expr {
            id: Default::default(),
            kind,
            span: Span::new(start, self.end()),
        })
    }
    fn elements(&mut self) -> Result<Vec<Expr>> {
        let mut values = Vec::new();
        if !self.at(&K::RBracket) {
            loop {
                values.push(self.expression()?);
                if self.at(&K::Semicolon) {
                    return Err(
                        self.error("array repetition is not supported; list elements with ','")
                    );
                }
                if self.eat(&K::Comma).is_none() || self.at(&K::RBracket) {
                    break;
                }
            }
        }
        self.expect(&K::RBracket, "']' after elements")?;
        Ok(values)
    }
    fn call(&mut self, callee: Expr, type_args: Vec<Type>) -> Result<Expr> {
        self.expect(&K::LParen, "'(' after callee or generic call arguments")?;
        let mut args = Vec::new();
        if !self.at(&K::RParen) {
            loop {
                let mutable = self.eat(&K::Ref).is_some();
                args.push(Argument {
                    value: self.expression()?,
                    mutable,
                });
                if self.eat(&K::Comma).is_none() || self.at(&K::RParen) {
                    break;
                }
            }
        }
        let end = self
            .expect(&K::RParen, "')' after call arguments")?
            .span
            .end;
        let start = callee.span.start;
        Ok(Expr {
            id: Default::default(),
            kind: ExprKind::Call {
                callee: Box::new(callee),
                type_args,
                args,
            },
            span: Span::new(start, end),
        })
    }
    fn check_expr_depth(root: &Expr) -> Result<()> {
        // Include closure/spawn statement bodies: long left-associative chains
        // across nested bodies must not overflow AST visitors or derived drops.
        let mut pending = vec![(SyntaxNode::Expr(root), 1usize)];
        while let Some((node, depth)) = pending.pop() {
            if depth > MAX_EXPR_DEPTH {
                return Err(Diagnostic::new(
                    "expression nesting limit exceeded",
                    root.span,
                ));
            }
            let next = depth + 1;
            match node {
                SyntaxNode::Expr(expr) => match &expr.kind {
                    ExprKind::Unary { expr, .. }
                    | ExprKind::Try(expr)
                    | ExprKind::Cast { expr, .. } => pending.push((SyntaxNode::Expr(expr), next)),
                    ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
                        pending.push((SyntaxNode::Expr(left), next));
                        pending.push((SyntaxNode::Expr(right), next));
                    }
                    ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => {
                        pending.push((SyntaxNode::Expr(base), next))
                    }
                    ExprKind::Index { base, index } => {
                        pending.push((SyntaxNode::Expr(base), next));
                        pending.push((SyntaxNode::Expr(index), next));
                    }
                    ExprKind::Range { start, end, .. } => {
                        if let Some(expr) = start {
                            pending.push((SyntaxNode::Expr(expr), next));
                        }
                        if let Some(expr) = end {
                            pending.push((SyntaxNode::Expr(expr), next));
                        }
                    }
                    ExprKind::Call { callee, args, .. } => {
                        pending.push((SyntaxNode::Expr(callee), next));
                        pending.extend(args.iter().map(|a| (SyntaxNode::Expr(&a.value), next)));
                    }
                    ExprKind::Array(values) | ExprKind::Vec(values) => {
                        pending.extend(values.iter().map(|e| (SyntaxNode::Expr(e), next)))
                    }
                    ExprKind::Struct { fields, .. } => {
                        pending.extend(fields.iter().map(|(_, e)| (SyntaxNode::Expr(e), next)))
                    }
                    ExprKind::Closure { body, .. } | ExprKind::Spawn(body) => {
                        pending.extend(body.iter().map(|s| (SyntaxNode::Stmt(s), next)))
                    }
                    _ => {}
                },
                SyntaxNode::Stmt(stmt) => match &stmt.kind {
                    StmtKind::Let { value, .. } | StmtKind::Expr(value) => {
                        pending.push((SyntaxNode::Expr(value), next))
                    }
                    StmtKind::Assign { target, value, .. } => {
                        pending.push((SyntaxNode::Expr(target), next));
                        pending.push((SyntaxNode::Expr(value), next));
                    }
                    StmtKind::Return(Some(expr)) | StmtKind::Throw(expr) => {
                        pending.push((SyntaxNode::Expr(expr), next))
                    }
                    StmtKind::TryCatch {
                        body, catch_body, ..
                    } => {
                        pending.extend(
                            body.iter()
                                .chain(catch_body)
                                .map(|s| (SyntaxNode::Stmt(s), next)),
                        );
                    }
                    StmtKind::If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        pending.push((SyntaxNode::Expr(condition), next));
                        pending.extend(
                            then_body
                                .iter()
                                .chain(else_body)
                                .map(|s| (SyntaxNode::Stmt(s), next)),
                        );
                    }
                    StmtKind::While { condition, body } => {
                        pending.push((SyntaxNode::Expr(condition), next));
                        pending.extend(body.iter().map(|s| (SyntaxNode::Stmt(s), next)));
                    }
                    StmtKind::For { iterable, body, .. } => {
                        pending.push((SyntaxNode::Expr(iterable), next));
                        pending.extend(body.iter().map(|s| (SyntaxNode::Stmt(s), next)));
                    }
                    StmtKind::CFor {
                        init,
                        condition,
                        step,
                        body,
                    } => {
                        for clause in init.iter().chain(step) {
                            pending.push((SyntaxNode::Stmt(clause), next));
                        }
                        if let Some(condition) = condition {
                            pending.push((SyntaxNode::Expr(condition), next));
                        }
                        pending.extend(body.iter().map(|s| (SyntaxNode::Stmt(s), next)));
                    }
                    StmtKind::Loop(body)
                    | StmtKind::Block(body)
                    | StmtKind::Scope(body)
                    | StmtKind::Defer(body) => {
                        pending.extend(body.iter().map(|s| (SyntaxNode::Stmt(s), next)))
                    }
                    StmtKind::Match { value, arms } => {
                        pending.push((SyntaxNode::Expr(value), next));
                        for arm in arms {
                            pending.extend(arm.body.iter().map(|s| (SyntaxNode::Stmt(s), next)));
                        }
                    }
                    _ => {}
                },
            }
        }
        Ok(())
    }
    fn looks_like_generic_call(&mut self) -> bool {
        let pos = self.pos;
        let end = self.last_end;
        let result = self.type_args().is_ok() && self.at(&K::LParen);
        self.pos = pos;
        self.last_end = end;
        result
    }
    fn looks_like_arrow_closure(&self) -> bool {
        let mut i = self.pos + 1;
        if self.tokens.get(i).is_some_and(|t| t.kind == K::RParen) {
            return self
                .tokens
                .get(i + 1)
                .is_some_and(|t| t.kind == K::FatArrow);
        }
        loop {
            if !self
                .tokens
                .get(i)
                .is_some_and(|t| matches!(t.kind, K::Ident(_)))
            {
                return false;
            }
            i += 1;
            if self.tokens.get(i).is_some_and(|t| t.kind == K::Comma) {
                i += 1;
                if !self.tokens.get(i).is_some_and(|t| t.kind == K::RParen) {
                    continue;
                }
            }
            return self.tokens.get(i).is_some_and(|t| t.kind == K::RParen)
                && self
                    .tokens
                    .get(i + 1)
                    .is_some_and(|t| t.kind == K::FatArrow);
        }
    }
    fn arrow_closure(
        &mut self,
        start: usize,
        params: Vec<Parameter>,
        structs: bool,
    ) -> Result<Expr> {
        self.expect(&K::FatArrow, "'=>' after closure parameters")?;
        let value = self.expression_bp(0, structs)?;
        let span = value.span;
        let body = vec![Stmt {
            id: Default::default(),
            kind: StmtKind::Return(Some(value)),
            span,
        }];
        Ok(Expr {
            id: Default::default(),
            kind: ExprKind::Closure {
                params,
                return_type: Type::Infer,
                throws: false,
                body,
            },
            span: Span::new(start, self.end()),
        })
    }
    fn expression_path(expr: &Expr) -> Option<Vec<String>> {
        match &expr.kind {
            ExprKind::Path(path) => Some(path.clone()),
            ExprKind::Field { base, name } => {
                let mut path = Self::expression_path(base)?;
                path.push(name.clone());
                Some(path)
            }
            _ => None,
        }
    }
    fn constructor_fields(&mut self) -> Result<Vec<(String, Expr)>> {
        let mut fields = Vec::new();
        while !self.at(&K::RBrace) {
            let name = self.ident()?.0;
            self.expect(&K::Colon, "':' after constructor field name")?;
            fields.push((name, self.expression()?));
            if self.eat(&K::Comma).is_none() {
                break;
            }
        }
        self.expect(&K::RBrace, "'}' after constructor fields")?;
        Ok(fields)
    }
}
