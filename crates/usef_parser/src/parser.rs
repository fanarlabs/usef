use usef_diagnostics::{Code, Diagnostic};
use usef_span::Span;
use usef_syntax::ast::*;
use usef_syntax::{Token, TokenKind as T};

use crate::codes;

/// Marks that a diagnostic was reported and the caller should recover.
#[derive(Debug)]
pub(crate) struct Fail;

type PResult<X> = Result<X, Fail>;

pub(crate) struct Parser<'s> {
    src: &'s str,
    tokens: Vec<Token>,
    pos: usize,
    diags: Vec<Diagnostic>,
}

/// How a token is named in a message.
fn describe(src: &str, tok: Option<Token>) -> String {
    let Some(t) = tok else {
        return "the end of the file".into();
    };
    match t.kind {
        T::Newline => "a line break".into(),
        T::Name | T::UName | T::Number => format!("`{}`", &src[t.span.range()]),
        T::String => "a string".into(),
        T::Error => "an unreadable character".into(),
        k => format!("`{}`", k.fixed_spelling().unwrap_or("?")),
    }
}

impl<'s> Parser<'s> {
    pub(crate) fn new(src: &'s str, tokens: Vec<Token>) -> Self {
        Parser {
            src,
            tokens,
            pos: 0,
            diags: Vec::new(),
        }
    }

    // ---- token helpers

    fn peek(&self) -> Option<Token> {
        self.tokens.get(self.pos).copied()
    }

    fn peek_kind(&self) -> Option<T> {
        self.peek().map(|t| t.kind)
    }

    fn nth_kind(&self, n: usize) -> Option<T> {
        self.tokens.get(self.pos + n).map(|t| t.kind)
    }

    fn at(&self, kind: T) -> bool {
        self.peek_kind() == Some(kind)
    }

    fn bump(&mut self) -> Token {
        let t = self.tokens[self.pos];
        self.pos += 1;
        t
    }

    fn eat(&mut self, kind: T) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }

    /// The span where the next token starts (or the end of the file).
    fn here(&self) -> Span {
        match self.peek() {
            Some(t) => t.span,
            None => Span::at(self.src.len()),
        }
    }

    /// The end of the last token taken.
    fn last_end(&self) -> usize {
        if self.pos == 0 {
            0
        } else {
            self.tokens[self.pos - 1].span.end as usize
        }
    }

    fn span_from(&self, start: Span) -> Span {
        Span::new(
            start.start as usize,
            self.last_end().max(start.start as usize),
        )
    }

    fn text(&self, t: Token) -> String {
        self.src[t.span.range()].to_string()
    }

    fn ident(&self, t: Token) -> Ident {
        Ident {
            text: self.text(t),
            span: t.span,
        }
    }

    // ---- errors

    fn report(&mut self, d: Diagnostic) -> Fail {
        self.diags.push(d);
        Fail
    }

    /// Report that the next token does not fit, expecting `what`.
    fn unexpected(&mut self, what: &str) -> Fail {
        let tok = self.peek();
        if tok.is_some_and(|t| t.kind == T::Error) {
            // The lexer already reported this.
            return Fail;
        }
        let found = describe(self.src, tok);
        let mut d = Diagnostic::error(codes::UNEXPECTED, format!("expected {what}, found {found}"))
            .primary(self.here(), format!("expected {what} here"));
        let line_start = self.pos > 0 && self.tokens[self.pos - 1].kind == T::Newline;
        if let Some(t) = tok.filter(|t| line_start && is_binary_operator(t.kind)) {
            let op = t.kind.fixed_spelling().unwrap_or("?");
            d.code = codes::LEADING_OPERATOR;
            d.message = format!("a line cannot start with `{op}`");
            d.labels[0].message = "this was meant to continue the line above".into();
            d = d.note(format!(
                "to continue a line, end it with the operator: move `{op}` to the end of the line above"
            ));
        }
        if tok.is_some_and(|t| t.kind == T::LBrace) && line_start {
            d.code = codes::LAMBDA_ON_NEXT_LINE;
            d = d.note("a lambda must start on the same line as the expression it is passed to");
        }
        self.report(d)
    }

    fn special(&mut self, code: Code, message: &str, span: Span, label: &str, note: &str) -> Fail {
        let d = Diagnostic::error(code, message)
            .primary(span, label)
            .note(note);
        self.report(d)
    }

    fn expect(&mut self, kind: T, what: &str) -> PResult<Token> {
        match self.eat(kind) {
            Some(t) => Ok(t),
            None => Err(self.unexpected(what)),
        }
    }

    fn expect_name(&mut self) -> PResult<Ident> {
        let t = self.expect(T::Name, "a name")?;
        Ok(self.ident(t))
    }

    fn expect_uname(&mut self) -> PResult<Ident> {
        let t = self.expect(T::UName, "an upper-case name")?;
        Ok(self.ident(t))
    }

    /// Skip to the end of the current line: the next line break or `}` that
    /// is not nested deeper than where we started. Does not consume it.
    fn recover_in_block(&mut self) {
        let mut depth = 0usize;
        while let Some(k) = self.peek_kind() {
            match k {
                T::LParen | T::LBracket | T::LBrace | T::LAngle => depth += 1,
                T::RParen | T::RBracket | T::RBrace | T::RAngle => {
                    if depth == 0 {
                        if k == T::RBrace {
                            return;
                        }
                    } else {
                        depth -= 1;
                    }
                }
                T::Newline if depth == 0 => return,
                _ => {}
            }
            self.pos += 1;
        }
    }

    /// Skip to the next top-level line break. Does not consume it.
    fn recover_top_level(&mut self) {
        loop {
            self.recover_in_block();
            match self.peek_kind() {
                Some(T::RBrace) => self.pos += 1, // a stray `}`: skip it too
                _ => return,
            }
        }
    }

    // ---- file

    pub(crate) fn parse_file(mut self) -> (File, Vec<Diagnostic>) {
        let start = self.here();
        let header = self.header();
        let mut decls = Vec::new();
        let mut first = true;
        while self.peek().is_some() {
            if !first {
                if self.eat(T::Newline).is_none() {
                    self.unexpected("a line break before the next declaration");
                    self.recover_top_level();
                    self.eat(T::Newline);
                }
                if self.peek().is_none() {
                    break;
                }
            }
            first = false;
            match self.decl() {
                Ok(d) => decls.push(d),
                Err(Fail) => self.recover_top_level(),
            }
        }
        let span = Span::new(start.start as usize, self.src.len());
        (
            File {
                header,
                decls,
                span,
            },
            self.diags,
        )
    }

    fn header(&mut self) -> Option<Header> {
        let start = self.here();
        let module = match self.peek_kind() {
            Some(T::KwModule | T::KwExternal | T::KwSystem) => match self.module_head() {
                Ok(m) => Some(m),
                Err(Fail) => {
                    self.recover_top_level();
                    None
                }
            },
            Some(T::KwUse) => None,
            _ => return None,
        };
        let mut uses = Vec::new();
        if module.is_none() && self.at(T::KwUse) {
            match self.use_decl() {
                Ok(u) => uses.push(u),
                Err(Fail) => self.recover_top_level(),
            }
        }
        while self.at(T::Newline) && self.nth_kind(1) == Some(T::KwUse) {
            self.bump();
            match self.use_decl() {
                Ok(u) => uses.push(u),
                Err(Fail) => self.recover_top_level(),
            }
        }
        let span = self.span_from(start);
        self.eat(T::Newline);
        Some(Header { module, uses, span })
    }

    fn module_head(&mut self) -> PResult<ModuleHead> {
        let start = self.here();
        let kind = match self.bump().kind {
            T::KwModule => ModuleKind::Module,
            T::KwSystem => ModuleKind::System,
            _ => {
                self.expect(T::KwModule, "`module`")?;
                ModuleKind::External
            }
        };
        let name = self.expect_uname()?;
        Ok(ModuleHead {
            kind,
            name,
            span: self.span_from(start),
        })
    }

    fn use_decl(&mut self) -> PResult<Use> {
        let start = self.bump().span; // `use`
        let path = self.path(T::Slash)?;
        let alias = if self.eat(T::KwAs).is_some() {
            Some(self.expect_uname()?)
        } else {
            None
        };
        Ok(Use {
            path,
            alias,
            span: self.span_from(start),
        })
    }

    /// Upper-case names separated by `sep` (`/` or `.`).
    fn path(&mut self, sep: T) -> PResult<Path> {
        let first = self.expect_uname()?;
        let start = first.span;
        let mut segments = vec![first];
        while self.at(sep) && self.nth_kind(1) == Some(T::UName) {
            self.bump();
            let t = self.bump();
            segments.push(self.ident(t));
        }
        if sep == T::Slash && self.at(T::Slash) {
            self.bump();
            return Err(self.unexpected("an upper-case name"));
        }
        Ok(Path {
            segments,
            span: self.span_from(start),
        })
    }

    fn qualified_name(&mut self) -> PResult<QualifiedName> {
        let module = self.expect_uname()?;
        self.expect(T::Dot, "`.`")?;
        let name = self.expect_name()?;
        let span = module.span.cover(name.span);
        Ok(QualifiedName { module, name, span })
    }

    // ---- declarations

    fn decl(&mut self) -> PResult<Decl> {
        let start = self.here();
        match self.peek_kind() {
            Some(T::KwExpose) => {
                self.bump();
                let q = self.qualified_name()?;
                return Ok(Decl {
                    trust: None,
                    is_pub: false,
                    kind: DeclKind::Expose(q),
                    span: self.span_from(start),
                });
            }
            Some(T::KwPerform) => {
                self.bump();
                let q = self.qualified_name()?;
                return Ok(Decl {
                    trust: None,
                    is_pub: false,
                    kind: DeclKind::Perform(q),
                    span: self.span_from(start),
                });
            }
            _ => {}
        }
        let trust = if self.eat(T::KwTrust).is_some() {
            let s = self.expect(T::String, "the reason for trusting, as a string")?;
            self.expect(T::Newline, "a line break after the trust reason")?;
            Some(StringLit {
                text: self.text(s),
                span: s.span,
            })
        } else {
            None
        };
        let is_pub = self.eat(T::KwPub).is_some();
        let kind = match self.peek_kind() {
            Some(T::KwType) => DeclKind::Type(self.type_decl()?),
            Some(T::KwError) => DeclKind::Error(self.error_decl()?),
            Some(T::KwState) => {
                self.bump();
                let name = self.expect_name()?;
                self.expect(T::Colon, "`:`")?;
                DeclKind::State(StateDecl {
                    name,
                    ty: self.ty()?,
                })
            }
            Some(T::KwRule) => {
                self.bump();
                let name = self.expect_name()?;
                self.expect(T::Eq, "`=`")?;
                DeclKind::Rule(RuleDecl {
                    name,
                    expr: self.expr()?,
                })
            }
            Some(T::KwFn) => DeclKind::Fn(self.fn_decl()?),
            Some(T::KwLemma) => DeclKind::Lemma(self.lemma_decl()?),
            Some(T::KwAction) => DeclKind::Action(self.action_decl()?),
            Some(T::KwAuto) => DeclKind::Auto(self.auto_decl()?),
            Some(T::KwMigration) => {
                self.bump();
                let name = self.expect_name()?;
                self.eat(T::Newline);
                DeclKind::Migration(MigrationDecl {
                    name,
                    body: self.body()?,
                })
            }
            Some(T::KwStore) => DeclKind::Store(self.store_decl()?),
            _ => return Err(self.unexpected("a declaration")),
        };
        Ok(Decl {
            trust,
            is_pub,
            kind,
            span: self.span_from(start),
        })
    }

    fn type_decl(&mut self) -> PResult<TypeDecl> {
        self.bump(); // `type`
        let name = self.expect_uname()?;
        let params = if self.at(T::LAngle) {
            self.type_params()?
        } else {
            Vec::new()
        };
        let body = match self.peek_kind() {
            Some(T::Eq) => {
                self.bump();
                Some(TypeBody::Alias(self.ty()?))
            }
            Some(T::LBrace) if self.nth_kind(1) == Some(T::UName) => {
                Some(TypeBody::Variants(self.variant_body()?))
            }
            Some(T::LBrace) => Some(TypeBody::Record(self.record_body()?)),
            _ => None,
        };
        Ok(TypeDecl { name, params, body })
    }

    fn type_params(&mut self) -> PResult<Vec<TypeParam>> {
        self.expect(T::LAngle, "`<`")?;
        let mut params = Vec::new();
        loop {
            let name = self.expect_uname()?;
            let bound = if self.eat(T::Colon).is_some() {
                Some(self.ty()?)
            } else {
                None
            };
            let span = self.span_from(name.span);
            params.push(TypeParam { name, bound, span });
            if self.eat(T::Comma).is_none() {
                break;
            }
        }
        self.expect(T::RAngle, "`,` or `>`")?;
        Ok(params)
    }

    /// `sep` between items: a comma or a line break.
    fn eat_sep(&mut self) -> bool {
        self.eat(T::Comma).is_some() || self.eat(T::Newline).is_some()
    }

    fn record_body(&mut self) -> PResult<Vec<Member>> {
        self.bump(); // `{`
        let mut members = Vec::new();
        if self.eat(T::RBrace).is_some() {
            return Ok(members);
        }
        loop {
            members.push(self.member()?);
            if !self.eat_sep() {
                break;
            }
        }
        self.expect(T::RBrace, "`,`, a line break or `}`")?;
        Ok(members)
    }

    fn member(&mut self) -> PResult<Member> {
        if self.at(T::KwRule) {
            let start = self.bump().span;
            if !(self.at(T::Name) && self.nth_kind(1) == Some(T::Eq)) {
                let span = self.here();
                return Err(self.special(
                    codes::UNNAMED_RECORD_RULE,
                    "a rule in a record needs a name",
                    span,
                    "expected `name =` here",
                    "write it as `rule name = fact`, for example `rule ordered = from < to`",
                ));
            }
            let name = self.expect_name()?;
            self.bump(); // `=`
            let expr = self.expr()?;
            return Ok(Member::Rule {
                name,
                expr,
                span: self.span_from(start),
            });
        }
        if !self.at(T::Name) {
            return Err(self.unexpected("a field (`name: Type`) or `rule`"));
        }
        Ok(Member::Field(self.field()?))
    }

    fn field(&mut self) -> PResult<Field> {
        let name = self.expect_name()?;
        self.expect(T::Colon, "`:`")?;
        let ty = self.ty()?;
        let span = self.span_from(name.span);
        Ok(Field { name, ty, span })
    }

    /// `{ field, field }`, possibly empty.
    fn fields(&mut self) -> PResult<Vec<Field>> {
        self.expect(T::LBrace, "`{`")?;
        let mut fields = Vec::new();
        if self.eat(T::RBrace).is_some() {
            return Ok(fields);
        }
        loop {
            fields.push(self.field()?);
            if !self.eat_sep() {
                break;
            }
        }
        self.expect(T::RBrace, "`,`, a line break or `}`")?;
        Ok(fields)
    }

    fn variant_body(&mut self) -> PResult<Vec<Variant>> {
        self.bump(); // `{`
        let mut variants = Vec::new();
        loop {
            let name = self.expect_uname()?;
            let fields = if self.at(T::LBrace) {
                Some(self.fields()?)
            } else {
                None
            };
            let span = self.span_from(name.span);
            variants.push(Variant { name, fields, span });
            if self.at(T::Comma) {
                let span = self.here();
                return Err(self.special(
                    codes::VARIANT_COMMA,
                    "variants are not separated by commas",
                    span,
                    "remove this comma",
                    "separate variants with a space or a line break, as in `{ Pending  Paid }`",
                ));
            }
            self.eat(T::Newline);
            if !self.at(T::UName) {
                break;
            }
        }
        self.expect(T::RBrace, "another variant or `}`")?;
        Ok(variants)
    }

    fn error_decl(&mut self) -> PResult<ErrorDecl> {
        self.bump(); // `error`
        let name = self.expect_uname()?;
        let fields = self.fields()?;
        Ok(ErrorDecl { name, fields })
    }

    fn fn_decl(&mut self) -> PResult<FnDecl> {
        self.bump(); // `fn`
        let name = self.expect_name()?;
        let type_params = if self.at(T::LAngle) {
            self.type_params()?
        } else {
            Vec::new()
        };
        let params = self.params()?;
        self.expect(T::Colon, "`:` and the return type")?;
        let ret = self.ty()?;
        let body = if self.eat(T::Eq).is_some() {
            Some(self.expr()?)
        } else {
            None
        };
        Ok(FnDecl {
            name,
            type_params,
            params,
            ret,
            body,
        })
    }

    fn lemma_decl(&mut self) -> PResult<LemmaDecl> {
        self.bump(); // `lemma`
        let name = self.expect_name()?;
        let type_params = if self.at(T::LAngle) {
            self.type_params()?
        } else {
            Vec::new()
        };
        let params = if self.at(T::LParen) {
            Some(self.params()?)
        } else {
            None
        };
        self.expect(T::Eq, "`=`")?;
        let body = self.expr()?;
        Ok(LemmaDecl {
            name,
            type_params,
            params,
            body,
        })
    }

    fn params(&mut self) -> PResult<Vec<Param>> {
        self.expect(T::LParen, "`(`")?;
        let mut params = Vec::new();
        if self.eat(T::RParen).is_some() {
            return Ok(params);
        }
        loop {
            let name = self.expect_name()?;
            self.expect(T::Colon, "`:` and a type")?;
            let ty = self.ty()?;
            let span = self.span_from(name.span);
            params.push(Param { name, ty, span });
            if self.eat(T::Comma).is_none() {
                break;
            }
        }
        self.expect(T::RParen, "`,` or `)`")?;
        Ok(params)
    }

    fn action_decl(&mut self) -> PResult<ActionDecl> {
        self.bump(); // `action`
        let name = self.expect_name()?;
        let params = self.params()?;
        let result = if self.at(T::Arrow) {
            let start = self.bump().span;
            let rname = self.expect_name()?;
            self.expect(T::Colon, "`:` and the result type")?;
            let ty = self.ty_no_ref()?;
            if self.looks_like_refinement_before_body() {
                let span = self.here();
                return Err(self.special(
                    codes::REFINED_RESULT,
                    "an action's result type cannot be refined",
                    span,
                    "this looks like a refinement",
                    "state facts about the result in `then`, for example `then { r > 0 }`",
                ));
            }
            Some(ActionResult {
                name: rname,
                ty,
                span: self.span_from(start),
            })
        } else {
            None
        };
        let mut errors = Vec::new();
        if self.eat(T::KwErrors).is_some() {
            errors.push(self.path(T::Dot)?);
            while self.eat(T::Pipe).is_some() {
                errors.push(self.path(T::Dot)?);
            }
        }
        self.eat(T::Newline);
        let body = self.body()?;
        Ok(ActionDecl {
            name,
            params,
            result,
            errors,
            body,
        })
    }

    /// At `{ ... } {`, where the first block cannot be an action body.
    fn looks_like_refinement_before_body(&self) -> bool {
        if !self.at(T::LBrace) {
            return false;
        }
        let body_start = matches!(
            self.nth_kind(1),
            Some(T::RBrace | T::KwNeeds | T::KwFails | T::KwChanges | T::KwThen)
        ) || (self.nth_kind(1) == Some(T::Name)
            && matches!(self.nth_kind(2), Some(T::Eq | T::Colon)));
        if body_start {
            return false;
        }
        let mut depth = 0usize;
        for (i, t) in self.tokens[self.pos..].iter().enumerate() {
            match t.kind {
                T::LBrace => depth += 1,
                T::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return self.nth_kind(i + 1) == Some(T::LBrace);
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn auto_decl(&mut self) -> PResult<AutoDecl> {
        self.bump(); // `auto`
        self.expect(T::KwAction, "`action`")?;
        let name = self.expect_name()?;
        let params = self.params()?;
        self.expect(T::KwOn, "`on`")?;
        let on = self.fact_block()?.exprs;
        self.expect(T::KwWithin, "`within`")?;
        let within = self.duration()?;
        self.eat(T::Newline);
        let body = self.body()?;
        Ok(AutoDecl {
            name,
            params,
            on,
            within,
            body,
        })
    }

    fn store_decl(&mut self) -> PResult<StoreDecl> {
        self.bump(); // `store`
        let state = self.expect_name()?;
        self.expect(T::KwIn, "`in`")?;
        if self.at(T::Name) {
            let span = self.here();
            return Err(self.special(
                codes::UNQUALIFIED_PLACE,
                "the storage place must name its provider module",
                span,
                "add the module name here",
                "write it as `Provider.place(...)`, for example `Postgres.table(\"notes\")`",
            ));
        }
        let place = self.qualified_name()?;
        let args = self.args()?;
        self.eat(T::Newline);
        self.expect(T::LBrace, "`{`")?;
        let mut items = Vec::new();
        if self.eat(T::RBrace).is_none() {
            loop {
                match self.store_item() {
                    Ok(i) => items.push(i),
                    Err(Fail) => self.recover_in_block(),
                }
                if self.eat(T::Newline).is_none() {
                    break;
                }
            }
            self.expect(T::RBrace, "a line break or `}`")?;
        }
        Ok(StoreDecl {
            state,
            place,
            args,
            items,
        })
    }

    fn store_item(&mut self) -> PResult<StoreItem> {
        let name = self.expect_name()?;
        self.expect(T::Eq, "`=`")?;
        let expr = self.expr()?;
        let span = self.span_from(name.span);
        Ok(StoreItem { name, expr, span })
    }

    fn body(&mut self) -> PResult<Body> {
        let start = self.expect(T::LBrace, "`{` to start the body")?.span;
        let mut items = Vec::new();
        if self.eat(T::RBrace).is_none() {
            loop {
                match self.body_item() {
                    Ok(i) => items.push(i),
                    Err(Fail) => self.recover_in_block(),
                }
                if self.eat(T::Newline).is_none() {
                    break;
                }
            }
            self.expect(T::RBrace, "a line break or `}`")?;
        }
        Ok(Body {
            items,
            span: self.span_from(start),
        })
    }

    fn body_item(&mut self) -> PResult<BodyItem> {
        match self.peek_kind() {
            Some(T::KwNeeds) => {
                self.bump();
                Ok(BodyItem::Needs(self.fact_block()?))
            }
            Some(T::KwFails) => {
                self.bump();
                Ok(BodyItem::Fails(self.fact_block()?))
            }
            Some(T::KwThen) => {
                self.bump();
                Ok(BodyItem::Then(self.fact_block()?))
            }
            Some(T::KwChanges) => {
                self.bump();
                Ok(BodyItem::Changes(self.loc_block()?))
            }
            Some(T::Name) => {
                let name = self.expect_name()?;
                let ty = if self.eat(T::Colon).is_some() {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.expect(T::Eq, "`=`")?;
                let expr = self.expr()?;
                let span = self.span_from(name.span);
                Ok(BodyItem::Local {
                    name,
                    ty,
                    expr,
                    span,
                })
            }
            _ => {
                Err(self
                    .unexpected("`needs`, `fails`, `changes`, `then` or a local (`name = ...`)"))
            }
        }
    }

    /// `{ fact NL fact }`, possibly empty.
    fn fact_block(&mut self) -> PResult<FactBlock> {
        let start = self.expect(T::LBrace, "`{`")?.span;
        let exprs = if self.at(T::RBrace) {
            Vec::new()
        } else {
            self.facts()?
        };
        self.expect(T::RBrace, "a line break or `}`")?;
        Ok(FactBlock {
            exprs,
            span: self.span_from(start),
        })
    }

    fn facts(&mut self) -> PResult<Vec<Expr>> {
        let mut exprs = Vec::new();
        loop {
            match self.expr() {
                Ok(e) => exprs.push(e),
                Err(Fail) => self.recover_in_block(),
            }
            if self.eat(T::Newline).is_none() {
                break;
            }
        }
        Ok(exprs)
    }

    /// `{ place, place }` after `changes`: separated by commas or line breaks.
    fn loc_block(&mut self) -> PResult<FactBlock> {
        let start = self.expect(T::LBrace, "`{`")?.span;
        let mut exprs = Vec::new();
        loop {
            exprs.push(self.expr()?);
            if !self.eat_sep() {
                break;
            }
        }
        self.expect(T::RBrace, "`,`, a line break or `}`")?;
        Ok(FactBlock {
            exprs,
            span: self.span_from(start),
        })
    }

    // ---- types

    fn ty(&mut self) -> PResult<Type> {
        let start = self.here();
        let atom = self.type_atom()?;
        let suffix = match self.peek_kind() {
            Some(T::Question) => {
                self.bump();
                if self.at(T::LBrace) {
                    return Err(self.both_optional_and_refined());
                }
                TypeSuffix::Optional
            }
            Some(T::LBrace) => {
                self.bump();
                let facts = self.facts()?;
                self.expect(T::RBrace, "a line break or `}`")?;
                if self.at(T::Question) {
                    return Err(self.both_optional_and_refined());
                }
                TypeSuffix::Refined(facts)
            }
            _ => TypeSuffix::None,
        };
        Ok(Type {
            atom,
            suffix,
            span: self.span_from(start),
        })
    }

    fn both_optional_and_refined(&mut self) -> Fail {
        let span = self.here();
        self.special(
            codes::OPTIONAL_AND_REFINED,
            "a type can be optional or refined, not both",
            span,
            "a second suffix here",
            "name the refined type first, then make that optional: `type Short = String { it.length <= 5 }` and `Short?`",
        )
    }

    /// A type with no refinement, as in an action's result.
    fn ty_no_ref(&mut self) -> PResult<Type> {
        let start = self.here();
        let atom = self.type_atom()?;
        let suffix = if self.eat(T::Question).is_some() {
            TypeSuffix::Optional
        } else {
            TypeSuffix::None
        };
        Ok(Type {
            atom,
            suffix,
            span: self.span_from(start),
        })
    }

    fn type_atom(&mut self) -> PResult<TypeAtom> {
        if self.at(T::LBrace) {
            return Ok(TypeAtom::Structural(self.fields()?));
        }
        if !self.at(T::UName) {
            return Err(self.unexpected("a type"));
        }
        let path = self.path(T::Dot)?;
        let mut args = Vec::new();
        if self.eat(T::LAngle).is_some() {
            loop {
                args.push(self.ty()?);
                if self.eat(T::Comma).is_none() {
                    break;
                }
            }
            self.expect(T::RAngle, "`,` or `>`")?;
        }
        Ok(TypeAtom::Named { path, args })
    }

    // ---- expressions

    fn mk(&self, start: Span, kind: ExprKind) -> Expr {
        Expr {
            kind,
            span: self.span_from(start),
        }
    }

    fn binary(&self, op: BinaryOp, lhs: Expr, rhs: Expr) -> Expr {
        let span = lhs.span.cover(rhs.span);
        Expr {
            kind: ExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            span,
        }
    }

    pub(crate) fn expr(&mut self) -> PResult<Expr> {
        if self.at(T::KwIf) {
            let start = self.bump().span;
            self.expect(T::LParen, "`(` after `if`")?;
            let cond = self.expr()?;
            self.expect(T::RParen, "`)`")?;
            self.eat(T::Newline);
            let then = self.expr()?;
            self.expect(T::KwElse, "`else`")?;
            let els = self.expr()?;
            return Ok(self.mk(
                start,
                ExprKind::If {
                    cond: Box::new(cond),
                    then: Box::new(then),
                    els: Box::new(els),
                },
            ));
        }
        let lhs = self.implies()?;
        if self.eat(T::KwWhen).is_some() {
            let rhs = self.implies()?;
            return Ok(self.binary(BinaryOp::When, lhs, rhs));
        }
        Ok(lhs)
    }

    fn implies(&mut self) -> PResult<Expr> {
        let lhs = self.or()?;
        if self.eat(T::FatArrow).is_some() {
            let rhs = self.implies()?;
            return Ok(self.binary(BinaryOp::Implies, lhs, rhs));
        }
        Ok(lhs)
    }

    fn or(&mut self) -> PResult<Expr> {
        let mut lhs = self.and()?;
        while self.eat(T::OrOr).is_some() {
            let rhs = self.and()?;
            lhs = self.binary(BinaryOp::Or, lhs, rhs);
        }
        Ok(lhs)
    }

    fn and(&mut self) -> PResult<Expr> {
        let mut lhs = self.equality()?;
        while self.eat(T::AndAnd).is_some() {
            let rhs = self.equality()?;
            lhs = self.binary(BinaryOp::And, lhs, rhs);
        }
        Ok(lhs)
    }

    fn equality(&mut self) -> PResult<Expr> {
        let lhs = self.relation()?;
        let op = match self.peek_kind() {
            Some(T::EqEq) => BinaryOp::Eq,
            Some(T::NotEq) => BinaryOp::Ne,
            _ => return Ok(lhs),
        };
        self.bump();
        let rhs = self.relation()?;
        if matches!(self.peek_kind(), Some(T::EqEq | T::NotEq)) {
            return Err(self.chained());
        }
        Ok(self.binary(op, lhs, rhs))
    }

    fn chained(&mut self) -> Fail {
        let span = self.here();
        self.special(
            codes::CHAINED_COMPARISON,
            "comparisons do not chain",
            span,
            "a second comparison here",
            "join them with `&&`, for example `a == b && b == c`",
        )
    }

    fn rel_op(&self) -> Option<BinaryOp> {
        Some(match self.peek_kind()? {
            T::Lt => BinaryOp::Lt,
            T::LtEq => BinaryOp::Le,
            T::Gt => BinaryOp::Gt,
            T::GtEq => BinaryOp::Ge,
            T::KwIn => BinaryOp::In,
            T::NotIn => BinaryOp::NotIn,
            _ => return None,
        })
    }

    fn relation(&mut self) -> PResult<Expr> {
        let lhs = self.elvis()?;
        if self.at(T::LAngle) {
            let span = self.here();
            return Err(self.special(
                codes::TYPE_ARGS_IN_EXPR,
                "`<` right after an upper-case name opens type arguments",
                span,
                "read as the start of type arguments",
                "to compare, put a space before `<`, as in `Max < limit`",
            ));
        }
        if self.eat(T::KwIs).is_some() {
            let ty = self.path(T::Dot)?;
            let span = lhs.span.cover(ty.span);
            return Ok(Expr {
                kind: ExprKind::Is {
                    expr: Box::new(lhs),
                    ty,
                },
                span,
            });
        }
        let Some(op) = self.rel_op() else {
            return Ok(lhs);
        };
        self.bump();
        let rhs = self.elvis()?;
        if self.rel_op().is_some() || self.at(T::KwIs) {
            return Err(self.chained());
        }
        Ok(self.binary(op, lhs, rhs))
    }

    fn elvis(&mut self) -> PResult<Expr> {
        let mut lhs = self.sum()?;
        while self.eat(T::Elvis).is_some() {
            let rhs = self.sum()?;
            lhs = self.binary(BinaryOp::Elvis, lhs, rhs);
        }
        Ok(lhs)
    }

    fn sum(&mut self) -> PResult<Expr> {
        let mut lhs = self.product()?;
        loop {
            let op = match self.peek_kind() {
                Some(T::Plus) => BinaryOp::Add,
                Some(T::Minus) => BinaryOp::Sub,
                _ => return Ok(lhs),
            };
            self.bump();
            let rhs = self.product()?;
            lhs = self.binary(op, lhs, rhs);
        }
    }

    fn product(&mut self) -> PResult<Expr> {
        let mut lhs = self.unary()?;
        loop {
            let op = match self.peek_kind() {
                Some(T::Star) => BinaryOp::Mul,
                Some(T::Slash) => BinaryOp::Div,
                _ => return Ok(lhs),
            };
            self.bump();
            let rhs = self.unary()?;
            lhs = self.binary(op, lhs, rhs);
        }
    }

    fn unary(&mut self) -> PResult<Expr> {
        let op = match self.peek_kind() {
            Some(T::Bang) => UnaryOp::Not,
            Some(T::Minus) => UnaryOp::Neg,
            _ => return self.postfix(true),
        };
        let start = self.bump().span;
        let expr = self.unary()?;
        Ok(self.mk(
            start,
            ExprKind::Unary {
                op,
                expr: Box::new(expr),
            },
        ))
    }

    /// Postfix operations. `full` allows `?.`, `[..]` and trailing
    /// lambdas; the duration after `within` allows only `.` and calls.
    fn postfix(&mut self, full: bool) -> PResult<Expr> {
        let start = self.here();
        let mut e = self.primary()?;
        loop {
            match self.peek_kind() {
                Some(T::Dot) => {
                    self.bump();
                    let name = self.member_name()?;
                    e = self.mk(
                        start,
                        ExprKind::Member {
                            expr: Box::new(e),
                            name,
                            safe: false,
                        },
                    );
                }
                Some(T::QuestionDot) if full => {
                    self.bump();
                    let name = self.member_name()?;
                    e = self.mk(
                        start,
                        ExprKind::Member {
                            expr: Box::new(e),
                            name,
                            safe: true,
                        },
                    );
                }
                Some(T::LBracket) if full => {
                    self.bump();
                    let index = self.expr()?;
                    self.expect(T::RBracket, "`]`")?;
                    e = self.mk(
                        start,
                        ExprKind::Index {
                            expr: Box::new(e),
                            index: Box::new(index),
                        },
                    );
                }
                Some(T::LParen) => {
                    let args = self.args()?;
                    e = self.mk(
                        start,
                        ExprKind::Call {
                            callee: Box::new(e),
                            args,
                        },
                    );
                }
                Some(T::LBrace) if full => {
                    let lambda = self.lambda()?;
                    e = self.mk(
                        start,
                        ExprKind::TrailingLambda {
                            callee: Box::new(e),
                            lambda: Box::new(lambda),
                        },
                    );
                }
                _ => return Ok(e),
            }
        }
    }

    fn duration(&mut self) -> PResult<Expr> {
        self.postfix(false)
    }

    fn member_name(&mut self) -> PResult<Ident> {
        match self.peek_kind() {
            Some(T::Name | T::UName) => {
                let t = self.bump();
                Ok(self.ident(t))
            }
            _ => Err(self.unexpected("a member name")),
        }
    }

    fn args(&mut self) -> PResult<Vec<Expr>> {
        self.expect(T::LParen, "`(`")?;
        let mut args = Vec::new();
        if self.eat(T::RParen).is_some() {
            return Ok(args);
        }
        loop {
            if self.at(T::Name) && self.nth_kind(1) == Some(T::Colon) {
                let span = self.here();
                return Err(self.special(
                    codes::NAMED_ARGUMENT,
                    "arguments are positional",
                    span,
                    "a named argument",
                    "drop the `name:` and pass the values in order, as in `Line(s, 2)`",
                ));
            }
            args.push(if self.at(T::LBrace) {
                self.lambda()?
            } else {
                self.expr()?
            });
            if self.eat(T::Comma).is_none() {
                break;
            }
        }
        self.expect(T::RParen, "`,` or `)`")?;
        Ok(args)
    }

    /// Whether `{` starts lambda parameters: `{ a, b ->` or `{ (a, b) ->`.
    /// Call it with `{` as the next token.
    fn lambda_params_len(&self) -> Option<usize> {
        let mut i = 1;
        let parens = self.nth_kind(i) == Some(T::LParen);
        if parens {
            i += 1;
        }
        loop {
            if self.nth_kind(i) != Some(T::Name) {
                return None;
            }
            i += 1;
            if self.nth_kind(i) == Some(T::Comma) {
                i += 1;
            } else {
                break;
            }
        }
        if parens {
            if self.nth_kind(i) != Some(T::RParen) {
                return None;
            }
            i += 1;
        }
        (self.nth_kind(i) == Some(T::Arrow)).then_some(i)
    }

    fn lambda(&mut self) -> PResult<Expr> {
        let has_params = self.lambda_params_len().is_some();
        let start = self.expect(T::LBrace, "`{`")?.span;
        let params = if has_params {
            let mut names = Vec::new();
            let parens = self.eat(T::LParen).is_some();
            loop {
                names.push(self.expect_name()?);
                if self.eat(T::Comma).is_none() {
                    break;
                }
            }
            if parens {
                self.expect(T::RParen, "`)`")?;
            }
            self.expect(T::Arrow, "`->`")?;
            Some(names)
        } else {
            None
        };
        let body = self.expr()?;
        self.expect(T::RBrace, "`}` to end the lambda")?;
        Ok(self.mk(
            start,
            ExprKind::Lambda {
                params,
                body: Box::new(body),
            },
        ))
    }

    fn primary(&mut self) -> PResult<Expr> {
        let Some(tok) = self.peek() else {
            return Err(self.unexpected("an expression"));
        };
        let kind = match tok.kind {
            T::Number => ExprKind::Number(self.text(tok)),
            T::String => ExprKind::String(self.text(tok)),
            T::Name => ExprKind::Name(self.text(tok)),
            T::UName => ExprKind::UName(self.text(tok)),
            T::KwTrue => ExprKind::True,
            T::KwFalse => ExprKind::False,
            T::KwNull => ExprKind::Null,
            T::KwIt => ExprKind::It,
            T::KwBefore => ExprKind::Before,
            T::KwAfter => ExprKind::After,
            T::LParen => {
                self.bump();
                let inner = self.expr()?;
                self.expect(T::RParen, "`)`")?;
                return Ok(Expr {
                    kind: inner.kind,
                    span: self.span_from(tok.span),
                });
            }
            T::LBracket => {
                return Err(self.special(
                    codes::LIST_LITERAL,
                    "Usef has no list literals",
                    tok.span,
                    "a list literal starts here",
                    "use a function from the standard library to build or test lists",
                ));
            }
            _ => return Err(self.unexpected("an expression")),
        };
        self.bump();
        Ok(Expr {
            kind,
            span: tok.span,
        })
    }
}

/// Operators that only ever join two operands, so they cannot start a line.
/// `-` is left out because `-x` can start a fact on its own.
fn is_binary_operator(kind: T) -> bool {
    matches!(
        kind,
        T::AndAnd
            | T::OrOr
            | T::FatArrow
            | T::EqEq
            | T::NotEq
            | T::Lt
            | T::LtEq
            | T::Gt
            | T::GtEq
            | T::Plus
            | T::Star
            | T::Slash
            | T::Elvis
            | T::KwIn
            | T::NotIn
            | T::KwIs
            | T::KwWhen
            | T::Pipe
    )
}
