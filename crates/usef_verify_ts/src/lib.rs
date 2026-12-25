//! Reads an implementation written in TypeScript and lowers its action
//! bodies to the verifier's IR (`usef_verify::ir`).
//!
//! An implementation file implements one contract module: it exports an
//! object typed with that module's generated `Api`, whose methods are the
//! module's operations.
//!
//! ```ts
//! import * as $ from "../gen/runtime.js";
//! import * as Todos from "../gen/todos.js";
//!
//! export const impl: Todos.Api = {
//!   async add(ctx, title) { ... },
//! };
//! ```
//!
//! Only a small part of TypeScript is read for now: `const` and `let`,
//! `if`/`else`, `return`, assignments, calls, member access, object and
//! array literals, arrow functions with an expression body, `as`, `!`, and
//! the usual operators. Anything else is reported with its line, never
//! skipped, so a body is verified as written or not at all.

use oxc_allocator::Allocator;
use oxc_ast::ast;
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};
use usef_diagnostics::{Code, Diagnostic};
use usef_span::{FileId, Span};
use usef_verify::ir::*;

/// The code can't be read as TypeScript.
pub const SYNTAX: Code = Code("T0001");
/// A construct the verifier doesn't read yet.
pub const UNSUPPORTED: Code = Code("T0002");
/// The file has no implementation object.
pub const NO_IMPL: Code = Code("T0003");

/// Read one implementation file.
pub fn parse(file: FileId, text: &str) -> (Option<Impl>, Vec<Diagnostic>) {
    let alloc = Allocator::default();
    let ret = Parser::new(&alloc, text, SourceType::ts()).parse();
    let mut l = Lower {
        file,
        text,
        diagnostics: Vec::new(),
    };
    if !ret.errors.is_empty() {
        for e in &ret.errors {
            let span = e
                .labels
                .as_ref()
                .and_then(|ls| ls.first())
                .map(|s| Span::new(s.offset(), s.offset() + s.len()))
                .unwrap_or(Span::at(0));
            l.diagnostics.push(
                Diagnostic::error(SYNTAX, e.message.to_string())
                    .in_file(file)
                    .primary(span, "here"),
            );
        }
        return (None, l.diagnostics);
    }
    let found = l.program(&ret.program);
    if found.is_none() && l.diagnostics.is_empty() {
        l.diagnostics.push(
            Diagnostic::error(NO_IMPL, "no implementation in this file")
                .in_file(file)
                .primary(Span::at(0), "here")
                .note("export an object typed with the module's generated Api: `export const impl: Todos.Api = { ... }`"),
        );
    }
    (found, l.diagnostics)
}

struct Lower<'s> {
    file: FileId,
    text: &'s str,
    diagnostics: Vec<Diagnostic>,
}

fn sp(s: oxc_span::Span) -> Span {
    Span::new(s.start as usize, s.end as usize)
}

impl Lower<'_> {
    fn unsupported(&mut self, span: oxc_span::Span, what: &str) {
        self.diagnostics.push(
            Diagnostic::error(UNSUPPORTED, format!("the verifier doesn't read {what} yet"))
                .in_file(self.file)
                .primary(sp(span), "here")
                .note("write it with const, let, if, return, calls and plain expressions"),
        );
    }

    fn program(&mut self, p: &ast::Program) -> Option<Impl> {
        let mut imports = Vec::new();
        let mut found = None;
        let mut helpers = Vec::new();
        for s in &p.body {
            match s {
                ast::Statement::FunctionDeclaration(f) => {
                    if let Some(h) = self.helper(f) {
                        helpers.push(h);
                    }
                }
                ast::Statement::ImportDeclaration(d) => {
                    let source = d.source.value.as_str();
                    let stem = source
                        .rsplit('/')
                        .next()
                        .unwrap_or(source)
                        .trim_end_matches(".js")
                        .trim_end_matches(".ts")
                        .to_string();
                    for spec in d.specifiers.iter().flatten() {
                        match spec {
                            ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(n) => {
                                imports.push((n.local.name.to_string(), stem.clone()));
                            }
                            other => self.unsupported(
                                other.span(),
                                "named imports (use `import * as X from ...`)",
                            ),
                        }
                    }
                }
                ast::Statement::ExportNamedDeclaration(d) => match &d.declaration {
                    Some(ast::Declaration::VariableDeclaration(v)) => {
                        for decl in &v.declarations {
                            if let Some(i) = self.impl_object(decl) {
                                if found.is_some() {
                                    self.unsupported(decl.span, "a second implementation object");
                                } else {
                                    found = Some(i);
                                }
                            }
                        }
                    }
                    Some(ast::Declaration::TSTypeAliasDeclaration(_))
                    | Some(ast::Declaration::TSInterfaceDeclaration(_)) => {}
                    _ => self.unsupported(d.span, "this export"),
                },
                ast::Statement::TSTypeAliasDeclaration(_)
                | ast::Statement::TSInterfaceDeclaration(_)
                | ast::Statement::EmptyStatement(_) => {}
                other => self.unsupported(
                    other.span(),
                    "top-level code other than imports and the implementation object",
                ),
            }
        }
        found.map(|mut i| {
            i.imports = imports;
            i.helpers = helpers;
            i
        })
    }

    /// `function name(a: T, b: U): R { ... }` at the top of the file.
    fn helper(&mut self, f: &ast::Function) -> Option<Helper> {
        let Some(id) = &f.id else {
            self.unsupported(f.span, "a function without a name");
            return None;
        };
        if f.r#async || f.generator {
            self.unsupported(
                f.span,
                "an async helper function (make the calls in the method, and pass what they gave)",
            );
            return None;
        }
        let mut params = Vec::new();
        for p in &f.params.items {
            match &p.pattern.kind {
                ast::BindingPatternKind::BindingIdentifier(b) => {
                    let ty = p
                        .pattern
                        .type_annotation
                        .as_ref()
                        .and_then(|a| self.quiet_type_ref(&a.type_annotation));
                    params.push((b.name.to_string(), ty));
                }
                _ => self.unsupported(p.span, "a destructured parameter"),
            }
        }
        let ret = f
            .return_type
            .as_ref()
            .and_then(|a| self.quiet_type_ref(&a.type_annotation));
        let body = match &f.body {
            Some(b) => self.block(&b.statements),
            None => Vec::new(),
        };
        Some(Helper {
            name: id.name.to_string(),
            params,
            ret,
            body,
            span: sp(f.span),
        })
    }

    /// A type the verifier may not know (such as the type of `ctx`):
    /// none then, without a complaint.
    fn quiet_type_ref(&mut self, t: &ast::TSType) -> Option<TypeRef> {
        let n = self.diagnostics.len();
        let r = self.type_ref(t);
        self.diagnostics.truncate(n);
        r
    }

    /// `impl: Mod.Api = { ... }`.
    fn impl_object(&mut self, d: &ast::VariableDeclarator) -> Option<Impl> {
        let ann = d.id.type_annotation.as_ref()?;
        let ty = self.type_ref(&ann.type_annotation)?;
        if ty.path.len() != 2 || ty.path[1] != "Api" {
            return None;
        }
        let Some(ast::Expression::ObjectExpression(obj)) = &d.init else {
            self.unsupported(d.span, "an implementation that isn't an object literal");
            return None;
        };
        let mut methods = Vec::new();
        for p in &obj.properties {
            let ast::ObjectPropertyKind::ObjectProperty(p) = p else {
                self.unsupported(p.span(), "a spread in the implementation object");
                continue;
            };
            let Some(name) = p.key.static_name() else {
                self.unsupported(p.span, "a computed method name");
                continue;
            };
            let name = name.to_string();
            match &p.value {
                ast::Expression::FunctionExpression(f) => {
                    let params = self.params(&f.params);
                    let body = match &f.body {
                        Some(b) => self.block(&b.statements),
                        None => Vec::new(),
                    };
                    methods.push(Method {
                        name,
                        params,
                        body,
                        span: sp(p.span),
                    });
                }
                ast::Expression::ArrowFunctionExpression(f) => {
                    let params = self.params(&f.params);
                    let body = if f.expression {
                        match f.body.statements.first() {
                            Some(ast::Statement::ExpressionStatement(e)) => {
                                let x = self.expr(&e.expression);
                                vec![Stmt {
                                    kind: StmtKind::Return(x),
                                    span: sp(e.span),
                                }]
                            }
                            _ => Vec::new(),
                        }
                    } else {
                        self.block(&f.body.statements)
                    };
                    methods.push(Method {
                        name,
                        params,
                        body,
                        span: sp(p.span),
                    });
                }
                other => self.unsupported(other.span(), "a method that isn't a function"),
            }
        }
        Some(Impl {
            file: self.file,
            module: ty.path[0].clone(),
            imports: Vec::new(),
            helpers: Vec::new(),
            methods,
            span: sp(d.span),
        })
    }

    fn params(&mut self, ps: &ast::FormalParameters) -> Vec<String> {
        let mut out = Vec::new();
        for p in &ps.items {
            match &p.pattern.kind {
                ast::BindingPatternKind::BindingIdentifier(id) => out.push(id.name.to_string()),
                _ => self.unsupported(p.span, "a destructured parameter"),
            }
        }
        if let Some(r) = &ps.rest {
            self.unsupported(r.span, "a rest parameter");
        }
        out
    }

    fn block(&mut self, ss: &[ast::Statement]) -> Vec<Stmt> {
        let mut out = Vec::new();
        for s in ss {
            self.stmt(s, &mut out);
        }
        out
    }

    fn stmt(&mut self, s: &ast::Statement, out: &mut Vec<Stmt>) {
        let span = sp(s.span());
        match s {
            ast::Statement::VariableDeclaration(v) => {
                let mutable = match v.kind {
                    ast::VariableDeclarationKind::Const => false,
                    ast::VariableDeclarationKind::Let => true,
                    _ => {
                        self.unsupported(v.span, "`var` (use const or let)");
                        return;
                    }
                };
                for d in &v.declarations {
                    let ast::BindingPatternKind::BindingIdentifier(id) = &d.id.kind else {
                        self.unsupported(d.span, "a destructuring declaration");
                        continue;
                    };
                    let Some(init) = &d.init else {
                        self.unsupported(d.span, "a declaration without a value");
                        continue;
                    };
                    let ty =
                        d.id.type_annotation
                            .as_ref()
                            .and_then(|a| self.type_ref(&a.type_annotation));
                    let value = self.expr(init);
                    out.push(Stmt {
                        kind: StmtKind::Let {
                            name: id.name.to_string(),
                            ty,
                            value,
                            mutable,
                        },
                        span: sp(d.span),
                    });
                }
            }
            ast::Statement::ExpressionStatement(e) => match &e.expression {
                ast::Expression::AssignmentExpression(a) => {
                    if a.operator != ast::AssignmentOperator::Assign {
                        self.unsupported(a.span, "compound assignment (write `x = x + 1`)");
                        return;
                    }
                    let ast::AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else {
                        self.unsupported(
                            a.span,
                            "assigning to a field (build a new record with `{ ...r, field: v }`)",
                        );
                        return;
                    };
                    let value = self.expr(&a.right);
                    out.push(Stmt {
                        kind: StmtKind::Assign {
                            name: id.name.to_string(),
                            value,
                        },
                        span,
                    });
                }
                other => {
                    let x = self.expr(other);
                    out.push(Stmt {
                        kind: StmtKind::Expr(x),
                        span,
                    });
                }
            },
            ast::Statement::IfStatement(i) => {
                let cond = self.expr(&i.test);
                let mut then = Vec::new();
                self.stmt(&i.consequent, &mut then);
                let mut els = Vec::new();
                if let Some(a) = &i.alternate {
                    self.stmt(a, &mut els);
                }
                out.push(Stmt {
                    kind: StmtKind::If { cond, then, els },
                    span,
                });
            }
            ast::Statement::BlockStatement(b) => {
                // a block only groups; names declared in it stay in it,
                // which the verifier's scopes follow for `if` branches
                for s in &b.body {
                    self.stmt(s, out);
                }
            }
            ast::Statement::ReturnStatement(r) => {
                let value = match &r.argument {
                    Some(a) => self.expr(a),
                    None => Expr {
                        kind: ExprKind::Undefined,
                        span,
                    },
                };
                out.push(Stmt {
                    kind: StmtKind::Return(value),
                    span,
                });
            }
            ast::Statement::EmptyStatement(_) => {}
            ast::Statement::WhileStatement(w) if matches!(w.test, ast::Expression::BooleanLiteral(ref b) if b.value) =>
            {
                let mut body = Vec::new();
                self.stmt(&w.body, &mut body);
                out.push(Stmt {
                    kind: StmtKind::Loop(body),
                    span,
                });
            }
            ast::Statement::ForOfStatement(f) if !f.r#await => {
                let name = match &f.left {
                    ast::ForStatementLeft::VariableDeclaration(v)
                        if v.kind == ast::VariableDeclarationKind::Const
                            && v.declarations.len() == 1 =>
                    {
                        match &v.declarations[0].id.kind {
                            ast::BindingPatternKind::BindingIdentifier(id) => {
                                Some(id.name.to_string())
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let Some(name) = name else {
                    self.unsupported(f.span, "a `for` loop other than `for (const x of e)`");
                    return;
                };
                let iter = self.expr(&f.right);
                let mut body = Vec::new();
                self.stmt(&f.body, &mut body);
                out.push(Stmt {
                    kind: StmtKind::ForOf { name, iter, body },
                    span,
                });
            }
            ast::Statement::ForStatement(_)
            | ast::Statement::ForOfStatement(_)
            | ast::Statement::ForInStatement(_)
            | ast::Statement::WhileStatement(_)
            | ast::Statement::DoWhileStatement(_) => self.unsupported(
                s.span(),
                "loops other than `while (true)` and `for (const x of e)`",
            ),
            ast::Statement::ThrowStatement(t) => {
                let x = self.expr(&t.argument);
                out.push(Stmt {
                    kind: StmtKind::Throw(x),
                    span,
                });
            }
            ast::Statement::TryStatement(_) => self.unsupported(
                s.span(),
                "catching exceptions (return `$.err(...)` for a contract error)",
            ),
            ast::Statement::SwitchStatement(_) => {
                self.unsupported(s.span(), "`switch` (use if and else)")
            }
            _ => self.unsupported(s.span(), "this statement"),
        }
    }

    fn type_ref(&mut self, t: &ast::TSType) -> Option<TypeRef> {
        let span = sp(t.span());
        match t {
            ast::TSType::TSTypeReference(r) => {
                let mut path = Vec::new();
                name_path(&r.type_name, &mut path);
                let mut args = Vec::new();
                if let Some(a) = &r.type_arguments {
                    for p in &a.params {
                        args.push(self.type_ref(p)?);
                    }
                }
                Some(TypeRef {
                    path,
                    args,
                    nullable: false,
                    span,
                })
            }
            ast::TSType::TSStringKeyword(_) => Some(simple("string", span)),
            ast::TSType::TSNumberKeyword(_) => Some(simple("number", span)),
            ast::TSType::TSBooleanKeyword(_) => Some(simple("boolean", span)),
            ast::TSType::TSBigIntKeyword(_) => Some(simple("bigint", span)),
            ast::TSType::TSParenthesizedType(p) => self.type_ref(&p.type_annotation),
            ast::TSType::TSUnionType(u) => {
                let mut rest: Vec<&ast::TSType> = Vec::new();
                let mut nullable = false;
                for t in &u.types {
                    if matches!(t, ast::TSType::TSNullKeyword(_)) {
                        nullable = true;
                    } else {
                        rest.push(t);
                    }
                }
                if nullable && rest.len() == 1 {
                    let mut r = self.type_ref(rest[0])?;
                    r.nullable = true;
                    r.span = span;
                    Some(r)
                } else {
                    self.unsupported(t.span(), "a union type other than `T | null`");
                    None
                }
            }
            _ => {
                self.unsupported(t.span(), "this type");
                None
            }
        }
    }

    fn expr(&mut self, e: &ast::Expression) -> Expr {
        let span = sp(e.span());
        let mk = |kind| Expr { kind, span };
        let bx = |l: &mut Self, e: &ast::Expression| Box::new(l.expr(e));
        match e {
            ast::Expression::NullLiteral(_) => mk(ExprKind::Null),
            ast::Expression::BooleanLiteral(b) => mk(ExprKind::Bool(b.value)),
            ast::Expression::NumericLiteral(n) => {
                let raw = self.text[n.span.start as usize..n.span.end as usize].replace('_', "");
                if raw.contains(['.', 'e', 'E', 'x', 'X', 'o', 'O', 'b', 'B']) {
                    self.unsupported(
                        n.span,
                        "a number written other than in whole decimal digits",
                    );
                }
                mk(ExprKind::Number(raw))
            }
            ast::Expression::BigIntLiteral(n) => {
                let raw = self.text[n.span.start as usize..n.span.end as usize]
                    .trim_end_matches('n')
                    .replace('_', "");
                mk(ExprKind::BigInt(raw))
            }
            ast::Expression::StringLiteral(s) => mk(ExprKind::String(s.value.to_string())),
            ast::Expression::Identifier(id) => match id.name.as_str() {
                "undefined" => mk(ExprKind::Undefined),
                n => mk(ExprKind::Var(n.to_string())),
            },
            ast::Expression::ParenthesizedExpression(p) => self.expr(&p.expression),
            ast::Expression::StaticMemberExpression(m) => mk(ExprKind::Field {
                expr: bx(self, &m.object),
                name: m.property.name.to_string(),
                optional: m.optional,
            }),
            ast::Expression::ComputedMemberExpression(m) => {
                if m.optional {
                    self.unsupported(m.span, "`?.[...]`");
                }
                mk(ExprKind::Index {
                    expr: bx(self, &m.object),
                    index: bx(self, &m.expression),
                })
            }
            ast::Expression::ChainExpression(c) => match &c.expression {
                ast::ChainElement::CallExpression(call) => self.call(call),
                ast::ChainElement::StaticMemberExpression(m) => mk(ExprKind::Field {
                    expr: bx(self, &m.object),
                    name: m.property.name.to_string(),
                    optional: m.optional,
                }),
                ast::ChainElement::TSNonNullExpression(n) => {
                    mk(ExprKind::NonNull(bx(self, &n.expression)))
                }
                _ => {
                    self.unsupported(c.span, "this optional chain");
                    mk(ExprKind::Undefined)
                }
            },
            ast::Expression::CallExpression(c) => self.call(c),
            ast::Expression::AwaitExpression(a) => mk(ExprKind::Await(bx(self, &a.argument))),
            ast::Expression::NewExpression(n) => {
                let callee = bx(self, &n.callee);
                let mut args = Vec::new();
                for a in &n.arguments {
                    match a.as_expression() {
                        Some(x) => args.push(self.expr(x)),
                        None => self.unsupported(n.span, "a spread argument"),
                    }
                }
                mk(ExprKind::New { callee, args })
            }
            ast::Expression::UnaryExpression(u) => match u.operator {
                ast::UnaryOperator::LogicalNot => mk(ExprKind::Unary {
                    op: UnOp::Not,
                    expr: bx(self, &u.argument),
                }),
                ast::UnaryOperator::UnaryNegation => mk(ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: bx(self, &u.argument),
                }),
                ast::UnaryOperator::Void => mk(ExprKind::Undefined),
                _ => {
                    self.unsupported(u.span, "this operator");
                    mk(ExprKind::Undefined)
                }
            },
            ast::Expression::BinaryExpression(b) => {
                use ast::BinaryOperator as B;
                let null_side = matches!(b.left, ast::Expression::NullLiteral(_))
                    || matches!(b.right, ast::Expression::NullLiteral(_));
                let op = match b.operator {
                    B::StrictEquality => BinOp::Eq,
                    B::StrictInequality => BinOp::Ne,
                    B::Equality if null_side => BinOp::Eq,
                    B::Inequality if null_side => BinOp::Ne,
                    B::LessThan => BinOp::Lt,
                    B::LessEqualThan => BinOp::Le,
                    B::GreaterThan => BinOp::Gt,
                    B::GreaterEqualThan => BinOp::Ge,
                    B::Addition => BinOp::Add,
                    B::Subtraction => BinOp::Sub,
                    B::Multiplication => BinOp::Mul,
                    B::Division => BinOp::Div,
                    B::Equality | B::Inequality => {
                        self.unsupported(b.span, "`==` and `!=` other than with null (use `===`)");
                        BinOp::Eq
                    }
                    _ => {
                        self.unsupported(b.span, "this operator");
                        BinOp::Eq
                    }
                };
                mk(ExprKind::Binary {
                    op,
                    lhs: bx(self, &b.left),
                    rhs: bx(self, &b.right),
                })
            }
            ast::Expression::LogicalExpression(b) => {
                let op = match b.operator {
                    ast::LogicalOperator::And => BinOp::And,
                    ast::LogicalOperator::Or => BinOp::Or,
                    ast::LogicalOperator::Coalesce => BinOp::Coalesce,
                };
                mk(ExprKind::Binary {
                    op,
                    lhs: bx(self, &b.left),
                    rhs: bx(self, &b.right),
                })
            }
            ast::Expression::ConditionalExpression(c) => mk(ExprKind::Cond {
                cond: bx(self, &c.test),
                then: bx(self, &c.consequent),
                els: bx(self, &c.alternate),
            }),
            ast::Expression::ObjectExpression(o) => {
                let mut props = Vec::new();
                for p in &o.properties {
                    match p {
                        ast::ObjectPropertyKind::ObjectProperty(p) => {
                            if p.method || p.computed || p.kind != ast::PropertyKind::Init {
                                self.unsupported(p.span, "this kind of property");
                                continue;
                            }
                            let Some(name) = p.key.static_name() else {
                                self.unsupported(p.span, "a computed property name");
                                continue;
                            };
                            let value = self.expr(&p.value);
                            props.push(Prop::Field {
                                name: name.to_string(),
                                value,
                            });
                        }
                        ast::ObjectPropertyKind::SpreadProperty(s) => {
                            props.push(Prop::Spread(self.expr(&s.argument)))
                        }
                    }
                }
                mk(ExprKind::Object(props))
            }
            ast::Expression::ArrayExpression(a) => {
                let mut items = Vec::new();
                for el in &a.elements {
                    match el {
                        ast::ArrayExpressionElement::SpreadElement(s) => {
                            self.unsupported(s.span, "a spread in an array")
                        }
                        ast::ArrayExpressionElement::Elision(s) => {
                            self.unsupported(s.span, "a hole in an array")
                        }
                        other => {
                            if let Some(x) = other.as_expression() {
                                items.push(self.expr(x));
                            }
                        }
                    }
                }
                mk(ExprKind::Array(items))
            }
            ast::Expression::ArrowFunctionExpression(f) => {
                let mut params = Vec::new();
                for p in &f.params.items {
                    match &p.pattern.kind {
                        ast::BindingPatternKind::BindingIdentifier(id) => {
                            params.push(Pattern::Name(id.name.to_string()))
                        }
                        ast::BindingPatternKind::ArrayPattern(a) => {
                            let mut names = Vec::new();
                            for el in &a.elements {
                                match el {
                                    None => names.push(None),
                                    Some(b) => match &b.kind {
                                        ast::BindingPatternKind::BindingIdentifier(id) => {
                                            names.push(Some(id.name.to_string()))
                                        }
                                        _ => self.unsupported(b.span(), "a nested pattern"),
                                    },
                                }
                            }
                            params.push(Pattern::Tuple(names));
                        }
                        _ => self.unsupported(p.span, "this parameter pattern"),
                    }
                }
                if f.r#async {
                    self.unsupported(f.span, "an async arrow function");
                }
                let body = if f.expression {
                    match f.body.statements.first() {
                        Some(ast::Statement::ExpressionStatement(s)) => self.expr(&s.expression),
                        _ => mk(ExprKind::Undefined),
                    }
                } else {
                    self.unsupported(f.span, "an arrow function with a block body");
                    mk(ExprKind::Undefined)
                };
                mk(ExprKind::Arrow {
                    params,
                    body: Box::new(body),
                })
            }
            ast::Expression::TSAsExpression(a) => {
                let inner = bx(self, &a.expression);
                match self.type_ref(&a.type_annotation) {
                    Some(ty) => mk(ExprKind::As { expr: inner, ty }),
                    None => *inner,
                }
            }
            ast::Expression::TSSatisfiesExpression(a) => self.expr(&a.expression),
            ast::Expression::TSNonNullExpression(n) => {
                mk(ExprKind::NonNull(bx(self, &n.expression)))
            }
            ast::Expression::TemplateLiteral(t) => {
                self.unsupported(t.span, "template strings (join with `+`)");
                mk(ExprKind::Undefined)
            }
            other => {
                self.unsupported(other.span(), "this expression");
                mk(ExprKind::Undefined)
            }
        }
    }

    fn call(&mut self, c: &ast::CallExpression) -> Expr {
        let mut args = Vec::new();
        for a in &c.arguments {
            match a {
                ast::Argument::SpreadElement(s) => self.unsupported(s.span, "a spread argument"),
                other => {
                    if let Some(x) = other.as_expression() {
                        args.push(self.expr(x));
                    }
                }
            }
        }
        let mut type_args = Vec::new();
        if let Some(ts) = &c.type_arguments {
            for t in &ts.params {
                if let Some(t) = self.quiet_type_ref(t) {
                    type_args.push(t);
                }
            }
        }
        Expr {
            kind: ExprKind::Call {
                callee: Box::new(self.expr(&c.callee)),
                args,
                type_args,
                optional: c.optional,
            },
            span: sp(c.span),
        }
    }
}

fn simple(name: &str, span: Span) -> TypeRef {
    TypeRef {
        path: vec![name.to_string()],
        args: Vec::new(),
        nullable: false,
        span,
    }
}

fn name_path(n: &ast::TSTypeName, out: &mut Vec<String>) {
    match n {
        ast::TSTypeName::IdentifierReference(id) => out.push(id.name.to_string()),
        ast::TSTypeName::QualifiedName(q) => {
            name_path(&q.left, out);
            out.push(q.right.name.to_string());
        }
        ast::TSTypeName::ThisExpression(_) => out.push("this".into()),
    }
}

#[cfg(test)]
mod tests;
