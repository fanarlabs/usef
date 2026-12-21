//! Typing expressions.
//!
//! Every expression becomes a typed [`hir::Expr`]. Where a value fits its
//! place only if the verifier proves something (that it isn't null, that
//! it meets a refinement, that a divisor isn't zero), the checker records
//! a proof obligation and carries on: the spec's narrowing by proof.

use std::collections::HashSet;

use vow_diagnostics::Diagnostic;
use vow_hir::{
    self as hir, DefId, DefKind, ExprKind, Fit, ModuleId, ObligationKind, StateView, Ty,
};
use vow_span::Span;
use vow_syntax::ast;

use crate::codes::*;
use crate::collect::unquote;
use crate::types::Num;
use crate::{Checker, UsesOf};

/// Where an expression is written. It decides how state is read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    /// A refinement or a record's rule: data only, no state.
    TypeFact,
    Rule,
    Fn,
    Lemma,
    /// An action's local.
    Local,
    Needs,
    Fails,
    Changes,
    Then,
    /// An automatic action's `on` block.
    On,
    Within,
    /// A store block's right-hand sides.
    Store,
}

impl Place {
    /// Inside actions and migrations state is written `before.x` or
    /// `after.x`, never bare.
    pub fn views(self) -> bool {
        matches!(
            self,
            Place::Local
                | Place::Needs
                | Place::Fails
                | Place::Changes
                | Place::Then
                | Place::On
                | Place::Within
        )
    }

    fn after_ok(self) -> bool {
        self == Place::Then
    }
}

/// The scope an expression is checked in.
pub(crate) struct Cx {
    pub module: ModuleId,
    pub def: DefId,
    pub place: Place,
    /// Parameters, locals, lambda parameters and, in a record's rule, the
    /// record's fields. Searched from the end.
    pub vars: Vec<(String, Ty)>,
    /// What `it` is, innermost last.
    pub it: Vec<Ty>,
    /// In a store block: the storage module named after `in`.
    pub provider: Option<ModuleId>,
    /// Whether the expression read the module's own state directly.
    pub reads_state: bool,
    /// The functions it called.
    pub calls: Vec<DefId>,
    /// Names of variables read, for the call-local order rule.
    pub used: HashSet<String>,
    /// `after.x` roots read, for the changes-versus-then rule.
    pub after_roots: Vec<(DefId, Span)>,
    /// Whether a call to another module's action is allowed: only as the
    /// whole expression of a local.
    pub allow_action_call: bool,
}

impl Cx {
    pub fn new(def: DefId, place: Place) -> Cx {
        Cx {
            module: def.module,
            def,
            place,
            vars: Vec::new(),
            it: Vec::new(),
            provider: None,
            reads_state: false,
            calls: Vec::new(),
            used: HashSet::new(),
            after_roots: Vec::new(),
            allow_action_call: false,
        }
    }

    fn var(&self, name: &str) -> Option<&Ty> {
        self.vars
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
    }
}

/// What a dotted, capitalised path such as `Payments.Outcome.Declined`
/// refers to.
pub(crate) enum Static {
    Module(ModuleId),
    Type(DefId),
    Variant(DefId, String),
    Value(DefId),
    /// `List.of`, `Set.empty`, ...
    Builtin(&'static str, String),
    /// `List`, `Set` or `Map` on its own.
    Collection(&'static str),
}

pub(crate) fn mk(kind: ExprKind, ty: Ty, span: Span) -> hir::Expr {
    hir::Expr { kind, ty, span }
}

pub(crate) fn err(span: Span) -> hir::Expr {
    mk(ExprKind::Error, Ty::Error, span)
}

/// A dotted path starting with a capitalised name: `A`, `A.b`, `A.B.C`.
pub(crate) fn dotted(e: &ast::Expr) -> Option<Vec<(&str, Span)>> {
    match &e.kind {
        ast::ExprKind::UName(n) => Some(vec![(n.as_str(), e.span)]),
        ast::ExprKind::Member {
            expr,
            name,
            safe: false,
        } => {
            let mut segs = dotted(expr)?;
            segs.push((name.text.as_str(), name.span));
            Some(segs)
        }
        _ => None,
    }
}

const DURATION_UNITS: &[(&str, hir::DurationUnit)] = &[
    ("second", hir::DurationUnit::Second),
    ("seconds", hir::DurationUnit::Second),
    ("minute", hir::DurationUnit::Minute),
    ("minutes", hir::DurationUnit::Minute),
    ("hour", hir::DurationUnit::Hour),
    ("hours", hir::DurationUnit::Hour),
    ("day", hir::DurationUnit::Day),
    ("days", hir::DurationUnit::Day),
];

impl<'p> Checker<'p> {
    pub(crate) fn obligation(&mut self, cx: &Cx, kind: ObligationKind, span: Span) {
        self.program.modules[cx.module.0 as usize]
            .obligations
            .push(hir::Obligation {
                kind,
                span,
                def: cx.def,
            });
    }

    /// Check that a value fits where `want` is expected: an error when it
    /// never does, an obligation when it does if proven.
    pub(crate) fn require_fit(&mut self, cx: &Cx, x: &hir::Expr, want: &Ty, what: &str) {
        match self.fits(&x.ty, want) {
            Fit::Yes => {}
            Fit::IfProven { non_null, refined } => {
                if non_null {
                    self.obligation(cx, ObligationKind::NonNull, x.span);
                }
                if refined {
                    self.obligation(cx, ObligationKind::Fits(want.clone()), x.span);
                }
            }
            Fit::No => {
                let (w, h) = (self.show(want), self.show(&x.ty));
                let mut d =
                    Diagnostic::error(MISMATCH, format!("{what} must be `{w}`, but this is `{h}`"))
                        .primary(x.span, format!("this is `{h}`"));
                if x.ty == Ty::Null {
                    d = d.note(format!(
                        "`{w}` is never null; write `{w}?` where a value may be missing"
                    ));
                }
                self.report(d);
            }
        }
    }

    pub(crate) fn expect(
        &mut self,
        cx: &mut Cx,
        e: &'p ast::Expr,
        want: &Ty,
        what: &str,
    ) -> hir::Expr {
        let x = self.expr(cx, e, Some(want));
        self.require_fit(cx, &x, want, what);
        x
    }

    /// A fact: an expression of type `Bool`.
    pub(crate) fn fact(&mut self, cx: &mut Cx, e: &'p ast::Expr) -> hir::Expr {
        let x = self.expr(cx, e, Some(&Ty::Bool));
        self.require_bool(&x);
        x
    }

    fn require_bool(&mut self, x: &hir::Expr) {
        if x.ty.is_unknown() || self.base(&x.ty) == Ty::Bool {
            return;
        }
        let h = self.show(&x.ty);
        let mut d = Diagnostic::error(
            NOT_BOOL,
            format!("a fact must be true or false, but this is `{h}`"),
        )
        .primary(x.span, format!("this is `{h}`"));
        if self.base(&x.ty) == Ty::Bool.optional() {
            d = d.note("it may be null; compare it, as in `x == true`");
        }
        self.report(d);
    }

    pub(crate) fn expr(
        &mut self,
        cx: &mut Cx,
        e: &'p ast::Expr,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let span = e.span;
        match &e.kind {
            ast::ExprKind::Number(s) => {
                let clean = s.replace('_', "");
                if clean.contains('.') {
                    mk(ExprKind::Decimal(clean), Ty::Decimal, span)
                } else {
                    mk(ExprKind::Int(clean), Ty::Int, span)
                }
            }
            ast::ExprKind::String(s) => mk(ExprKind::String(unquote(s)), Ty::String, span),
            ast::ExprKind::True => mk(ExprKind::Bool(true), Ty::Bool, span),
            ast::ExprKind::False => mk(ExprKind::Bool(false), Ty::Bool, span),
            ast::ExprKind::Null => mk(ExprKind::Null, Ty::Null, span),
            ast::ExprKind::It => self.it_ref(cx, span),
            ast::ExprKind::Before | ast::ExprKind::After => {
                let w = if matches!(e.kind, ast::ExprKind::Before) {
                    "before"
                } else {
                    "after"
                };
                self.report(
                    Diagnostic::error(NOT_HERE, format!("`{w}` on its own is not a value"))
                        .primary(span, format!("write `{w}.` and a state or function name")),
                );
                err(span)
            }
            ast::ExprKind::Name(n) => self.name_ref(cx, n, span),
            ast::ExprKind::UName(_) => self.static_value(cx, e),
            ast::ExprKind::Unary { op, expr } => self.unary(cx, *op, expr, span),
            ast::ExprKind::Binary { op, lhs, rhs } => {
                self.binary(cx, *op, lhs, rhs, span, expected)
            }
            ast::ExprKind::Is { expr, ty } => self.is_check(cx, expr, ty, span),
            ast::ExprKind::If { cond, then, els } => {
                let c = self.fact(cx, cond);
                let t = self.expr(cx, then, expected);
                let f = self.expr(cx, els, expected.or(Some(&t.ty)));
                let ty = match self.join(&t.ty, &f.ty) {
                    Some(ty) => ty,
                    None => {
                        let (a, b) = (self.show(&t.ty), self.show(&f.ty));
                        self.report(
                            Diagnostic::error(
                                MISMATCH,
                                "the two branches of this `if` have different types",
                            )
                            .primary(t.span, format!("this is `{a}`"))
                            .secondary(f.span, format!("this is `{b}`")),
                        );
                        Ty::Error
                    }
                };
                mk(
                    ExprKind::If {
                        cond: Box::new(c),
                        then: Box::new(t),
                        els: Box::new(f),
                    },
                    ty,
                    span,
                )
            }
            ast::ExprKind::Member { expr, name, safe } => self.member(cx, e, expr, name, *safe),
            ast::ExprKind::Index { expr, index } => self.index(cx, expr, index, span),
            ast::ExprKind::Call { callee, args } => {
                let args: Vec<&'p ast::Expr> = args.iter().collect();
                self.call(cx, callee, args, span, expected)
            }
            ast::ExprKind::TrailingLambda { callee, lambda } => match &callee.kind {
                ast::ExprKind::Call {
                    callee: inner,
                    args,
                } => {
                    let mut all: Vec<&'p ast::Expr> = args.iter().collect();
                    all.push(lambda);
                    self.call(cx, inner, all, span, expected)
                }
                _ => self.call(cx, callee, vec![&**lambda], span, expected),
            },
            ast::ExprKind::Lambda { .. } => {
                self.report(
                    Diagnostic::error(
                        LAMBDA,
                        "a lambda is only written after a collection operation",
                    )
                    .primary(span, "not expected here")
                    .note("as in `xs.filter { it > 0 }`; functions can't take lambdas"),
                );
                err(span)
            }
            ast::ExprKind::Error => err(span),
        }
    }

    fn it_ref(&mut self, cx: &mut Cx, span: Span) -> hir::Expr {
        match cx.it.last() {
            None => {
                self.report(
                    Diagnostic::error(NO_IT, "`it` means nothing here")
                        .primary(span, "no value is called `it` here")
                        .note("`it` is the value in a refinement `{ ... }` or a lambda without named parameters"),
                );
                err(span)
            }
            Some(ty) => {
                let ty = ty.clone();
                if cx.it.len() >= 2 {
                    self.report(
                        Diagnostic::error(NESTED_IT, "this `it` is inside another `it`")
                            .primary(span, "which value is this?")
                            .note("name the inner lambda's parameter, as in `{ it.lines.map { l -> l.sku } }`"),
                    );
                }
                mk(ExprKind::It, ty, span)
            }
        }
    }

    fn name_ref(&mut self, cx: &mut Cx, n: &str, span: Span) -> hir::Expr {
        if let Some(ty) = cx.var(n) {
            let ty = ty.clone();
            cx.used.insert(n.to_string());
            return mk(ExprKind::Var(n.to_string()), ty, span);
        }
        if let Some(&i) = self.info(cx.module).values.get(n) {
            let def = DefId {
                module: cx.module,
                index: i,
            };
            match &self.program.def(def).kind {
                DefKind::State(s) => {
                    let ty = s.ty.clone();
                    if cx.place == Place::TypeFact {
                        self.report(
                            Diagnostic::error(STATE_NOT_ALLOWED, "a type can't depend on state")
                                .primary(span, "state")
                                .note("refinements and a record's rules describe data only"),
                        );
                        return err(span);
                    }
                    if cx.place.views() {
                        let mut d = Diagnostic::error(
                            BARE_STATE,
                            format!("inside an action, write `before.{n}`"),
                        )
                        .primary(span, "state is never written bare in an action");
                        d = if cx.place.after_ok() {
                            d.note(format!("`before.{n}` is the state before the action and `after.{n}` after it"))
                        } else {
                            d.note(format!("`before.{n}` is the state before the action"))
                        };
                        self.report(d);
                        return err(span);
                    }
                    if cx.place == Place::Store {
                        self.report(
                            Diagnostic::error(
                                STORE_NAME_CLASH,
                                format!("`{n}` is state of this module"),
                            )
                            .primary(span, "names here come from the storage module"),
                        );
                        return err(span);
                    }
                    cx.reads_state = true;
                    return mk(
                        ExprKind::State {
                            def,
                            view: StateView::Current,
                        },
                        ty,
                        span,
                    );
                }
                kind => {
                    let what = kind.describe();
                    let note = match kind {
                        DefKind::Fn(_) => format!("call it: `{n}(...)`"),
                        _ => format!("a {what} is not a value"),
                    };
                    self.report(
                        Diagnostic::error(UNKNOWN_NAME, format!("`{n}` is a {what}"))
                            .primary(span, "not a value")
                            .note(note),
                    );
                    return err(span);
                }
            }
        }
        let mut d = Diagnostic::error(UNKNOWN_NAME, format!("nothing is called `{n}` here"))
            .primary(span, "unknown name");
        if n == "key" || n == "value" {
            d = d.note(format!("`{n}` is only defined inside a store block"));
        } else if let Some(alias) = self.value_elsewhere(cx.module, n) {
            d = d.note(format!(
                "did you mean `{alias}.{n}`? Names from other modules are always qualified"
            ));
        }
        self.report(d);
        err(span)
    }

    fn value_elsewhere(&self, m: ModuleId, name: &str) -> Option<String> {
        self.info(m)
            .uses
            .iter()
            .filter_map(|u| u.module.map(|t| (u, t)))
            .find(|(_, t)| self.info(*t).values.contains_key(name))
            .map(|(u, _)| u.alias.clone())
    }

    /// Resolve a dotted capitalised path.
    pub(crate) fn static_path(&mut self, cx: &Cx, segs: &[(&str, Span)]) -> Option<Static> {
        let (first, first_span) = segs[0];
        let mut cur = if let Some(&i) = self.info(cx.module).types.get(first) {
            Static::Type(DefId {
                module: cx.module,
                index: i,
            })
        } else if let Some(c) = ["List", "Set", "Map"].into_iter().find(|c| *c == first) {
            Static::Collection(c)
        } else if let Some(m) = self.alias(UsesOf::Module(cx.module), first) {
            Static::Module(m?)
        } else if let Some(p) = cx.provider
            && let Some(&i) = self.info(p).types.get(first)
        {
            Static::Type(DefId {
                module: p,
                index: i,
            })
        } else {
            let mut d = if crate::collect::BUILTIN_TYPES.contains(&first) {
                Diagnostic::error(NOT_HERE, format!("the type `{first}` is not a value"))
                    .primary(first_span, "a type")
            } else if let Some(hint) = self.use_hint(first) {
                Diagnostic::error(
                    NOT_IN_USE_LIST,
                    format!("`{first}` isn't in this file's use list"),
                )
                .primary(first_span, "not used by this file")
                .note(hint)
            } else {
                Diagnostic::error(UNKNOWN_NAME, format!("nothing is called `{first}` here"))
                    .primary(first_span, "unknown name")
            };
            if let Some(alias) = self.type_alias_elsewhere(cx.module, first) {
                d = d.note(format!("did you mean `{alias}.{first}`?"));
            }
            self.report(d);
            return None;
        };
        for &(seg, span) in &segs[1..] {
            cur = match cur {
                Static::Module(m) => {
                    if let Some(&i) = self.info(m).types.get(seg) {
                        let def = DefId {
                            module: m,
                            index: i,
                        };
                        self.check_visible(def, span);
                        Static::Type(def)
                    } else if let Some(&i) = self.info(m).values.get(seg) {
                        let def = DefId {
                            module: m,
                            index: i,
                        };
                        self.check_visible(def, span);
                        Static::Value(def)
                    } else {
                        let path = self.program.module(m).path.clone();
                        self.report(
                            Diagnostic::error(
                                UNKNOWN_NAME,
                                format!("`{path}` has nothing called `{seg}`"),
                            )
                            .primary(span, "not found"),
                        );
                        return None;
                    }
                }
                Static::Type(def) => {
                    let has = match self.type_def(def).map(|t| &t.body) {
                        Some(hir::TypeBody::Variants(vs)) => vs.iter().any(|v| v.name == seg),
                        _ => false,
                    };
                    if !has {
                        let t = self.program.qualified_name(def);
                        self.report(
                            Diagnostic::error(
                                UNKNOWN_NAME,
                                format!("`{t}` has no variant `{seg}`"),
                            )
                            .primary(span, "not a variant"),
                        );
                        return None;
                    }
                    Static::Variant(def, seg.to_string())
                }
                Static::Collection(c) => Static::Builtin(c, seg.to_string()),
                _ => {
                    self.report(
                        Diagnostic::error(UNKNOWN_NAME, format!("nothing is called `{seg}` here"))
                            .primary(span, "this path goes too far"),
                    );
                    return None;
                }
            };
        }
        Some(cur)
    }

    fn type_alias_elsewhere(&self, m: ModuleId, name: &str) -> Option<String> {
        self.info(m)
            .uses
            .iter()
            .filter_map(|u| u.module.map(|t| (u, t)))
            .find(|(_, t)| self.info(*t).types.contains_key(name))
            .map(|(u, _)| u.alias.clone())
    }

    /// A capitalised path used as a value, not called: a variant without
    /// fields, such as `Status.Paid`.
    fn static_value(&mut self, cx: &mut Cx, e: &'p ast::Expr) -> hir::Expr {
        let span = e.span;
        let Some(segs) = dotted(e) else {
            return err(span);
        };
        let Some(s) = self.static_path(cx, &segs) else {
            return err(span);
        };
        let text: Vec<&str> = segs.iter().map(|(s, _)| *s).collect();
        let text = text.join(".");
        let problem = match s {
            Static::Variant(def, v) => {
                let fields = match self.type_def(def).map(|t| &t.body) {
                    Some(hir::TypeBody::Variants(vs)) => vs
                        .iter()
                        .find(|x| x.name == v)
                        .and_then(|x| x.fields.clone()),
                    _ => None,
                };
                if let Some(fields) = fields {
                    let names: Vec<&str> = fields.iter().map(|f| f.name.as_str()).collect();
                    format!(
                        "`{text}` has fields; construct it as `{text}({})`",
                        names.join(", ")
                    )
                } else {
                    let n = self.type_def(def).map(|t| t.params.len()).unwrap_or(0);
                    let ty = Ty::Named {
                        def,
                        args: vec![Ty::Any; n],
                    };
                    return mk(
                        ExprKind::Variant {
                            ty: def,
                            variant: v,
                        },
                        ty,
                        span,
                    );
                }
            }
            Static::Type(def) if matches!(self.program.def(def).kind, DefKind::Error(_)) => {
                format!("an error is constructed with parentheses: `{text}(...)`")
            }
            Static::Type(_) => format!("`{text}` is a type, not a value"),
            Static::Module(_) => format!("`{text}` is a module, not a value"),
            Static::Collection(_) => format!("`{text}` is a type, not a value"),
            Static::Builtin(c, m) => format!("call it: `{c}.{m}(...)`"),
            Static::Value(def) => match self.program.def(def).kind {
                DefKind::Fn(_) | DefKind::Action(_) => format!("call it: `{text}(...)`"),
                DefKind::State(_) => return err(span), // private, reported
                _ => format!("`{text}` is not a value"),
            },
        };
        self.report(Diagnostic::error(NOT_HERE, problem).primary(span, "not a value"));
        err(span)
    }

    fn unary(
        &mut self,
        cx: &mut Cx,
        op: ast::UnaryOp,
        inner: &'p ast::Expr,
        span: Span,
    ) -> hir::Expr {
        match op {
            ast::UnaryOp::Not => {
                let x = self.fact(cx, inner);
                mk(
                    ExprKind::Unary {
                        op: hir::UnaryOp::Not,
                        expr: Box::new(x),
                    },
                    Ty::Bool,
                    span,
                )
            }
            ast::UnaryOp::Neg => {
                let x = self.expr(cx, inner, None);
                let x_ty = self.non_null_operand(cx, &x);
                let ty = match self.base(&x_ty) {
                    Ty::Int => Ty::Int,
                    Ty::Decimal => Ty::Decimal,
                    Ty::Duration => Ty::Duration,
                    t if t.is_unknown() => Ty::Error,
                    _ => {
                        let h = self.show(&x.ty);
                        self.report(
                            Diagnostic::error(
                                OPERATOR,
                                format!("`-` needs a number or a duration, not `{h}`"),
                            )
                            .primary(x.span, format!("this is `{h}`")),
                        );
                        Ty::Error
                    }
                };
                mk(
                    ExprKind::Unary {
                        op: hir::UnaryOp::Neg,
                        expr: Box::new(x),
                    },
                    ty,
                    span,
                )
            }
        }
    }

    /// An operand of arithmetic or ordering: may be null only if proven
    /// not to be.
    fn non_null_operand(&mut self, cx: &Cx, x: &hir::Expr) -> Ty {
        match &x.ty {
            Ty::Optional(t) => {
                self.obligation(cx, ObligationKind::NonNull, x.span);
                (**t).clone()
            }
            Ty::Null => {
                self.report(
                    Diagnostic::error(NEVER_NULL, "`null` can't be used here")
                        .primary(x.span, "always null"),
                );
                Ty::Error
            }
            t => t.clone(),
        }
    }

    fn binary(
        &mut self,
        cx: &mut Cx,
        op: ast::BinaryOp,
        lhs: &'p ast::Expr,
        rhs: &'p ast::Expr,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        use ast::BinaryOp as B;
        let hop = match op {
            B::When => {
                self.report(
                    Diagnostic::error(NOT_HERE, "`when` is only written in `fails`")
                        .primary(span, "`E when c` is a fails line")
                        .note("elsewhere write `if (c) E else null`"),
                );
                return err(span);
            }
            B::Implies => hir::BinaryOp::Implies,
            B::Or => hir::BinaryOp::Or,
            B::And => hir::BinaryOp::And,
            B::Eq => hir::BinaryOp::Eq,
            B::Ne => hir::BinaryOp::Ne,
            B::Lt => hir::BinaryOp::Lt,
            B::Le => hir::BinaryOp::Le,
            B::Gt => hir::BinaryOp::Gt,
            B::Ge => hir::BinaryOp::Ge,
            B::In => hir::BinaryOp::In,
            B::NotIn => hir::BinaryOp::NotIn,
            B::Elvis => hir::BinaryOp::Elvis,
            B::Add => hir::BinaryOp::Add,
            B::Sub => hir::BinaryOp::Sub,
            B::Mul => hir::BinaryOp::Mul,
            B::Div => hir::BinaryOp::Div,
        };
        let sym = op.symbol();
        let (l, r, ty) = match op {
            B::Implies | B::Or | B::And => {
                let l = self.fact(cx, lhs);
                let r = self.fact(cx, rhs);
                (l, r, Ty::Bool)
            }
            B::Eq | B::Ne => {
                let l = self.expr(cx, lhs, None);
                let r = self.expr(cx, rhs, Some(&l.ty));
                self.check_compare(&l, &r, sym);
                (l, r, Ty::Bool)
            }
            B::Lt | B::Le | B::Gt | B::Ge => {
                let l = self.expr(cx, lhs, None);
                let r = self.expr(cx, rhs, None);
                let lt = self.non_null_operand(cx, &l);
                let rt = self.non_null_operand(cx, &r);
                let (lb, rb) = (self.base(&lt), self.base(&rt));
                let ok = lb.is_unknown()
                    || rb.is_unknown()
                    || (self.num(&lb).is_some() && self.num(&rb).is_some())
                    || (lb == rb && matches!(lb, Ty::String | Ty::Time | Ty::Duration));
                if !ok {
                    let (a, b) = (self.show(&l.ty), self.show(&r.ty));
                    let mut d = Diagnostic::error(OPERATOR, format!("`{sym}` can't compare `{a}` with `{b}`"))
                        .primary(span, "not ordered")
                        .note("`<` `<=` `>` `>=` compare two numbers, two strings, two times or two durations");
                    if lb == Ty::Id || rb == Ty::Id {
                        d = d.note("an `Id` is compared only with `==` and `!=`");
                    }
                    self.report(d);
                }
                (l, r, Ty::Bool)
            }
            B::In | B::NotIn => {
                let r = self.expr(cx, rhs, None);
                let rt = self.non_null_operand(cx, &r);
                let elem = match self.base(&rt) {
                    Ty::List(t) | Ty::Set(t) => Some(*t),
                    Ty::Map(k, _) => Some(*k),
                    t if t.is_unknown() => Some(Ty::Error),
                    _ => None,
                };
                let l = self.expr(cx, lhs, elem.as_ref());
                match elem {
                    None => {
                        let h = self.show(&r.ty);
                        self.report(
                            Diagnostic::error(
                                OPERATOR,
                                format!("`{sym}` needs a list, set or map on its right"),
                            )
                            .primary(r.span, format!("this is `{h}`"))
                            .note("for text, use `.contains(...)`"),
                        );
                    }
                    Some(t) if !self.comparable(&l.ty, &t) => {
                        let (a, b) = (self.show(&l.ty), self.show(&t));
                        self.report(
                            Diagnostic::error(
                                MISMATCH,
                                format!("a `{a}` is never in a collection of `{b}`"),
                            )
                            .primary(l.span, format!("this is `{a}`")),
                        );
                    }
                    _ => {}
                }
                (l, r, Ty::Bool)
            }
            B::Elvis => {
                let want = expected.map(|t| t.clone().optional());
                let l = self.expr(cx, lhs, want.as_ref());
                if !l.ty.is_optional() && !l.ty.is_unknown() {
                    self.report(
                        Diagnostic::error(NEVER_NULL, "the left side of `?:` is never null")
                            .primary(l.span, format!("this is `{}`", self.show(&l.ty)))
                            .note("`a ?: b` is `b` when `a` is null"),
                    );
                }
                let inner = l.ty.non_null().clone();
                let r = self.expr(cx, rhs, expected.or(Some(&inner)));
                let ty = match self.join(&inner, &r.ty) {
                    Some(t) => t,
                    None => {
                        let (a, b) = (self.show(&inner), self.show(&r.ty));
                        self.report(
                            Diagnostic::error(
                                MISMATCH,
                                "the two sides of `?:` have different types",
                            )
                            .primary(l.span, format!("this is `{a}`"))
                            .secondary(r.span, format!("this is `{b}`")),
                        );
                        Ty::Error
                    }
                };
                (l, r, ty)
            }
            B::Add | B::Sub | B::Mul | B::Div => {
                let l = self.expr(cx, lhs, None);
                let r = self.expr(cx, rhs, None);
                let ty = self.arith(cx, op, &l, &r, span);
                (l, r, ty)
            }
            B::When => unreachable!(),
        };
        mk(
            ExprKind::Binary {
                op: hop,
                lhs: Box::new(l),
                rhs: Box::new(r),
            },
            ty,
            span,
        )
    }

    fn check_compare(&mut self, l: &hir::Expr, r: &hir::Expr, sym: &str) {
        for (a, b) in [(l, r), (r, l)] {
            if b.ty == Ty::Null && !a.ty.is_optional() && !a.ty.is_unknown() {
                let t = self.show(&a.ty);
                self.report(
                    Diagnostic::error(
                        NEVER_NULL,
                        format!("this is never null, so `{sym} null` is always the same"),
                    )
                    .primary(a.span, format!("this is `{t}`, which can't be null")),
                );
                return;
            }
        }
        if !self.comparable(&l.ty, &r.ty) {
            let (a, b) = (self.show(&l.ty), self.show(&r.ty));
            self.report(
                Diagnostic::error(MISMATCH, format!("`{a}` and `{b}` can't be compared"))
                    .primary(l.span, format!("this is `{a}`"))
                    .secondary(r.span, format!("this is `{b}`")),
            );
        }
    }

    fn arith(
        &mut self,
        cx: &Cx,
        op: ast::BinaryOp,
        l: &hir::Expr,
        r: &hir::Expr,
        span: Span,
    ) -> Ty {
        use ast::BinaryOp as B;
        let lt = self.non_null_operand(cx, l);
        let rt = self.non_null_operand(cx, r);
        let (lb, rb) = (self.base(&lt), self.base(&rt));
        if lb.is_unknown() || rb.is_unknown() {
            return Ty::Error;
        }
        let nums = (self.num(&lb), self.num(&rb));
        let ty = match (op, &lb, &rb, nums) {
            (B::Div, _, _, (Some(_), Some(_))) => {
                let literal_nonzero = matches!(&r.kind, ExprKind::Int(s) | ExprKind::Decimal(s)
                    if s.chars().any(|c| c.is_ascii_digit() && c != '0'));
                if !literal_nonzero {
                    self.obligation(cx, ObligationKind::NonZero, r.span);
                }
                Some(Ty::Decimal)
            }
            (_, _, _, (Some(Num::Int), Some(Num::Int))) => Some(Ty::Int),
            (_, _, _, (Some(_), Some(_))) => Some(Ty::Decimal),
            (B::Add, Ty::String, Ty::String, _) => Some(Ty::String),
            (B::Add, Ty::Time, Ty::Duration, _) | (B::Add, Ty::Duration, Ty::Time, _) => {
                Some(Ty::Time)
            }
            (B::Sub, Ty::Time, Ty::Time, _) => Some(Ty::Duration),
            (B::Sub, Ty::Time, Ty::Duration, _) => Some(Ty::Time),
            (B::Add | B::Sub, Ty::Duration, Ty::Duration, _) => Some(Ty::Duration),
            (B::Mul, Ty::Duration, _, (_, Some(Num::Int)))
            | (B::Mul, _, Ty::Duration, (Some(Num::Int), _)) => Some(Ty::Duration),
            _ => None,
        };
        ty.unwrap_or_else(|| {
            let sym = op.symbol();
            let (a, b) = (self.show(&l.ty), self.show(&r.ty));
            let note = if (lb == Ty::String) != (rb == Ty::String) && op == B::Add {
                "`+` joins two strings or adds two numbers; Vow never turns a number into text"
            } else {
                "arithmetic works on numbers; times and durations add and subtract"
            };
            self.report(
                Diagnostic::error(OPERATOR, format!("`{sym}` can't combine `{a}` and `{b}`"))
                    .primary(span, "no such operation")
                    .note(note),
            );
            Ty::Error
        })
    }

    fn is_check(
        &mut self,
        cx: &mut Cx,
        inner: &'p ast::Expr,
        path: &'p ast::Path,
        span: Span,
    ) -> hir::Expr {
        let x = self.expr(cx, inner, None);
        let segs: Vec<(&str, Span)> = path
            .segments
            .iter()
            .map(|s| (s.text.as_str(), s.span))
            .collect();
        let Some(s) = self.static_path(cx, &segs) else {
            return err(span);
        };
        let Static::Variant(def, variant) = s else {
            self.report(
                Diagnostic::error(
                    NOT_HERE,
                    "`is` checks for a variant, such as `x is Outcome.Charged`",
                )
                .primary(path.span, "not a variant"),
            );
            return err(span);
        };
        if !x.ty.is_unknown() {
            let ok = matches!(self.variants_of(x.ty.non_null()), Some((d, _, _)) if d == def);
            if !ok {
                let (t, h) = (self.program.qualified_name(def), self.show(&x.ty));
                self.report(
                    Diagnostic::error(MISMATCH, format!("this is `{h}`, never a `{t}`"))
                        .primary(x.span, format!("this is `{h}`")),
                );
            }
        }
        mk(
            ExprKind::Is {
                expr: Box::new(x),
                ty: def,
                variant,
            },
            Ty::Bool,
            span,
        )
    }

    fn index(
        &mut self,
        cx: &mut Cx,
        coll: &'p ast::Expr,
        key: &'p ast::Expr,
        span: Span,
    ) -> hir::Expr {
        let m = self.expr(cx, coll, None);
        let mt = self.non_null_operand(cx, &m);
        match self.base(&mt) {
            Ty::Map(k, v) => {
                let k = self.expect(cx, key, &k, "the key");
                mk(
                    ExprKind::Index {
                        expr: Box::new(m),
                        key: Box::new(k),
                    },
                    v.optional(),
                    span,
                )
            }
            t => {
                if !t.is_unknown() {
                    let h = self.show(&m.ty);
                    self.report(
                        Diagnostic::error(OPERATOR, "only a map is looked up with `[ ]`")
                            .primary(m.span, format!("this is `{h}`")),
                    );
                }
                let _ = self.expr(cx, key, None);
                err(span)
            }
        }
    }

    /// `x.name` and `x?.name`.
    fn member(
        &mut self,
        cx: &mut Cx,
        e: &'p ast::Expr,
        recv: &'p ast::Expr,
        name: &'p ast::Ident,
        safe: bool,
    ) -> hir::Expr {
        let span = e.span;
        match recv.kind {
            ast::ExprKind::Before => return self.view_state(cx, StateView::Before, name, span),
            ast::ExprKind::After => return self.view_state(cx, StateView::After, name, span),
            _ => {}
        }
        if !safe && dotted(e).is_some() {
            return self.static_value(cx, e);
        }
        let x = self.expr(cx, recv, None);
        if x.ty.is_unknown() {
            return err(span);
        }
        let n = name.text.as_str();
        // durations: `10.minutes`
        if self.base(&x.ty) == Ty::Int
            && let Some((_, unit)) = DURATION_UNITS.iter().find(|(u, _)| *u == n)
        {
            return mk(
                ExprKind::Duration {
                    count: Box::new(x),
                    unit: *unit,
                },
                Ty::Duration,
                span,
            );
        }
        let (inner, optional) = match &x.ty {
            Ty::Optional(t) if safe => ((**t).clone(), true),
            Ty::Optional(t) => {
                self.obligation(cx, ObligationKind::NonNull, x.span);
                ((**t).clone(), false)
            }
            Ty::Null => {
                self.report(
                    Diagnostic::error(NEVER_NULL, "`null` has no fields")
                        .primary(x.span, "always null"),
                );
                return err(span);
            }
            t => (t.clone(), false),
        };
        let wrap = |t: Ty| if optional { t.optional() } else { t };
        if let Some(fields) = self.record_fields(&inner) {
            if let Some((_, t)) = fields.iter().find(|(f, _)| f == n) {
                let ty = wrap(t.clone());
                return mk(
                    ExprKind::Field {
                        expr: Box::new(x),
                        name: n.to_string(),
                        safe,
                    },
                    ty,
                    span,
                );
            }
        }
        if let Some((_, variants, args)) = self.variants_of(&inner) {
            let with: Vec<(String, Ty)> = variants
                .iter()
                .filter_map(|v| {
                    let f = v.fields.as_ref()?.iter().find(|f| f.name == n)?;
                    Some((v.name.clone(), f.ty.subst(&args)))
                })
                .collect();
            if let [(variant, t)] = with.as_slice() {
                let (variant, ty) = (variant.clone(), wrap(t.clone()));
                self.obligation(cx, ObligationKind::Variant(variant), x.span);
                return mk(
                    ExprKind::Field {
                        expr: Box::new(x),
                        name: n.to_string(),
                        safe,
                    },
                    ty,
                    span,
                );
            }
            if with.len() > 1 {
                self.report(
                    Diagnostic::error(NO_FIELD, format!("several variants have a field `{n}`"))
                        .primary(name.span, "which variant's field?"),
                );
                return err(span);
            }
        }
        if let Some(p) = self.property(cx, x.clone(), n, span, optional) {
            return p;
        }
        let h = self.show(&x.ty);
        let mut d = Diagnostic::error(NO_FIELD, format!("`{h}` has no field `{n}`"))
            .primary(name.span, "not a field");
        if crate::builtins::is_method(n) {
            d = d.note(format!("`{n}` is an operation; call it: `.{n}(...)`"));
        }
        self.report(d);
        err(span)
    }

    /// `before.x` and `after.x` where `x` is state.
    fn view_state(
        &mut self,
        cx: &mut Cx,
        view: StateView,
        name: &ast::Ident,
        span: Span,
    ) -> hir::Expr {
        if !self.view_allowed(cx, view, span) {
            return err(span);
        }
        let n = name.text.as_str();
        let found = self.info(cx.module).values.get(n).copied();
        let def = found.map(|i| DefId {
            module: cx.module,
            index: i,
        });
        match def.map(|d| &self.program.def(d).kind) {
            Some(DefKind::State(s)) => {
                let ty = s.ty.clone();
                let def = def.unwrap();
                if view == StateView::After {
                    cx.after_roots.push((def, span));
                }
                mk(ExprKind::State { def, view }, ty, span)
            }
            Some(DefKind::Fn(_)) => {
                self.report(
                    Diagnostic::error(
                        NOT_STATE,
                        format!("`{n}` is a function; call it: `{n}(...)`"),
                    )
                    .primary(name.span, "not state"),
                );
                err(span)
            }
            _ => {
                self.report(
                    Diagnostic::error(NOT_STATE, format!("this module has no state `{n}`"))
                        .primary(name.span, "not state of this module")
                        .note("another module's state is read through its `pub fn`, as in `Clock.now()`"),
                );
                err(span)
            }
        }
    }

    fn view_allowed(&mut self, cx: &Cx, view: StateView, span: Span) -> bool {
        let w = if view == StateView::Before {
            "before"
        } else {
            "after"
        };
        if !cx.place.views() {
            self.report(
                Diagnostic::error(
                    NOT_HERE,
                    format!("`{w}.` is only written inside actions and migrations"),
                )
                .primary(span, "not inside an action")
                .note("in a rule, fn or lemma there is one state, so names are bare"),
            );
            return false;
        }
        if view == StateView::After && !cx.place.after_ok() {
            self.report(
                Diagnostic::error(AFTER_OUTSIDE_THEN, "`after.` is only written in `then`")
                    .primary(span, "the state after the action isn't known here"),
            );
            return false;
        }
        true
    }

    /// A call, with its arguments; a trailing lambda is the last argument.
    fn call(
        &mut self,
        cx: &mut Cx,
        callee: &'p ast::Expr,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        match &callee.kind {
            ast::ExprKind::Name(n) => {
                if cx.var(n).is_some() {
                    self.report(
                        Diagnostic::error(
                            NOT_CALLABLE,
                            format!("`{n}` is a value, not a function"),
                        )
                        .primary(callee.span, "can't be called"),
                    );
                    return err(span);
                }
                if let Some(&i) = self.info(cx.module).values.get(n.as_str()) {
                    let def = DefId {
                        module: cx.module,
                        index: i,
                    };
                    if cx.place == Place::Store {
                        self.report(
                            Diagnostic::error(
                                STORE_NAME_CLASH,
                                format!("`{n}` is declared in this module, so it can't be used in a store block"),
                            )
                            .primary(callee.span, "names here come from the storage module")
                            .note("rename the declaration in this module"),
                        );
                        return err(span);
                    }
                    return self.call_own(
                        cx,
                        def,
                        StateView::Current,
                        callee.span,
                        args,
                        span,
                        expected,
                    );
                }
                if n == "eventually" {
                    return self.eventually(cx, args, span);
                }
                if let Some(p) = cx.provider
                    && let Some(&i) = self.info(p).values.get(n.as_str())
                {
                    let def = DefId {
                        module: p,
                        index: i,
                    };
                    self.check_visible(def, callee.span);
                    return self.call_other(cx, def, callee.span, args, span, expected);
                }
                let mut d = Diagnostic::error(UNKNOWN_NAME, format!("there is no function `{n}`"))
                    .primary(callee.span, "unknown function");
                if let Some(alias) = self.value_elsewhere(cx.module, n) {
                    d = d.note(format!("did you mean `{alias}.{n}(...)`? Names from other modules are always qualified"));
                } else if crate::builtins::is_method(n) {
                    d = d.note(format!("`{n}` is an operation on a value: `x.{n}(...)`"));
                }
                self.report(d);
                err(span)
            }
            ast::ExprKind::Member {
                expr,
                name,
                safe: false,
            } if matches!(expr.kind, ast::ExprKind::Before | ast::ExprKind::After) => {
                let view = if matches!(expr.kind, ast::ExprKind::Before) {
                    StateView::Before
                } else {
                    StateView::After
                };
                if !self.view_allowed(cx, view, callee.span) {
                    return err(span);
                }
                let n = name.text.as_str();
                match self.info(cx.module).values.get(n).copied() {
                    Some(i)
                        if matches!(
                            self.program.module(cx.module).defs[i as usize].kind,
                            DefKind::Fn(_)
                        ) =>
                    {
                        let def = DefId {
                            module: cx.module,
                            index: i,
                        };
                        self.call_own(cx, def, view, callee.span, args, span, expected)
                    }
                    _ => {
                        self.report(
                            Diagnostic::error(
                                NOT_CALLABLE,
                                format!("this module has no function `{n}`"),
                            )
                            .primary(name.span, "not a function of this module"),
                        );
                        err(span)
                    }
                }
            }
            _ if dotted(callee).is_some() => {
                let segs = dotted(callee).unwrap();
                let Some(s) = self.static_path(cx, &segs) else {
                    for a in args {
                        if !matches!(a.kind, ast::ExprKind::Lambda { .. }) {
                            self.expr(cx, a, None);
                        }
                    }
                    return err(span);
                };
                match s {
                    Static::Builtin(c, m) => {
                        self.static_builtin(cx, c, &m, callee.span, args, span, expected)
                    }
                    Static::Type(def) => self.construct(cx, def, None, args, span, expected),
                    Static::Variant(def, v) => {
                        self.construct(cx, def, Some(v), args, span, expected)
                    }
                    Static::Value(def) => {
                        self.call_other(cx, def, callee.span, args, span, expected)
                    }
                    Static::Module(_) | Static::Collection(_) => {
                        self.report(
                            Diagnostic::error(NOT_CALLABLE, "a module can't be called")
                                .primary(callee.span, "name a function: `Module.name(...)`"),
                        );
                        err(span)
                    }
                }
            }
            ast::ExprKind::Member { expr, name, safe } => {
                let recv = self.expr(cx, expr, None);
                self.method(cx, recv, name, *safe, args, span, expected)
            }
            _ => {
                self.report(
                    Diagnostic::error(NOT_CALLABLE, "this can't be called")
                        .primary(callee.span, "not a function"),
                );
                err(span)
            }
        }
    }

    /// A call to a declaration of the current module.
    #[allow(clippy::too_many_arguments)]
    fn call_own(
        &mut self,
        cx: &mut Cx,
        def: DefId,
        view: StateView,
        name_span: Span,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let n = self.program.def(def).name.clone();
        match &self.program.def(def).kind {
            DefKind::Fn(f) => {
                let reads = f.reads_state;
                if cx.place == Place::TypeFact && self.impure.contains(&def) {
                    self.report(
                        Diagnostic::error(
                            READS_STATE,
                            format!("`{n}` reads state, which a type can't depend on"),
                        )
                        .primary(name_span, "reads state"),
                    );
                } else if cx.place.views() && view == StateView::Current && reads {
                    let mut d = Diagnostic::error(
                        READS_STATE,
                        format!("`{n}` reads state; call it as `before.{n}(...)`"),
                    )
                    .primary(name_span, "which state, before or after the action?");
                    if cx.place.after_ok() {
                        d = d.note(format!("`after.{n}(...)` reads the state after the action"));
                    }
                    self.report(d);
                }
                cx.calls.push(def);
                if !cx.place.views() {
                    cx.reads_state |= reads;
                }
                self.call_def(cx, def, view, args, span, expected)
            }
            DefKind::Action(_) => {
                self.report(
                    Diagnostic::error(ACTION_CALL, format!("`{n}` is an action of this module, which can't be called here"))
                        .primary(name_span, "an action")
                        .note("an action calls another module's action through a call local: `x : T = Other.act(...)`"),
                );
                err(span)
            }
            k => {
                let what = k.describe();
                self.report(
                    Diagnostic::error(NOT_CALLABLE, format!("`{n}` is a {what}, not a function"))
                        .primary(name_span, "can't be called"),
                );
                err(span)
            }
        }
    }

    /// A call to another module's function or action.
    fn call_other(
        &mut self,
        cx: &mut Cx,
        def: DefId,
        name_span: Span,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let n = self.program.qualified_name(def);
        let view = if cx.place.views() {
            StateView::Before
        } else {
            StateView::Current
        };
        match &self.program.def(def).kind {
            DefKind::Fn(_) => {
                if cx.place == Place::TypeFact && self.impure.contains(&def) {
                    self.report(
                        Diagnostic::error(
                            READS_STATE,
                            format!("`{n}` reads state, which a type can't depend on"),
                        )
                        .primary(name_span, "reads state"),
                    );
                }
                cx.calls.push(def);
                self.call_def(cx, def, view, args, span, expected)
            }
            DefKind::Action(_) => {
                if !cx.allow_action_call {
                    self.report(
                        Diagnostic::error(ACTION_CALL, format!("`{n}` is an action, which is only called by a call local"))
                            .primary(span, "can't be called here")
                            .note("write a local whose whole expression is the call: `x : T = Module.action(...)`"),
                    );
                    return err(span);
                }
                cx.allow_action_call = false;
                self.call_def(cx, def, StateView::Current, args, span, expected)
            }
            k => {
                let what = k.describe();
                self.report(
                    Diagnostic::error(NOT_CALLABLE, format!("`{n}` is a {what}, not a function"))
                        .primary(name_span, "can't be called"),
                );
                err(span)
            }
        }
    }

    /// Check the arguments of a call to a function or action, inferring
    /// its generic parameters from the arguments and the expected type.
    pub(crate) fn call_def(
        &mut self,
        cx: &mut Cx,
        def: DefId,
        view: StateView,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let (tparams, params, ret) = match &self.program.def(def).kind {
            DefKind::Fn(f) => (
                f.type_params.clone(),
                f.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
                f.ret.clone(),
            ),
            DefKind::Action(a) => (
                Vec::new(),
                a.params.iter().map(|p| p.ty.clone()).collect(),
                a.result
                    .as_ref()
                    .map(|r| r.ty.clone())
                    .unwrap_or(Ty::Record(Vec::new())),
            ),
            _ => return err(span),
        };
        let name = self.program.qualified_name(def);
        if args.len() != params.len() {
            self.report(
                Diagnostic::error(
                    ARG_COUNT,
                    format!(
                        "`{name}` takes {} argument{}, but {} {} given",
                        params.len(),
                        plural(params.len()),
                        args.len(),
                        was(args.len())
                    ),
                )
                .primary(span, "wrong number of arguments"),
            );
        }
        let mut bind: Vec<Option<Ty>> = vec![None; tparams.len()];
        let mut xs = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if matches!(a.kind, ast::ExprKind::Lambda { .. }) {
                self.report(
                    Diagnostic::error(LAMBDA, "functions can't take lambdas")
                        .primary(a.span, "only collection operations take a lambda"),
                );
                xs.push(err(a.span));
                continue;
            }
            let p = params.get(i);
            let hint = p.filter(|p| !has_params(p));
            let x = self.expr(cx, a, hint);
            if let Some(p) = p {
                self.unify(p, &x.ty, &mut bind);
            }
            xs.push(x);
        }
        if let Some(want) = expected {
            self.unify(&ret, want, &mut bind);
        }
        let type_args: Vec<Ty> = bind.into_iter().map(|b| b.unwrap_or(Ty::Any)).collect();
        for (tp, arg) in tparams.iter().zip(&type_args) {
            if let Some(bound) = &tp.bound {
                let bound = bound.subst(&type_args);
                if self.fits(arg, &bound).is_no() {
                    let (a, b) = (self.show(arg), self.show(&bound));
                    self.report(
                        Diagnostic::error(
                            BOUND,
                            format!("`{}` must fit `{b}`, but here it is `{a}`", tp.name),
                        )
                        .primary(span, format!("in this call to `{name}`")),
                    );
                }
            }
        }
        for (x, p) in xs.iter().zip(&params) {
            let p = p.subst(&type_args);
            self.require_fit(cx, x, &p, "this argument");
        }
        let ty = ret.subst(&type_args);
        mk(
            ExprKind::Call {
                def,
                view,
                type_args,
                args: xs,
            },
            ty,
            span,
        )
    }

    /// Bind generic parameters in `p` by matching it against `a`.
    pub(crate) fn unify(&self, p: &Ty, a: &Ty, bind: &mut [Option<Ty>]) {
        if a.is_unknown() {
            return;
        }
        match p {
            Ty::Param { index, .. } => {
                let i = *index as usize;
                if i >= bind.len() || *a == Ty::Null {
                    return;
                }
                bind[i] = match &bind[i] {
                    None => Some(a.clone()),
                    Some(old) => Some(self.join(old, a).unwrap_or_else(|| old.clone())),
                };
            }
            Ty::Optional(t) => self.unify(t, a.non_null(), bind),
            Ty::Refined { base, .. } => self.unify(base, a, bind),
            Ty::List(t) | Ty::Set(t) => match self.base(a).non_null() {
                Ty::List(x) | Ty::Set(x) => self.unify(t, x, bind),
                _ => {}
            },
            Ty::Map(k, v) => {
                if let Ty::Map(x, y) = self.base(a).non_null() {
                    self.unify(k, x, bind);
                    self.unify(v, y, bind);
                }
            }
            Ty::Named { def, args } => {
                let mut cur = a.non_null().clone();
                for _ in 0..64 {
                    if let Ty::Named { def: d2, args: a2 } = &cur
                        && d2 == def
                    {
                        for (x, y) in args.iter().zip(a2) {
                            self.unify(x, y, bind);
                        }
                        return;
                    }
                    match self.unwrap_once(&cur) {
                        Some(next) => cur = next,
                        None => return,
                    }
                }
            }
            Ty::Record(fs) => {
                if let Some(have) = self.record_fields(a.non_null()) {
                    for (n, t) in fs {
                        if let Some((_, x)) = have.iter().find(|(m, _)| m == n) {
                            self.unify(t, x, bind);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// `Type(...)`, `Error(...)` and `Type.Variant(...)`: fields are
    /// given in order.
    fn construct(
        &mut self,
        cx: &mut Cx,
        def: DefId,
        variant: Option<String>,
        args: Vec<&'p ast::Expr>,
        span: Span,
        expected: Option<&Ty>,
    ) -> hir::Expr {
        let name = self.program.qualified_name(def);
        let mut refined_alias = false;
        let (nparams, fields): (usize, Result<Vec<(String, Ty)>, String>) = match &self
            .program
            .def(def)
            .kind
        {
            DefKind::Error(e) => (
                0,
                Ok(e.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect()),
            ),
            DefKind::Type(t) => {
                let fields = match (&t.body, &variant) {
                    (hir::TypeBody::Record { fields, .. }, None) => Ok(fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect()),
                    (hir::TypeBody::Alias { ty, refinement }, None) => {
                        refined_alias = refinement.is_some();
                        let mut cur = ty.clone();
                        loop {
                            match cur {
                                Ty::Record(fs) => break Ok(fs),
                                ref other if !self.is_refined(other) => {
                                    match self.unwrap_once(other) {
                                        Some(next) => cur = next,
                                        None => {
                                            break Err(format!(
                                                "`{name}` is not a record, so it has no fields to construct it from"
                                            ));
                                        }
                                    }
                                }
                                _ => {
                                    break Err(format!(
                                        "`{name}` is not a record, so it has no fields to construct it from"
                                    ));
                                }
                            }
                        }
                    }
                    (hir::TypeBody::Variants(vs), Some(v)) => {
                        match vs.iter().find(|x| &x.name == v) {
                            Some(x) => match &x.fields {
                                Some(fs) => {
                                    Ok(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())
                                }
                                None => Err(format!(
                                    "`{name}.{v}` has no fields; write it without parentheses"
                                )),
                            },
                            None => Err(format!("`{name}` has no variant `{v}`")),
                        }
                    }
                    (hir::TypeBody::Variants(_), None) => Err(format!(
                        "`{name}` has variants; construct one of them, as in `{name}.Variant(...)`"
                    )),
                    (hir::TypeBody::Opaque, _) => {
                        Err(format!("`{name}` has no body, so nothing can construct it"))
                    }
                    _ => Err(format!("`{name}` has no variants")),
                };
                (t.params.len(), fields)
            }
            k => (
                0,
                Err(format!("`{name}` is a {}, not a type", k.describe())),
            ),
        };
        let fields = match fields {
            Ok(f) => f,
            Err(msg) => {
                self.report(
                    Diagnostic::error(NOT_CALLABLE, msg).primary(span, "can't be constructed"),
                );
                for a in args {
                    if !matches!(a.kind, ast::ExprKind::Lambda { .. }) {
                        self.expr(cx, a, None);
                    }
                }
                return err(span);
            }
        };
        if args.len() != fields.len() {
            let names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
            let full = match &variant {
                Some(v) => format!("{name}.{v}"),
                None => name.clone(),
            };
            self.report(
                Diagnostic::error(
                    ARG_COUNT,
                    format!(
                        "`{full}` has {} field{}, but {} {} given",
                        fields.len(),
                        plural(fields.len()),
                        args.len(),
                        was(args.len())
                    ),
                )
                .primary(span, "wrong number of fields")
                .note(if names.is_empty() {
                    format!("write `{full}()`")
                } else {
                    format!("fields in order: {}", names.join(", "))
                }),
            );
        }
        let mut bind: Vec<Option<Ty>> = vec![None; nparams];
        if let Some(want) = expected {
            let self_ty = Ty::Named {
                def,
                args: (0..nparams as u32)
                    .map(|i| Ty::Param {
                        index: i,
                        name: String::new(),
                    })
                    .collect(),
            };
            self.unify(&self_ty, want, &mut bind);
            for b in bind.iter_mut() {
                if b.as_ref().is_some_and(|t| *t == Ty::Any) {
                    *b = None;
                }
            }
        }
        let mut xs = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let f = fields.get(i).map(|(_, t)| t.clone());
            let hint = f.as_ref().map(|t| {
                t.subst(
                    &bind
                        .iter()
                        .map(|b| b.clone().unwrap_or(Ty::Any))
                        .collect::<Vec<_>>(),
                )
            });
            let x = self.expr(cx, a, hint.as_ref());
            if let Some(f) = &f {
                self.unify(f, &x.ty, &mut bind);
            }
            xs.push(x);
        }
        let type_args: Vec<Ty> = bind.into_iter().map(|b| b.unwrap_or(Ty::Any)).collect();
        for (x, (fname, ft)) in xs.iter().zip(&fields) {
            let ft = ft.subst(&type_args);
            self.require_fit(cx, x, &ft, &format!("the field `{fname}`"));
        }
        let ty = Ty::Named {
            def,
            args: type_args,
        };
        if refined_alias {
            self.obligation(cx, ObligationKind::Fits(ty.clone()), span);
        }
        mk(
            ExprKind::Construct {
                def,
                variant,
                args: xs,
            },
            ty,
            span,
        )
    }

    fn eventually(&mut self, cx: &mut Cx, args: Vec<&'p ast::Expr>, span: Span) -> hir::Expr {
        if cx.place != Place::Rule {
            self.report(
                Diagnostic::error(NOT_HERE, "`eventually` is only written in a rule")
                    .primary(span, "not in a rule"),
            );
        }
        if args.len() != 2 {
            self.report(
                Diagnostic::error(ARG_COUNT, "`eventually` takes a condition and a duration")
                    .primary(span, "as in `eventually(it.id !in todos, 31.days)`"),
            );
            return err(span);
        }
        let c = self.fact(cx, args[0]);
        let w = self.expect(cx, args[1], &Ty::Duration, "the time limit");
        mk(
            ExprKind::Eventually {
                cond: Box::new(c),
                within: Box::new(w),
            },
            Ty::Bool,
            span,
        )
    }
}

/// Whether a type mentions a generic parameter.
pub(crate) fn has_params(t: &Ty) -> bool {
    match t {
        Ty::Param { .. } => true,
        Ty::List(t) | Ty::Set(t) | Ty::Optional(t) => has_params(t),
        Ty::Refined { base, .. } => has_params(base),
        Ty::Map(k, v) => has_params(k) || has_params(v),
        Ty::Record(fs) => fs.iter().any(|(_, t)| has_params(t)),
        Ty::Named { args, .. } => args.iter().any(has_params),
        _ => false,
    }
}

pub(crate) fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

pub(crate) fn was(n: usize) -> &'static str {
    if n == 1 { "was" } else { "were" }
}
