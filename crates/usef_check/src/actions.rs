//! Actions, automatic actions and migrations: locals, slots, `errors`
//! against `fails`, `changes` against `then`, and call locals.

use std::collections::HashSet;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, ExprKind, StateView, Ty};
use usef_span::Span;
use usef_syntax::ast::{self, BodyItem, DeclKind};

use crate::Checker;
use crate::codes::*;
use crate::expr::{Cx, Place, dotted, err, mk};

/// The slots in their fixed order.
const SLOTS: &[&str] = &["needs", "fails", "changes", "then"];

fn slot_index(item: &BodyItem) -> Option<usize> {
    match item {
        BodyItem::Local { .. } => None,
        BodyItem::Needs(_) => Some(0),
        BodyItem::Fails(_) => Some(1),
        BodyItem::Changes(_) => Some(2),
        BodyItem::Then(_) => Some(3),
    }
}

fn slot_span(item: &BodyItem) -> Span {
    match item {
        BodyItem::Local { span, .. } => *span,
        BodyItem::Needs(b) | BodyItem::Fails(b) | BodyItem::Changes(b) | BodyItem::Then(b) => {
            b.span
        }
    }
}

impl<'p> Checker<'p> {
    pub(crate) fn action_body(&mut self, d: DefId) {
        let decl = self.decl(d);
        let (body, kind) = match &decl.kind {
            DeclKind::Action(a) => (&a.body, "action"),
            DeclKind::Auto(a) => (&a.body, "auto action"),
            DeclKind::Migration(m) => (&m.body, "migration"),
            _ => return,
        };
        self.cur_tparams.clear();
        self.slot_order(body, kind);

        let (params, result, errors) = match &self.program.def(d).kind {
            DefKind::Action(a) => (
                a.params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect::<Vec<_>>(),
                a.result.as_ref().map(|r| (r.name.clone(), r.ty.clone())),
                a.errors.clone(),
            ),
            _ => (Vec::new(), None, Vec::new()),
        };

        // locals, in order; each sees the ones above it
        let mut vars = params.clone();
        let mut locals: Vec<hir::Local> = Vec::new();
        let mut call_locals: HashSet<String> = HashSet::new();
        let mut call_errors: Vec<(DefId, Span)> = Vec::new();
        for item in &body.items {
            let BodyItem::Local {
                name,
                ty,
                expr,
                span,
            } = item
            else {
                continue;
            };
            if vars.iter().any(|(n, _)| *n == name.text) {
                self.report(
                    Diagnostic::error(
                        DUPLICATE_NAME,
                        format!("`{}` is already a parameter or local", name.text),
                    )
                    .primary(name.span, "rename this local"),
                );
            }
            if kind == "migration" {
                self.report(
                    Diagnostic::error(SLOT_NOT_ALLOWED, "a migration has no locals")
                        .primary(*span, "a migration only has `changes` and `then`"),
                );
            }
            let mut cx = Cx::new(d, Place::Local);
            cx.vars = vars.clone();
            let declared = ty.as_ref().map(|t| self.resolve_type(d.module, &[], t));
            let calls = self.call_local_target(&cx, expr);
            cx.allow_action_call = calls.is_some();
            let x = match &declared {
                Some(t) => self.expect(&mut cx, expr, t, &format!("the local `{}`", name.text)),
                None => self.expr(&mut cx, expr, None),
            };
            if let Some(c) = calls {
                call_locals.insert(name.text.clone());
                // a callee's error passes through: it is one of this
                // action's own
                if let DefKind::Action(ca) = &self.program.def(c).kind {
                    call_errors.extend(ca.errors.iter().map(|e| (*e, expr.span)));
                }
            }
            let ty = declared.unwrap_or_else(|| x.ty.clone());
            let ty = if ty == Ty::Null { Ty::Error } else { ty };
            vars.push((name.text.clone(), ty.clone()));
            locals.push(hir::Local {
                name: name.text.clone(),
                ty,
                expr: x,
                calls,
                span: *span,
            });
        }

        let mut needs = None;
        let mut fails = None;
        let mut changes = None;
        let mut then = None;
        let mut fail_errors: Vec<(DefId, Span)> = call_errors;
        for item in &body.items {
            match item {
                BodyItem::Local { .. } => {}
                BodyItem::Needs(b) => {
                    if kind != "action" {
                        self.report(
                            Diagnostic::error(
                                NEEDS_NOT_ALLOWED,
                                format!("an {kind} has no `needs`"),
                            )
                            .primary(b.span, "no caller to promise anything")
                            .note(if kind == "migration" {
                                "a migration only has `changes` and `then`"
                            } else {
                                "an automatic action says when it is due in `on { }`"
                            }),
                        );
                    }
                    let mut cx = Cx::new(d, Place::Needs);
                    cx.vars = vars.clone();
                    needs = Some(b.exprs.iter().map(|e| self.fact(&mut cx, e)).collect());
                }
                BodyItem::Fails(b) => {
                    if kind == "migration" {
                        self.report(
                            Diagnostic::error(SLOT_NOT_ALLOWED, "a migration can't fail")
                                .primary(b.span, "a migration only has `changes` and `then`"),
                        );
                    }
                    let mut lines = Vec::new();
                    let mut seen_call_line: Option<Span> = None;
                    for e in &b.exprs {
                        let mut cx = Cx::new(d, Place::Fails);
                        cx.vars = vars.clone();
                        let x = self.fails_line(&mut cx, e);
                        if let Some(err_def) = self.error_def(&x.ty) {
                            fail_errors.push((err_def, x.span));
                        } else if !x.ty.is_unknown() {
                            let h = self.show(&x.ty);
                            self.report(
                                Diagnostic::error(
                                    NOT_AN_ERROR,
                                    format!("a fails line is an error or null, but this is `{h}`"),
                                )
                                .primary(x.span, "not an error")
                                .note("write `E(...) when condition`"),
                            );
                        }
                        let uses_call = cx.used.iter().any(|u| call_locals.contains(u));
                        if uses_call {
                            seen_call_line.get_or_insert(x.span);
                        } else if let Some(first) = seen_call_line {
                            self.report(
                                Diagnostic::error(CALL_LOCAL_ORDER, "this fails line comes after one that uses a call's result")
                                    .primary(x.span, "move it above")
                                    .secondary(first, "this line needs the call to have run")
                                    .note("the call runs after every fails line that doesn't use its result, so those lines come first"),
                            );
                        }
                        lines.push(x);
                    }
                    fails = Some(lines);
                }
                BodyItem::Changes(b) => {
                    let mut cx = Cx::new(d, Place::Changes);
                    cx.vars = vars.clone();
                    if let Some((n, t)) = &result {
                        cx.vars.push((n.clone(), t.clone()));
                    }
                    let mut locs = Vec::new();
                    for e in &b.exprs {
                        let (x, _) = self.location(&mut cx, e);
                        locs.push(x);
                    }
                    changes = Some(locs);
                }
                BodyItem::Then(b) => {
                    let mut cx = Cx::new(d, Place::Then);
                    cx.vars = vars.clone();
                    if let Some((n, t)) = &result {
                        cx.vars.push((n.clone(), t.clone()));
                    }
                    then = Some(b.exprs.iter().map(|e| self.fact(&mut cx, e)).collect());
                }
            }
        }

        // auto action trigger
        let auto = if let DeclKind::Auto(a) = &decl.kind {
            let mut cx = Cx::new(d, Place::On);
            cx.vars = vars.clone();
            let on = a.on.iter().map(|e| self.fact(&mut cx, e)).collect();
            let mut cx = Cx::new(d, Place::Within);
            cx.vars = vars.clone();
            let within = self.expect(&mut cx, &a.within, &Ty::Duration, "`within`");
            Some(hir::AutoTrigger { on, within })
        } else {
            None
        };

        let name_span = self.program.def(d).span;
        if kind != "migration" {
            self.errors_match_fails(d, &errors, &fail_errors, name_span);
        }
        self.changes_match_then(
            changes.as_deref().unwrap_or(&[]),
            then.as_deref().unwrap_or(&[]),
            name_span,
            then.is_some(),
        );

        let def = self.def_mut(d);
        def.kind = match &decl.kind {
            DeclKind::Migration(_) => DefKind::Migration(hir::MigrationDef {
                changes: changes.unwrap_or_default(),
                then: then.unwrap_or_default(),
            }),
            _ => {
                let DefKind::Action(a) = std::mem::replace(
                    &mut def.kind,
                    DefKind::Rule(hir::RuleDef {
                        expr: err(name_span),
                    }),
                ) else {
                    return;
                };
                DefKind::Action(hir::ActionDef {
                    locals,
                    needs,
                    fails,
                    changes,
                    then,
                    auto,
                    ..a
                })
            }
        };
    }

    fn slot_order(&mut self, body: &ast::Body, kind: &str) {
        let mut last: Option<usize> = None;
        let mut seen = [false; 4];
        let mut slot_seen = false;
        for item in &body.items {
            match slot_index(item) {
                None => {
                    if slot_seen {
                        self.report(
                            Diagnostic::error(SLOT_ORDER, "locals come before the slots").primary(
                                slot_span(item),
                                "move this local above `needs`, `fails`, `changes` and `then`",
                            ),
                        );
                    }
                }
                Some(i) => {
                    slot_seen = true;
                    if seen[i] {
                        self.report(
                            Diagnostic::error(
                                SLOT_ORDER,
                                format!("an {kind} has one `{}` block", SLOTS[i]),
                            )
                            .primary(slot_span(item), "merge it with the one above"),
                        );
                    } else if last.is_some_and(|l| l > i) {
                        self.report(
                            Diagnostic::error(
                                SLOT_ORDER,
                                format!("`{}` is out of order", SLOTS[i]),
                            )
                            .primary(slot_span(item), "move it up")
                            .note("the slots are, in order: needs, fails, changes, then"),
                        );
                    }
                    seen[i] = true;
                    last = Some(last.map_or(i, |l| l.max(i)));
                }
            }
        }
    }

    /// The action a local calls, when its whole expression is a call to
    /// another module's action.
    fn call_local_target(&mut self, cx: &Cx, e: &ast::Expr) -> Option<DefId> {
        let ast::ExprKind::Call { callee, .. } = &e.kind else {
            return None;
        };
        let segs = dotted(callee)?;
        if segs.len() != 2 {
            return None;
        }
        let m = self
            .info(cx.module)
            .uses
            .iter()
            .find(|u| u.alias == segs[0].0)?
            .module?;
        let &i = self.info(m).values.get(segs[1].0)?;
        let def = DefId {
            module: m,
            index: i,
        };
        matches!(self.program.def(def).kind, DefKind::Action(_)).then_some(def)
    }

    /// One fails line: `E when c`, or an expression of an error type.
    fn fails_line(&mut self, cx: &mut Cx, e: &'p ast::Expr) -> hir::Expr {
        if let ast::ExprKind::Binary {
            op: ast::BinaryOp::When,
            lhs,
            rhs,
        } = &e.kind
        {
            let x = self.expr(cx, lhs, None);
            if !x.ty.is_unknown() && self.error_def(&x.ty).is_none() {
                let h = self.show(&x.ty);
                self.report(
                    Diagnostic::error(
                        NOT_AN_ERROR,
                        format!("the left side of `when` is an error, but this is `{h}`"),
                    )
                    .primary(x.span, "not an error"),
                );
            }
            let c = self.fact(cx, rhs);
            let ty = x.ty.clone().optional();
            return mk(
                ExprKind::When {
                    error: Box::new(x),
                    cond: Box::new(c),
                },
                ty,
                e.span,
            );
        }
        self.expr(cx, e, None)
    }

    /// A location in `changes`: `x`, `x[k]`, `x[k].field`, or
    /// `xs.each { location }`. Returns the state it is rooted in.
    fn location(&mut self, cx: &mut Cx, e: &'p ast::Expr) -> (hir::Expr, Option<DefId>) {
        let span = e.span;
        match &e.kind {
            ast::ExprKind::Name(n) if cx.vars.iter().all(|(v, _)| v != n) => {
                let found = self.info(cx.module).values.get(n.as_str()).copied();
                let def = found.map(|i| DefId {
                    module: cx.module,
                    index: i,
                });
                match def.map(|d| &self.program.def(d).kind) {
                    Some(DefKind::State(s)) => {
                        let ty = s.ty.clone();
                        let def = def.unwrap();
                        (
                            mk(
                                ExprKind::State {
                                    def,
                                    view: StateView::After,
                                },
                                ty,
                                span,
                            ),
                            Some(def),
                        )
                    }
                    _ => {
                        self.report(
                            Diagnostic::error(NOT_A_LOCATION, format!("`{n}` is not state of this module"))
                                .primary(span, "not a location")
                                .note("`changes` lists this module's own state; another module's state changes only through its actions"),
                        );
                        (err(span), None)
                    }
                }
            }
            ast::ExprKind::Index { expr, index } => {
                let (m, root) = self.location(cx, expr);
                let x = match self.base(&m.ty) {
                    Ty::Map(k, v) => {
                        let key = self.expect(cx, index, &k, "the key");
                        mk(
                            ExprKind::Index {
                                expr: Box::new(m),
                                key: Box::new(key),
                            },
                            *v,
                            span,
                        )
                    }
                    t => {
                        if !t.is_unknown() {
                            self.report(
                                Diagnostic::error(
                                    NOT_A_LOCATION,
                                    "only a map is looked up with `[ ]`",
                                )
                                .primary(span, "not a map"),
                            );
                        }
                        err(span)
                    }
                };
                (x, root)
            }
            ast::ExprKind::Member {
                expr,
                name,
                safe: false,
            } => {
                let (r, root) = self.location(cx, expr);
                if r.ty.is_unknown() {
                    return (err(span), root);
                }
                match self
                    .record_fields(&r.ty)
                    .and_then(|fs| fs.into_iter().find(|(f, _)| *f == name.text))
                {
                    Some((_, t)) => {
                        let x = mk(
                            ExprKind::Field {
                                expr: Box::new(r),
                                name: name.text.clone(),
                                safe: false,
                            },
                            t,
                            span,
                        );
                        (x, root)
                    }
                    None => {
                        let h = self.show(&r.ty);
                        self.report(
                            Diagnostic::error(
                                NO_FIELD,
                                format!("`{h}` has no field `{}`", name.text),
                            )
                            .primary(name.span, "not a field"),
                        );
                        (err(span), root)
                    }
                }
            }
            ast::ExprKind::TrailingLambda { callee, lambda } => {
                if let ast::ExprKind::Member { expr, name, .. } = &callee.kind
                    && name.text == "each"
                    && let ast::ExprKind::Lambda { params, body } = &lambda.kind
                {
                    let mut lcx = Cx::new(cx.def, Place::Needs);
                    lcx.vars = cx.vars.clone();
                    let coll = self.expr(&mut lcx, expr, None);
                    let elem = match self.base(coll.ty.non_null()) {
                        Ty::List(t) | Ty::Set(t) => *t,
                        t if t.is_unknown() => Ty::Error,
                        _ => {
                            self.report(
                                Diagnostic::error(
                                    NOT_A_LOCATION,
                                    "`.each` goes over a list or a set",
                                )
                                .primary(expr.span, "not a list or set"),
                            );
                            Ty::Error
                        }
                    };
                    let n = cx.vars.len();
                    let names = match params {
                        Some(ps) if ps.len() == 1 => {
                            cx.vars.push((ps[0].text.clone(), elem));
                            vec![ps[0].text.clone()]
                        }
                        Some(_) => {
                            self.report(
                                Diagnostic::error(LAMBDA, "`.each` names one parameter")
                                    .primary(lambda.span, "as in `xs.each { x -> todos[x.id] }`"),
                            );
                            return (err(span), None);
                        }
                        None => {
                            cx.it.push(elem);
                            vec!["it".to_string()]
                        }
                    };
                    let (inner, root) = self.location(cx, body);
                    if params.is_none() {
                        cx.it.pop();
                    }
                    cx.vars.truncate(n);
                    let l = mk(
                        ExprKind::Lambda {
                            params: names,
                            body: Box::new(inner),
                        },
                        Ty::Error,
                        lambda.span,
                    );
                    let x = mk(
                        ExprKind::Builtin {
                            op: hir::Builtin::Each,
                            receiver: Some(Box::new(coll)),
                            args: vec![l],
                        },
                        Ty::Error,
                        span,
                    );
                    return (x, root);
                }
                self.not_location(span)
            }
            ast::ExprKind::It => {
                self.report(
                    Diagnostic::error(NOT_A_LOCATION, "`it` is a value, not a location")
                        .primary(span, "name the state, as in `orders[it.id]`"),
                );
                (err(span), None)
            }
            _ => self.not_location(span),
        }
    }

    fn not_location(&mut self, span: Span) -> (hir::Expr, Option<DefId>) {
        self.report(
            Diagnostic::error(NOT_A_LOCATION, "`changes` lists locations of this module's state")
                .primary(span, "not a location")
                .note("write state, a map entry or a field: `orders`, `orders[id]`, `orders[id].status`, or `xs.each { orders[it.id] }`"),
        );
        (err(span), None)
    }

    fn errors_match_fails(
        &mut self,
        d: DefId,
        errors: &[DefId],
        fails: &[(DefId, Span)],
        name_span: Span,
    ) {
        let listed: HashSet<DefId> = errors.iter().copied().collect();
        let mut reported = HashSet::new();
        for (e, span) in fails {
            if !listed.contains(e) && reported.insert(*e) {
                let n = self.short_name(d, *e);
                self.report(
                    Diagnostic::error(
                        ERRORS_VS_FAILS,
                        format!("`{n}` can fail here but isn't in the errors list"),
                    )
                    .primary(*span, "fails with it")
                    .secondary(name_span, format!("add `{n}` to this action's errors")),
                );
            }
        }
        let failing: HashSet<DefId> = fails.iter().map(|(e, _)| *e).collect();
        for e in errors {
            if !failing.contains(e) {
                let n = self.short_name(d, *e);
                self.report(
                    Diagnostic::error(ERRORS_VS_FAILS, format!("`{n}` is in the errors list, but no fails line returns it"))
                        .primary(name_span, "this action")
                        .note("the errors list matches the fails block exactly; remove it or add the fails line"),
                );
            }
        }
    }

    fn short_name(&self, from: DefId, d: DefId) -> String {
        if from.module == d.module {
            self.program.def(d).name.clone()
        } else {
            self.program.qualified_name(d)
        }
    }

    /// Every location in `changes` is described in `then`, and `then`
    /// describes no other location. A location is state with keys and
    /// fields, such as `todos[id].done`; a fact about a coarser location
    /// (`after.todos`, as in `id !in after.todos`) describes everything
    /// under it.
    fn changes_match_then(
        &mut self,
        changes: &[hir::Expr],
        then: &[hir::Expr],
        name_span: Span,
        has_then: bool,
    ) {
        let changed: Vec<Loc> = changes.iter().filter_map(loc_of_change).collect();
        let mut described: Vec<Loc> = Vec::new();
        for e in then {
            after_locs(e, &mut described);
        }
        let mut done = HashSet::new();
        for c in &changed {
            if !described.iter().any(|d| d.overlaps(c)) && done.insert(c.show(self)) {
                let n = c.show(self);
                self.report(
                    Diagnostic::error(
                        CHANGES_VS_THEN,
                        format!("`{n}` may change, but `then` doesn't say how"),
                    )
                    .primary(c.span, "listed in changes")
                    .secondary(
                        name_span,
                        if has_then {
                            "in this action"
                        } else {
                            "this action has no `then`"
                        },
                    )
                    .note(format!(
                        "add a fact about `after.{n}` to `then`, or remove it from changes"
                    )),
                );
            }
        }
        let mut done = HashSet::new();
        for d in &described {
            if !changed.iter().any(|c| c.overlaps(d)) && done.insert(d.show(self)) {
                let n = d.show(self);
                self.report(
                    Diagnostic::error(
                        CHANGES_VS_THEN,
                        format!("`then` describes `after.{n}`, but changes doesn't list it"),
                    )
                    .primary(
                        d.span,
                        "a location that doesn't change is the same before and after",
                    )
                    .note(format!(
                        "add `{n}` to changes, or write `before.` instead of `after.`"
                    )),
                );
            }
        }
    }
}

/// A location: state, then keys and fields.
struct Loc {
    root: DefId,
    steps: Vec<Step>,
    span: Span,
}

#[derive(PartialEq)]
enum Step {
    /// A map key, as written; `None` when it can't be compared by its
    /// text (it matches any key).
    Key(Option<String>),
    Field(String),
}

impl Loc {
    /// One location contains the other.
    fn overlaps(&self, other: &Loc) -> bool {
        self.root == other.root
            && self
                .steps
                .iter()
                .zip(&other.steps)
                .all(|(a, b)| match (a, b) {
                    (Step::Key(None), Step::Key(_)) | (Step::Key(_), Step::Key(None)) => true,
                    _ => a == b,
                })
    }

    fn show(&self, c: &Checker) -> String {
        let mut s = c.program.def(self.root).name.clone();
        for step in &self.steps {
            match step {
                Step::Key(Some(k)) => s.push_str(&format!("[{k}]")),
                Step::Key(None) => s.push_str("[...]"),
                Step::Field(f) => {
                    s.push('.');
                    s.push_str(f);
                }
            }
        }
        s
    }
}

/// The location a chain of keys and fields over `after.x` reads.
fn chain(e: &hir::Expr) -> Option<Loc> {
    match &e.kind {
        ExprKind::State {
            def,
            view: StateView::After,
        } => Some(Loc {
            root: *def,
            steps: Vec::new(),
            span: e.span,
        }),
        ExprKind::Index { expr, key } => {
            let mut l = chain(expr)?;
            l.steps.push(Step::Key(key_text(key)));
            l.span = e.span;
            Some(l)
        }
        ExprKind::Field { expr, name, .. } => {
            let mut l = chain(expr)?;
            l.steps.push(Step::Field(name.clone()));
            l.span = e.span;
            Some(l)
        }
        _ => None,
    }
}

fn loc_of_change(e: &hir::Expr) -> Option<Loc> {
    if let ExprKind::Builtin {
        op: hir::Builtin::Each,
        ..
    } = &e.kind
    {
        let root = crate::stores::location_root(e)?;
        return Some(Loc {
            root,
            steps: Vec::new(),
            span: e.span,
        });
    }
    chain(e)
}

/// Every `after.` location a fact reads, outermost chains only.
fn after_locs(e: &hir::Expr, out: &mut Vec<Loc>) {
    if let Some(l) = chain(e) {
        out.push(l);
        // keys may read other locations
        let mut cur = e;
        loop {
            match &cur.kind {
                ExprKind::Index { expr, key } => {
                    after_locs(key, out);
                    cur = expr;
                }
                ExprKind::Field { expr, .. } => cur = expr,
                _ => return,
            }
        }
    }
    visit_children(e, &mut |c| after_locs(c, out));
}

fn visit_children(e: &hir::Expr, f: &mut dyn FnMut(&hir::Expr)) {
    match &e.kind {
        ExprKind::Duration { count, .. } => f(count),
        ExprKind::Unary { expr, .. } => f(expr),
        ExprKind::Binary { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::Is { expr, .. } | ExprKind::Field { expr, .. } => f(expr),
        ExprKind::If { cond, then, els } => {
            f(cond);
            f(then);
            f(els);
        }
        ExprKind::When { error, cond } => {
            f(error);
            f(cond);
        }
        ExprKind::Index { expr, key } => {
            f(expr);
            f(key);
        }
        ExprKind::Call { args, .. } | ExprKind::Construct { args, .. } => args.iter().for_each(f),
        ExprKind::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                f(r);
            }
            args.iter().for_each(f);
        }
        ExprKind::Lambda { body, .. } => f(body),
        ExprKind::Eventually { cond, within } => {
            f(cond);
            f(within);
        }
        _ => {}
    }
}

/// A key as text, for comparing `todos[id]` in changes with
/// `after.todos[id]` in then.
fn key_text(e: &hir::Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(n) => Some(n.clone()),
        ExprKind::Int(s) | ExprKind::Decimal(s) => Some(s.clone()),
        ExprKind::String(s) => Some(format!("\"{s}\"")),
        ExprKind::Field {
            expr,
            name,
            safe: false,
        } => Some(format!("{}.{name}", key_text(expr)?)),
        _ => None,
    }
}
