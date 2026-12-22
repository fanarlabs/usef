//! Reads (`pub fn` with a body): the code must return exactly what the
//! definition says, at one step.
//!
//! A read that makes several storage calls sees a different step at each
//! one, since other requests may run in between. Its result must still be
//! the definition at a single step, as if the read ran there whole. The
//! step is where a transaction it made committed (a read-only one checks
//! that what it read is still true), or else its last storage call.
//!
//! Reading many rows: `for (const r of found) rows.set(r, await get(r))`
//! reads each row the search found, each at a step of its own. Each row it
//! got is any value of the type: the loop's rows are a map of their own
//! (types only), and the body runs once, for any one ref. A transaction
//! that takes `rows` as its reads commits only where every found key
//! still holds the row read for it, so there `values(rows)` is the
//! found values exactly.
//!
//! The result is compared without order (a map's values have none):
//! each element comes from a key, and both sides must have the same keys
//! with the same values there.

use vow_hir::{self as hir, DefId, Ty};
use vow_logic::sx::{Sx, a, and, app, eq, implies, or};
use vow_span::Span;

use super::{Flow, Item, ItemsKind, Pass, PathResult, Run, V, Var, Verifier, line_of};
use crate::ir;

/// A map of reads filled by a `for` over what `search` found: for each
/// found key `k`, the row `val` (which mentions `k`).
#[derive(Clone, Debug)]
pub(super) struct Rows {
    pub(super) st: DefId,
    filter: Option<(String, Sx)>,
    found: Sx,
    k: Sx,
    val: Sx,
}

/// The `for` being run: its state, the ref's key (any one), and the
/// search it goes over.
#[derive(Clone, Debug)]
pub(super) struct Each {
    st: DefId,
    k: Sx,
    filter: Option<(String, Sx)>,
    found: Sx,
}

impl Verifier<'_> {
    /// One path through a read.
    pub(super) fn read_path(
        &self,
        f: &hir::FnDef,
        decisions: &[bool],
        pass: Pass,
    ) -> Result<PathResult, Vec<super::Diagnostic>> {
        let p = self.p;
        let name = p.qualified_name(self.def);
        let Some(body) = &f.body else {
            unreachable!("only reads with a body are run")
        };
        let (mut run, env, _) = self.begin(decisions, pass, &f.params)?;
        run.env = env.clone();
        let flow = run.block(&self.method.body);
        if !run.diags.is_empty() {
            return Err(run.diags);
        }
        let (v, span) = match flow {
            Flow::Return(v, s) => (v, s),
            Flow::Throw(s) | Flow::Again(s) => {
                let line = line_of(self.source, s);
                let what = if matches!(flow, Flow::Again(_)) {
                    format!("the path that tries again at line {line}")
                } else {
                    format!("the path that stops with a defect at line {line}")
                };
                return self.finish(run, what);
            }
            Flow::Continue => {
                return Err(vec![run.error(
                    self.method.span,
                    "this path ends without returning".into(),
                )]);
            }
        };
        // the step the read is taken at
        let step = match (&run.committed, &run.step) {
            (Some((at, _)), _) => Some(at.clone()),
            (None, Some(at)) => Some(at.clone()),
            (None, None) => None,
        };
        if let Some(at) = step {
            for (s, t) in at {
                run.e.set_state(s, vow_hir::StateView::Before, t);
            }
        }
        let goal = run.same_result(v, body, &env, span);
        if !run.diags.is_empty() {
            return Err(run.diags);
        }
        let short = name.rsplit('.').next().unwrap_or(&name).to_string();
        let text = if matches!(run.e.base(&f.ret), Ty::List(_) | Ty::Set(_)) {
            format!("the result holds exactly the values `{short}` says (in any order)")
        } else {
            format!("the result is what `{short}` says")
        };
        run.goal(text, goal);
        let what = format!("the path returning at line {}", line_of(self.source, span));
        self.finish(run, what)
    }
}

impl Run<'_, '_> {
    /// `for (const r of found) { .. }`: the body once, for any one ref
    /// the search found.
    pub(super) fn for_found(
        &mut self,
        name: &str,
        iter: &ir::Expr,
        body: &[ir::Stmt],
        span: Span,
    ) -> Flow {
        if self.each.is_some() {
            self.fail(span, "a `for` inside a `for` is checked in a later version");
            return Flow::Continue;
        }
        let V::Found(st, filter, found) = self.eval(iter, None, true) else {
            self.fail(
                iter.span,
                "a `for` goes over what `search` found: `for (const r of found)`",
            );
            return Flow::Continue;
        };
        let k = self.e.bound_var("each");
        let (taken, goals) = (self.taken.len(), self.goals.len());
        let mark = self.vars.len();
        let outer = self.loop_mark.replace(mark);
        self.each = Some(Each {
            st,
            k: k.clone(),
            filter,
            found,
        });
        self.vars.push(Var {
            name: name.to_string(),
            val: V::Ref(st, k),
            mutable: false,
        });
        let line = self.line(span);
        self.show(
            span,
            format!("the loop at line {line} reads each ref found"),
            None,
        );
        let flow = self.block(body);
        self.vars.truncate(mark);
        self.loop_mark = outer;
        self.each = None;
        if !matches!(flow, Flow::Continue) || self.taken.len() != taken || self.goals.len() != goals
        {
            self.fail(
                span,
                "the body of a `for` over what `search` found reads rows into a map (`rows.set(r, await ctx.Postgres.get(r))`): branches, checks and returns there are checked in a later version",
            );
        }
        Flow::Continue
    }

    /// `rows.set(r, row)` inside the `for`.
    pub(super) fn rows_set(&mut self, var: &str, args: &[ir::Expr], span: Span) -> V {
        let Some(each) = self.each.clone() else {
            return self.fail(
                span,
                "fill the reads in a `for` over what `search` found; write single reads as `new Map([[ref, row]])`",
            );
        };
        let (Some(r0), Some(v0)) = (args.first(), args.get(1)) else {
            return self.fail(span, "`set` takes a ref and a row");
        };
        match self.eval(r0, None, false) {
            V::Ref(st, k) if st == each.st && k == each.k => {}
            _ => return self.fail(r0.span, "the key is the loop's ref"),
        }
        let vt = self.value_ty(each.st);
        let opt = Ty::Optional(Box::new(vt));
        let val = match self.eval(v0, None, true) {
            V::MaybeRow(st, _, o) if st == each.st => o,
            V::Row(st, _, v) if st == each.st => self.e.some(&opt, v),
            V::Null => self.e.none(&opt),
            _ => {
                return self.fail(
                    v0.span,
                    "the row is what `get` gave, a row from `row(key, value)`, or null",
                );
            }
        };
        let Some(i) = self.vars.iter().rposition(|v| v.name == var) else {
            return V::Undef;
        };
        if let V::Rows(Some(r)) = &self.vars[i].val
            && r.k != each.k
        {
            return self.fail(span, "these rows were filled by another `for`");
        }
        self.vars[i].val = V::Rows(Some(Box::new(Rows {
            st: each.st,
            filter: each.filter,
            found: each.found,
            k: each.k,
            val,
        })));
        V::Undef
    }

    /// `get(r)` inside the `for`: the row at that ref, at a step of its
    /// own, so any value of its type.
    pub(super) fn get_each(&mut self, st: DefId, k: Sx, span: Span) -> V {
        let each = self.each.clone().expect("inside a for");
        if st != each.st || k != each.k {
            return self.fail(span, "inside the `for`, `get` reads the loop's ref");
        }
        let line = self.line(span);
        if !self.listed(&each.found) {
            let rows = self.e.fresh_state(st, &format!("each{line}"));
            return V::MaybeRow(st, k.clone(), app("select", vec![rows, k]));
        }
        // with the found keys listed, only the rows at those keys matter:
        // a map with no entries of its own, typed there
        let ty = match &self.v.p.def(st).kind {
            vow_hir::DefKind::State(d) => d.ty.clone(),
            _ => Ty::Error,
        };
        let sort = self.e.sort(&ty);
        let name = format!("{}@each{line}", self.v.p.def(st).name);
        let rows = self.e.fresh_const(&name, sort);
        let opt = Ty::Optional(Box::new(self.value_ty(st)));
        let env = self.env.clone();
        let mut shown = Vec::new();
        for (_, key, _) in self.e.entries_of(&each.found).unwrap_or_default() {
            let row = app("select", vec![rows.clone(), key.clone()]);
            let inv = self.e.inv(&opt, row.clone(), &env);
            self.e.assume(None, inv);
            let some = self.e.is_some(&opt, row.clone());
            let val = self.e.val(&opt, row);
            shown.push((some, key, val));
        }
        self.shows.push(super::Show {
            line,
            text: "the rows `get` gave, each as other requests left it then".into(),
            term: None,
            entries: shown,
        });
        V::MaybeRow(st, k.clone(), app("select", vec![rows, k]))
    }

    /// Whether a map's entries are listed (bounded checks and replays).
    fn listed(&self, m: &Sx) -> bool {
        (!self.e.unbounded || self.e.pinned.is_some()) && self.e.entries_of(m).is_some()
    }

    /// At the commit: every key the search found holds the row read.
    pub(super) fn assume_rows(&mut self, rows: &Rows) {
        let now = self.stores[&rows.st].clone();
        let at = |r: &Rows, key: &Sx| replace(&r.val, &r.k, key);
        if self.listed(&rows.found) {
            for (_, key, _) in self.e.entries_of(&rows.found).unwrap_or_default() {
                let m = self.matches(rows.st, &rows.found, &key, rows.filter.as_ref());
                let x = implies(
                    m,
                    eq(
                        app("select", vec![now.clone(), key.clone()]),
                        at(rows, &key),
                    ),
                );
                self.e.assume(None, x);
            }
            return;
        }
        let kt = self.key_ty(rows.st);
        let ks = self.e.sort(&kt);
        let x = self.e.bound_var("k");
        let mark = self.e.enter(x.clone(), ks.clone());
        let m = self.matches(rows.st, &rows.found, &x, rows.filter.as_ref());
        self.e.leave(mark);
        let body = implies(m, eq(app("select", vec![now, x.clone()]), at(rows, &x)));
        let all = self.e.forall(&x, &ks, body);
        self.e.assume(None, all);
    }

    /// `values(rows)`: the value of each row read that is there.
    pub(super) fn rows_items(&mut self, rows: &Rows) -> V {
        let vt = self.value_ty(rows.st);
        let opt = Ty::Optional(Box::new(vt.clone()));
        let item = |r: &mut Self, key: &Sx| -> Item {
            let row = replace(&rows.val, &rows.k, key);
            let m = r.matches(rows.st, &rows.found, key, rows.filter.as_ref());
            let has = r.e.is_some(&opt, row.clone());
            Item {
                guard: and(vec![m, has]),
                key: Some(key.clone()),
                elem: r.e.val(&opt, row),
            }
        };
        if self.listed(&rows.found) {
            let keys: Vec<Sx> = self
                .e
                .entries_of(&rows.found)
                .unwrap_or_default()
                .into_iter()
                .map(|(_, k, _)| k)
                .collect();
            let items = keys.iter().map(|k| item(self, k)).collect();
            return V::Items(items, ItemsKind::Of(vt), None);
        }
        let kt = self.key_ty(rows.st);
        let ks = self.e.sort(&kt);
        let x = self.e.bound_var("k");
        let mark = self.e.enter(x.clone(), ks.clone());
        let it = item(self, &x);
        self.e.leave(mark);
        V::Items(vec![it], ItemsKind::Of(vt), Some((x, ks)))
    }

    /// Whether the code's result is what the definition says, at the
    /// step set in the encoder.
    fn same_result(&mut self, v: V, body: &hir::Expr, env: &vow_logic::enc::Env, span: Span) -> Sx {
        let ret = body.ty.clone();
        if !matches!(self.e.base(&ret), Ty::List(_) | Ty::Set(_)) {
            let x = self.term_of(v, &ret, span, "the result");
            let want = self.e.ex_as(body, &ret, env);
            return eq(x, want);
        }
        let V::Items(items, _, binder) = v else {
            self.fail(
                span,
                "the verifier compares a collection the code built from what storage gave (`s.values(rows)`, `.filter(..)`)",
            );
            return a("false");
        };
        let u = self.e.unfold(body, env);
        let def = side(u.items.clone(), u.binder.clone());
        let code = side(
            items
                .into_iter()
                .map(|it| (it.guard, it.key, it.elem))
                .collect(),
            binder,
        );
        let goal = match (code, def) {
            _ if u.ordered => None,
            (Some(c), Some(d)) => Some(compare(self, c, d)),
            _ => None,
        };
        self.e.end_unfolded(&u);
        goal.unwrap_or_else(|| {
            self.fail(
                span,
                "this result can't be compared with the definition yet: both must be values found by key (like a map's values), in no particular order",
            );
            a("false")
        })
    }
}

/// One side of the comparison: listed elements with their keys, or one
/// element over a bound key.
enum Side {
    Listed(Vec<(Sx, Sx, Sx)>),
    Bound {
        var: Sx,
        sort: Sx,
        guard: Sx,
        elem: Sx,
    },
}

fn side(items: Vec<(Sx, Option<Sx>, Sx)>, binder: Option<(Sx, Sx)>) -> Option<Side> {
    match binder {
        Some((var, sort)) => {
            let [(guard, Some(key), elem)] = <[_; 1]>::try_from(items).ok()? else {
                return None;
            };
            (key == var).then_some(Side::Bound {
                var,
                sort,
                guard,
                elem,
            })
        }
        None => items
            .into_iter()
            .map(|(g, k, e)| Some((g, k?, e)))
            .collect::<Option<Vec<_>>>()
            .map(Side::Listed),
    }
}

/// The same keys on both sides, with equal values there.
fn compare(r: &mut Run<'_, '_>, code: Side, def: Side) -> Sx {
    match (code, def) {
        (Side::Listed(c), Side::Listed(d)) => and(vec![covered(&c, &d), covered(&d, &c)]),
        (Side::Listed(l), b @ Side::Bound { .. }) | (b @ Side::Bound { .. }, Side::Listed(l)) => {
            let Side::Bound {
                var,
                sort,
                guard,
                elem,
            } = b
            else {
                unreachable!()
            };
            // each listed element is the bound side's at its key
            let mut parts: Vec<Sx> = l
                .iter()
                .map(|(g, k, e)| {
                    implies(
                        g.clone(),
                        and(vec![
                            replace(&guard, &var, k),
                            eq(replace(&elem, &var, k), e.clone()),
                        ]),
                    )
                })
                .collect();
            // and every key the bound side has is listed
            let some = or(l
                .iter()
                .map(|(g, k, e)| {
                    and(vec![
                        g.clone(),
                        eq(k.clone(), var.clone()),
                        eq(e.clone(), elem.clone()),
                    ])
                })
                .collect());
            parts.push(r.e.forall(&var, &sort, implies(guard, some)));
            and(parts)
        }
        (
            Side::Bound {
                var,
                sort,
                guard,
                elem,
            },
            Side::Bound {
                var: v2,
                guard: g2,
                elem: e2,
                ..
            },
        ) => {
            let g2 = replace(&g2, &v2, &var);
            let e2 = replace(&e2, &v2, &var);
            let body = and(vec![eq(guard.clone(), g2), implies(guard, eq(elem, e2))]);
            r.e.forall(&var, &sort, body)
        }
    }
}

/// Every element of `xs` is in `ys`, at the same key.
fn covered(xs: &[(Sx, Sx, Sx)], ys: &[(Sx, Sx, Sx)]) -> Sx {
    and(xs
        .iter()
        .map(|(g, k, e)| {
            let some = or(ys
                .iter()
                .map(|(g2, k2, e2)| {
                    and(vec![
                        g2.clone(),
                        eq(k2.clone(), k.clone()),
                        eq(e2.clone(), e.clone()),
                    ])
                })
                .collect());
            implies(g.clone(), some)
        })
        .collect())
}

/// `x` with the atom `at` replaced by `with`.
fn replace(x: &Sx, at: &Sx, with: &Sx) -> Sx {
    if x == at {
        return with.clone();
    }
    match x {
        Sx::A(_) => x.clone(),
        Sx::L(xs) => Sx::L(xs.iter().map(|y| replace(y, at, with)).collect()),
    }
}
