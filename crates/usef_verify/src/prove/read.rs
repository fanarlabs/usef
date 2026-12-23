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

use usef_hir::{self as hir, DefId, Ty};
use usef_logic::sx::{self, Sx, a, and, app, eq, implies, or};
use usef_span::Span;

use super::{Flow, Item, ItemsKind, Pass, PathResult, Run, V, Var, Verifier, line_of};
use crate::ir;

/// A map of reads (`ref` to row or null), in parts: each part is the
/// keys `key` of state `st` where `guard` holds, each holding `val` (an
/// option). A part with a binder stands for every value of its variable;
/// one from a `for` over what `search` found has distinct keys, so its
/// values can be listed.
#[derive(Clone, Debug, Default)]
pub(super) struct Rows {
    parts: Vec<Part>,
}

#[derive(Clone, Debug)]
struct Part {
    st: DefId,
    binder: Option<(Sx, Sx)>,
    guard: Sx,
    key: Sx,
    val: Sx,
    found: bool,
}

/// The `for` being run: the atom that stands for its element in the
/// body, and the elements it goes over.
#[derive(Clone, Debug)]
pub(super) struct Each {
    atom: Sx,
    cases: Cases,
    /// Over what `search` found (keys of this state), or over a list.
    found: Option<DefId>,
}

/// The elements of a `for`: listed (guard, element), or one element over
/// a bound variable.
#[derive(Clone, Debug)]
enum Cases {
    Listed(Vec<(Sx, Sx)>),
    Bound {
        var: Sx,
        sort: Sx,
        guard: Sx,
        elem: Sx,
    },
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
                run.e.set_state(s, usef_hir::StateView::Before, t);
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
    /// `for (const x of xs) { .. }` over what `search` found or over a
    /// list: the body once, for any one element.
    pub(super) fn for_each(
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
        let atom = self.e.bound_var("each");
        let (cases, found, var) = match self.eval(iter, None, true) {
            V::Found(st, filter, m) => {
                let cases = if self.listed(&m) {
                    let keys: Vec<Sx> = self
                        .e
                        .entries_of(&m)
                        .unwrap_or_default()
                        .into_iter()
                        .map(|(_, k, _)| k)
                        .collect();
                    Cases::Listed(
                        keys.into_iter()
                            .map(|k| (self.matches(st, &m, &k, filter.as_ref()), k))
                            .collect(),
                    )
                } else {
                    let kt = self.key_ty(st);
                    let ks = self.e.sort(&kt);
                    let x = self.e.bound_var("k");
                    let mark = self.e.enter(x.clone(), ks.clone());
                    let g = self.matches(st, &m, &x, filter.as_ref());
                    self.e.leave(mark);
                    Cases::Bound {
                        var: x.clone(),
                        sort: ks,
                        guard: g,
                        elem: x,
                    }
                };
                (cases, Some(st), V::Ref(st, atom.clone()))
            }
            V::T(x, t) => {
                let Some((items, kind, binder)) = self.items_of_term(x, &t) else {
                    self.fail(
                        iter.span,
                        "a `for` goes over a list, or what `search` found",
                    );
                    return Flow::Continue;
                };
                let ItemsKind::Of(et) = kind else {
                    self.fail(
                        iter.span,
                        "a `for` over a map is checked in a later version",
                    );
                    return Flow::Continue;
                };
                let cases = match binder {
                    Some((var, sort)) => {
                        let it = items.into_iter().next().expect("one item");
                        Cases::Bound {
                            var,
                            sort,
                            guard: it.guard,
                            elem: it.elem,
                        }
                    }
                    None => {
                        Cases::Listed(items.into_iter().map(|it| (it.guard, it.elem)).collect())
                    }
                };
                (cases, None, V::T(atom.clone(), et))
            }
            V::Undef => return Flow::Continue,
            _ => {
                self.fail(
                    iter.span,
                    "a `for` goes over a list, or what `search` found",
                );
                return Flow::Continue;
            }
        };
        let (taken, goals) = (self.taken.len(), self.goals.len());
        let mark = self.vars.len();
        let outer = self.loop_mark.replace(mark);
        self.each = Some(Each { atom, cases, found });
        self.vars.push(Var {
            name: name.to_string(),
            val: var,
            mutable: false,
        });
        let line = self.line(span);
        self.show(
            span,
            format!("the loop at line {line} runs for each element"),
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
                "the body of a `for` reads rows into a map (`rows.set(ref, await ctx.Postgres.get(ref))`): branches, checks and returns there are checked in a later version",
            );
        }
        Flow::Continue
    }

    /// A list or set as items.
    pub(super) fn items_of_term(&mut self, x: Sx, t: &Ty) -> Option<Listing> {
        let et = match self.e.base(t) {
            Ty::List(e) | Ty::Set(e) => *e,
            _ => return None,
        };
        let var = self.bind(x, t);
        let env = self.env.clone();
        let u = self.e.unfold(&var, &env);
        self.e.end_unfolded(&u);
        let items = u
            .items
            .into_iter()
            .map(|(guard, key, elem)| Item { guard, key, elem })
            .collect();
        Some((items, ItemsKind::Of(et), u.binder))
    }

    /// `rows.set(ref, row)`: inside a `for`, for each element; outside,
    /// one entry.
    pub(super) fn rows_set(&mut self, var: &str, args: &[ir::Expr], span: Span) -> V {
        let (Some(r0), Some(v0)) = (args.first(), args.get(1)) else {
            return self.fail(span, "`set` takes a ref and a row");
        };
        let V::Ref(st, key) = self.eval(r0, None, false) else {
            return self.fail(r0.span, "the key is a ref: `store.ref(key)`");
        };
        let vt = self.value_ty(st);
        let opt = Ty::Optional(Box::new(vt));
        let val = match self.eval(v0, None, true) {
            V::MaybeRow(s2, _, o) if s2 == st => o,
            V::Row(s2, _, v) if s2 == st => self.e.some(&opt, v),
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
        let mut parts = Vec::new();
        match &self.each {
            None => parts.push(Part {
                st,
                binder: None,
                guard: a("true"),
                key,
                val,
                found: false,
            }),
            Some(each) => {
                let found = each.found == Some(st) && key == each.atom;
                match &each.cases {
                    Cases::Listed(cs) => {
                        for (g, e) in cs {
                            parts.push(Part {
                                st,
                                binder: None,
                                guard: g.clone(),
                                key: replace(&key, &each.atom, e),
                                val: replace(&val, &each.atom, e),
                                found,
                            });
                        }
                    }
                    Cases::Bound {
                        var,
                        sort,
                        guard,
                        elem,
                    } => parts.push(Part {
                        st,
                        binder: Some((var.clone(), sort.clone())),
                        guard: guard.clone(),
                        key: replace(&key, &each.atom, elem),
                        val: replace(&val, &each.atom, elem),
                        found,
                    }),
                }
            }
        }
        let mut rows = match &self.vars[i].val {
            V::Rows(Some(r)) => (**r).clone(),
            _ => Rows::default(),
        };
        rows.parts.extend(parts);
        self.vars[i].val = V::Rows(Some(Box::new(rows)));
        V::Undef
    }

    /// `$.get(rows, ref)`: the row read at that ref, found by value. Asked
    /// of a key the map doesn't hold, it gives null; here it is any row or
    /// none, which covers that.
    pub(super) fn rows_get(&mut self, var: &str, args: &[ir::Expr], span: Span) -> V {
        let Some(V::Rows(rows)) = self.lookup(var).cloned() else {
            return V::Undef;
        };
        let Some(V::Ref(st, q)) = args.first().map(|x| self.eval(x, None, false)) else {
            return self.fail(span, "`$.get(rows, ref)` takes a ref: `store.ref(key)`");
        };
        let rows = rows.map(|r| *r).unwrap_or_default();
        let vt = self.value_ty(st);
        let opt = Ty::Optional(Box::new(vt));
        let same: Vec<&Part> = rows.parts.iter().filter(|p| p.st == st).collect();
        // every part reads one map (a `get` in a `for`): a part with an
        // equal key holds that map's row there; elsewhere, any row or none
        let map_of = |p: &Part| match &p.val {
            Sx::L(xs) if xs.len() == 3 && xs[0] == a("select") && xs[2] == p.key => {
                Some(xs[1].clone())
            }
            _ => None,
        };
        if let Some(m) = same.first().and_then(|p| map_of(p))
            && same.iter().all(|p| map_of(p).as_ref() == Some(&m))
        {
            let mut hits = Vec::new();
            for p in &same {
                let hit = and(vec![p.guard.clone(), eq(p.key.clone(), q.clone())]);
                hits.push(match &p.binder {
                    Some((v, s)) => self.e.exists(v, s, hit),
                    None => hit,
                });
            }
            let other = self.e.fresh_value("unread", &opt);
            let row = app("select", vec![m, q.clone()]);
            return V::MaybeRow(st, q, sx::ite(or(hits), row, other));
        }
        // listed entries: the first one set at an equal key, as `$.get`
        // finds it
        if same.iter().all(|p| p.binder.is_none()) {
            let mut acc = self.e.fresh_value("unread", &opt);
            for p in same.iter().rev() {
                acc = sx::ite(
                    and(vec![p.guard.clone(), eq(p.key.clone(), q.clone())]),
                    p.val.clone(),
                    acc,
                );
            }
            return V::MaybeRow(st, q, acc);
        }
        self.fail(
            span,
            "this `get` on the rows read is checked in a later version",
        )
    }

    /// `get(ref)` inside the `for`: the row there, at a step of its own,
    /// so any value of its type.
    pub(super) fn get_each(&mut self, st: DefId, k: Sx, span: Span) -> V {
        let each = self.each.clone().expect("inside a for");
        let line = self.line(span);
        let Cases::Listed(cases) = &each.cases else {
            let rows = self.e.fresh_state(st, &format!("each{line}"));
            return V::MaybeRow(st, k.clone(), app("select", vec![rows, k]));
        };
        // with the elements listed, only the rows at their keys matter: a
        // map with no entries of its own, typed there
        let ty = match &self.v.p.def(st).kind {
            usef_hir::DefKind::State(d) => d.ty.clone(),
            _ => Ty::Error,
        };
        let sort = self.e.sort(&ty);
        let name = format!("{}@each{line}", self.v.p.def(st).name);
        let rows = self.e.fresh_const(&name, sort);
        let opt = Ty::Optional(Box::new(self.value_ty(st)));
        let env = self.env.clone();
        let mut shown = Vec::new();
        for (g, e) in cases.clone() {
            let key = replace(&k, &each.atom, &e);
            let row = app("select", vec![rows.clone(), key.clone()]);
            let inv = self.e.inv(&opt, row.clone(), &env);
            // the map is fresh, so its rows may be typed at every listed
            // key, read or not (a guard here slows the search for examples)
            self.e.assume(None, inv);
            let some = self.e.is_some(&opt, row.clone());
            let val = self.e.val(&opt, row);
            shown.push((and(vec![g, some]), key, val));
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

    /// At the commit: every key read still holds the row read.
    pub(super) fn assume_rows(&mut self, rows: &Rows) {
        for p in &rows.parts {
            let now = self.stores[&p.st].clone();
            let body = implies(
                p.guard.clone(),
                eq(app("select", vec![now, p.key.clone()]), p.val.clone()),
            );
            let x = match &p.binder {
                None => body,
                Some((v, s)) => self.e.forall(v, s, body),
            };
            self.e.assume(None, x);
        }
    }

    /// `values(rows)`: the value of each row read that is there, for rows
    /// read in a `for` over what `search` found.
    pub(super) fn rows_items(&mut self, st: DefId, rows: &Rows, span: Span) -> V {
        let vt = self.value_ty(st);
        let opt = Ty::Optional(Box::new(vt.clone()));
        if rows.parts.iter().any(|p| !p.found || p.st != st) {
            return self.fail(
                span,
                "`values` takes rows read in a `for` over what `search` found",
            );
        }
        let item = |r: &mut Self, p: &Part| -> Item {
            let has = r.e.is_some(&opt, p.val.clone());
            Item {
                guard: and(vec![p.guard.clone(), has]),
                key: Some(p.key.clone()),
                elem: r.e.val(&opt, p.val.clone()),
            }
        };
        match rows.parts.as_slice() {
            [p] if p.binder.is_some() => {
                let it = item(self, p);
                V::Items(vec![it], ItemsKind::Of(vt), p.binder.clone())
            }
            ps if ps.iter().all(|p| p.binder.is_none()) => {
                let items = ps.iter().map(|p| item(self, p)).collect();
                V::Items(items, ItemsKind::Of(vt), None)
            }
            _ => self.fail(
                span,
                "`values` of rows from more than one `for` is checked in a later version",
            ),
        }
    }

    /// Whether the code's result is what the definition says, at the
    /// step set in the encoder.
    fn same_result(
        &mut self,
        v: V,
        body: &hir::Expr,
        env: &usef_logic::enc::Env,
        span: Span,
    ) -> Sx {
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

/// Items, what they are, and the variable they range over (if any).
pub(super) type Listing = (Vec<Item>, ItemsKind, Option<(Sx, Sx)>);

/// `x` with the atom `at` replaced by `with`.
pub(super) fn replace_atom(x: &Sx, at: &Sx, with: &Sx) -> Sx {
    replace(x, at, with)
}

fn replace(x: &Sx, at: &Sx, with: &Sx) -> Sx {
    if x == at {
        return with.clone();
    }
    match x {
        Sx::A(_) => x.clone(),
        Sx::L(xs) => Sx::L(xs.iter().map(|y| replace(y, at, with)).collect()),
    }
}
