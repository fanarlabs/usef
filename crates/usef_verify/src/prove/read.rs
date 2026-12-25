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

use usef_hir::{self as hir, Ty};
use usef_logic::sx::{self, Sx, a, and, app, eq, implies, not, or};
use usef_span::Span;

use super::{Flow, Item, ItemsKind, Pass, PathResult, Run, V, Var, Verifier, line_of};
use crate::ir;

/// The `for` being run: which elements the body runs for (a condition on
/// the element it is at), and the variable the elements range over when
/// they are of any number.
#[derive(Clone, Debug)]
pub(super) struct Each {
    guard: Sx,
    bound: Option<(Sx, Sx)>,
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
    /// `for (const x of xs) { .. }` over a list or a set. The body reads
    /// other modules and sets entries of maps declared outside; it takes
    /// no branch and calls no action.
    ///
    /// Over listed elements the body runs once for each. Over elements of
    /// any number it runs once, for any one element: each read there is a
    /// moment of its own for each element, with the read module's states
    /// as that moment left them, and a map it sets
    /// then holds, at each key set, the value of some element that set
    /// it, and elsewhere what it held.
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
        let (cases, et) = match self.eval(iter, None, true) {
            V::T(x, t) => {
                let Some((items, kind, binder)) = self.items_of_term(x, &t) else {
                    self.fail(iter.span, "a `for` goes over a list or a set");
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
                (cases, et)
            }
            V::Undef => return Flow::Continue,
            _ => {
                self.fail(iter.span, "a `for` goes over a list or a set");
                return Flow::Continue;
            }
        };
        let (taken, acts) = (self.taken.len(), self.acts.len());
        let mark = self.vars.len();
        let outer = self.loop_mark.replace(mark);
        let line = self.line(span);
        self.show(
            span,
            format!("the loop at line {line} runs for each element"),
            None,
        );
        let mut ok = true;
        match cases {
            Cases::Listed(items) => {
                for (guard, elem) in items {
                    self.each = Some(Each {
                        guard: guard.clone(),
                        bound: None,
                    });
                    self.vars.push(Var {
                        name: name.to_string(),
                        val: V::T(elem, et.clone()),
                        mutable: false,
                    });
                    let from = self.goals.len();
                    let flow = self.block(body);
                    self.vars.truncate(mark);
                    for g in &mut self.goals[from..] {
                        g.1 = sx::implies(guard.clone(), g.1.clone());
                    }
                    ok &= matches!(flow, Flow::Continue);
                }
            }
            Cases::Bound {
                var,
                sort,
                guard,
                elem,
            } => {
                let scope = self.e.enter(var.clone(), sort.clone());
                self.each = Some(Each {
                    guard: guard.clone(),
                    bound: Some((var.clone(), sort.clone())),
                });
                self.vars.push(Var {
                    name: name.to_string(),
                    val: V::T(elem, et),
                    mutable: false,
                });
                let from = self.goals.len();
                let flow = self.block(body);
                self.vars.truncate(mark);
                ok &= matches!(flow, Flow::Continue);
                // what was learned at an element holds for every element
                // the loop runs for
                for i in scope..self.e.asserts.len() {
                    if !mentions(&self.e.asserts[i].1, &var) {
                        continue;
                    }
                    let own = self.e.bound_var("each");
                    let fact = sx::implies(guard.clone(), self.e.asserts[i].1.clone());
                    let fact = replace_atom(&fact, &var, &own);
                    self.e.asserts[i].1 = self.e.forall(&own, &sort, fact);
                }
                self.e.leave(scope);
                // and the loop's moments are past: what it read is as other
                // requests have left it since
                self.each = None;
                for m in std::mem::take(&mut self.loop_entered) {
                    self.enter(m, span);
                }
                self.close_goals(from, Some(&(var.clone(), sort.clone())), &guard);
                let fills = std::mem::take(&mut self.fills);
                let mut seen = Vec::new();
                for (i, k, new) in fills {
                    if seen.contains(&i) {
                        self.fail(
                            span,
                            "a `for` that sets one map twice is checked in a later version",
                        );
                        continue;
                    }
                    seen.push(i);
                    self.filled(i, &var, &sort, &guard, &k, &new, line);
                }
            }
        }
        self.loop_mark = outer;
        self.each = None;
        self.fills.clear();
        self.loop_entered.clear();
        if !ok || self.taken.len() != taken || self.acts.len() != acts {
            self.fail(
                span,
                "branches, calls to actions and returns in the body of a `for` are checked in a later version",
            );
        }
        Flow::Continue
    }

    /// The map in variable `i` after a `for` over elements of any number
    /// set `new` at `k` for each: at a key some element set, the value of
    /// one such element (which one isn't said, when two set the same
    /// key); anywhere else what it held.
    #[allow(clippy::too_many_arguments)]
    fn filled(&mut self, i: usize, var: &Sx, sort: &Sx, guard: &Sx, k: &Sx, new: &Sx, line: usize) {
        let V::T(cur, ty) = self.vars[i].val.clone() else {
            return;
        };
        let Ty::Map(kt, _) = self.e.base(&ty) else {
            return;
        };
        let msort = self.e.sort(&ty);
        let after = self.e.fresh_const(&format!("map@line{line}"), msort);
        let at = |m: &Sx, k: &Sx| app("select", vec![m.clone(), k.clone()]);
        if k == var {
            // each element is its own key
            let held = sx::ite(guard.clone(), new.clone(), at(&cur, var));
            let all = self.e.forall(var, sort, eq(at(&after, var), held));
            self.e.assume(None, all);
        } else {
            let ksort = self.e.sort(&kt);
            let j = self.e.bound_var("k");
            let scope = self.e.enter(j.clone(), ksort.clone());
            let from = self.e.fresh_const("setter", sort.clone());
            self.e.leave(scope);
            // the element that set key `j`, if one did
            let set_by = |t: &Sx, who: &Sx| replace_atom(t, var, who);
            let said = |key: &Sx, who: &Sx| {
                and(vec![
                    set_by(guard, who),
                    eq(set_by(k, who), key.clone()),
                    eq(at(&after, key), set_by(new, who)),
                ])
            };
            let kept = eq(at(&after, &j), at(&cur, &j));
            let any = self
                .e
                .forall(&j, &ksort, sx::or(vec![kept, said(&j, &from)]));
            self.e.assume(None, any);
            let who = replace_atom(&from, &j, k);
            let each = self
                .e
                .forall(var, sort, sx::implies(guard.clone(), said(k, &who)));
            self.e.assume(None, each);
        }
        self.show(
            Span::at(0),
            format!("after the loop at line {line}, `{}` is", self.vars[i].name),
            Some(after.clone()),
        );
        self.vars[i].val = V::T(after, ty);
    }

    /// `m.set(k, v)`, `m.get(k)` and `m.has(k)` on a map in a variable.
    /// A JavaScript map finds an object key by identity, so on a map
    /// whose keys are objects the methods are refused: `$.put`, `$.get`
    /// and `$.has` find a key by value, as the contract's maps do.
    pub(super) fn local_map(
        &mut self,
        i: usize,
        op: &str,
        args: &[ir::Expr],
        by_value: bool,
        span: Span,
    ) -> V {
        let V::T(cur, ty) = self.vars[i].val.clone() else {
            return V::Undef;
        };
        if !by_value
            && let Ty::Map(kt, _) = self.e.base(&ty)
            && !matches!(
                self.e.base(&kt),
                Ty::Int | Ty::Decimal | Ty::String | Ty::Bool | Ty::Id | Ty::Time | Ty::Duration
            )
        {
            let name = self.vars[i].name.clone();
            let write = if op == "set" {
                format!("$.put({name}, key, value)")
            } else {
                format!("$.{op}({name}, key)")
            };
            return self.fail(
                span,
                format!(
                    "`{name}.{op}` finds an object key by identity, not by value: write `{write}`"
                ),
            );
        }
        if op != "set" {
            let Some(k) = args.first() else {
                return self.fail(span, format!("`{op}` takes a key"));
            };
            if op == "get"
                && let Ty::Map(_, vt) = self.e.base(&ty)
                && matches!(self.e.base(&vt), Ty::Optional(_))
            {
                // `undefined` for a missing key isn't `null`
                return self.fail(
                    span,
                    "`.get` on a map whose values may be null: write `$.get(map, key)`",
                );
            }
            return self.map_read(cur, &ty, op, k);
        }
        let Ty::Map(kt, vt) = self.e.base(&ty) else {
            return V::Undef;
        };
        let [k, v] = args else {
            return self.fail(span, "`set` takes a key and a value");
        };
        let kv = self.eval(k, Some(&kt), true);
        let kx = self.term_of(kv, &kt, k.span, "the key");
        let vv = self.eval(v, Some(&vt), true);
        let vx = self.term_of(vv, &vt, v.span, "the value");
        let opt = Ty::Optional(vt.clone());
        let new = self.e.some(&opt, vx);
        let outside = self.loop_mark.is_none_or(|m| i < m);
        match self.each.clone() {
            Some(Each { bound: Some(_), .. }) if outside => {
                self.fills.push((i, kx, new));
            }
            each => {
                // for a listed element: only where the loop runs for it
                let new = match each {
                    Some(Each { guard, .. }) if outside => {
                        sx::ite(guard, new, app("select", vec![cur.clone(), kx.clone()]))
                    }
                    _ => new,
                };
                let line = self.line(span);
                self.fresh += 1;
                let name = format!("map@line{line}!{}", self.fresh);
                let m = self.put(&ty, &cur, &kx, &new, &name);
                self.vars[i].val = V::T(m, ty);
            }
        }
        V::Null
    }

    /// `get` or `has` of a map at a key.
    pub(super) fn map_read(&mut self, cur: Sx, ty: &Ty, op: &str, k: &ir::Expr) -> V {
        let Ty::Map(kt, vt) = self.e.base(ty) else {
            return V::Undef;
        };
        let kv = self.eval(k, Some(&kt), false);
        let kx = self.term_of(kv, &kt, k.span, "the key");
        let opt = Ty::Optional(vt.clone());
        let held = app("select", vec![cur, kx]);
        if op == "has" {
            return V::T(self.e.is_some(&opt, held), Ty::Bool);
        }
        if matches!(self.e.base(&vt), Ty::Optional(_)) {
            // a map whose values may be null: null for a key it doesn't
            // have, and for one whose value is null
            let has = self.e.is_some(&opt, held.clone());
            let val = self.e.val(&opt, held);
            let none = self.e.none(&vt);
            return V::T(sx::ite(has, val, none), *vt);
        }
        V::T(held, opt)
    }

    /// Whether a `for` over elements of any number is being run.
    pub(super) fn in_bound_for(&self) -> bool {
        matches!(&self.each, Some(Each { bound: Some(_), .. }))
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
    /// Listed elements with no keys: guard and element.
    Loose(Vec<(Sx, Sx)>),
    Bound {
        var: Sx,
        sort: Sx,
        guard: Sx,
        elem: Sx,
        /// Whether the variable is the element's own key, so that two
        /// such sides are compared key by key.
        keyed: bool,
    },
}

fn side(items: Vec<(Sx, Option<Sx>, Sx)>, binder: Option<(Sx, Sx)>) -> Option<Side> {
    match binder {
        Some((var, sort)) => {
            let [(guard, key, elem)] = <[_; 1]>::try_from(items).ok()?;
            Some(Side::Bound {
                keyed: key.as_ref() == Some(&var),
                var,
                sort,
                guard,
                elem,
            })
        }
        None if items.iter().all(|(_, k, _)| k.is_some()) => Some(Side::Listed(
            items
                .into_iter()
                .map(|(g, k, e)| (g, k.expect("a key"), e))
                .collect(),
        )),
        None => Some(Side::Loose(
            items.into_iter().map(|(g, _, e)| (g, e)).collect(),
        )),
    }
}

/// The same keys on both sides, with equal values there.
fn compare(r: &mut Run<'_, '_>, code: Side, def: Side) -> Sx {
    // listed elements, with or without keys
    let loose = |s: &Side| -> Option<Vec<(Sx, Sx)>> {
        match s {
            Side::Listed(l) => Some(l.iter().map(|(g, _, e)| (g.clone(), e.clone())).collect()),
            Side::Loose(l) => Some(l.clone()),
            Side::Bound { .. } => None,
        }
    };
    if (matches!(code, Side::Loose(_)) || matches!(def, Side::Loose(_)))
        && let (Some(c), Some(d)) = (loose(&code), loose(&def))
    {
        // the same values in any order: each value is there as often on
        // one side as on the other
        let times = |l: &[(Sx, Sx)], e: &Sx| -> Sx {
            let ones: Vec<Sx> = l
                .iter()
                .map(|(g, x)| {
                    sx::ite(
                        and(vec![g.clone(), eq(x.clone(), e.clone())]),
                        a("1"),
                        a("0"),
                    )
                })
                .collect();
            match ones.len() {
                0 => a("0"),
                1 => ones[0].clone(),
                _ => app("+", ones),
            }
        };
        return and(c
            .iter()
            .chain(d.iter())
            .map(|(g, e)| implies(g.clone(), eq(times(&c, e), times(&d, e))))
            .collect());
    }
    match (code, def) {
        (Side::Loose(_), _) | (_, Side::Loose(_)) => a("false"),
        (Side::Listed(c), Side::Listed(d)) => and(vec![covered(&c, &d), covered(&d, &c)]),
        (Side::Listed(l), b @ Side::Bound { .. }) | (b @ Side::Bound { .. }, Side::Listed(l)) => {
            let Side::Bound {
                var,
                sort,
                guard,
                elem,
                keyed,
            } = b
            else {
                unreachable!()
            };
            if !keyed {
                return a("false");
            }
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
                keyed: k1,
            },
            Side::Bound {
                var: v2,
                sort: s2,
                guard: g2,
                elem: e2,
                keyed: k2,
            },
        ) if !(k1 && k2 && sort == s2) => {
            // the two sides range over different things (rows of a table
            // and entries of a state, say): the same values in any order
            // when each side's values are all on the other side and
            // neither side has one value twice
            let inside = |r: &mut Run<'_, '_>, x: (&Sx, &Sx, &Sx, &Sx), y: (&Sx, &Sx, &Sx, &Sx)| {
                let (xv, xs, xg, xe) = x;
                let (yv, ys, yg, ye) = y;
                let there =
                    r.e.exists(yv, ys, and(vec![yg.clone(), eq(ye.clone(), xe.clone())]));
                r.e.forall(xv, xs, implies(xg.clone(), there))
            };
            let once = |r: &mut Run<'_, '_>, x: (&Sx, &Sx, &Sx, &Sx)| {
                let (xv, xs, xg, xe) = x;
                let other = r.e.bound_var("o");
                let (og, oe) = (replace(xg, xv, &other), replace(xe, xv, &other));
                let body = implies(
                    and(vec![xg.clone(), og, not(eq(xv.clone(), other.clone()))]),
                    not(eq(xe.clone(), oe)),
                );
                let inner = r.e.forall(&other, xs, body);
                r.e.forall(xv, xs, inner)
            };
            let c = (&var, &sort, &guard, &elem);
            let d = (&v2, &s2, &g2, &e2);
            and(vec![
                inside(r, c, d),
                inside(r, d, c),
                once(r, c),
                once(r, d),
            ])
        }
        (
            Side::Bound {
                var,
                sort,
                guard,
                elem,
                ..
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

/// Whether the atom `at` stands somewhere in `x`.
fn mentions(x: &Sx, at: &Sx) -> bool {
    x == at
        || match x {
            Sx::A(_) => false,
            Sx::L(xs) => xs.iter().any(|y| mentions(y, at)),
        }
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
