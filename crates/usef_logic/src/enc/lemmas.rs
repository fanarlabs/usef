//! Which trusted lemmas a query states, and how.
//!
//! A trusted lemma is a fact "for every" input of opaque functions. Stated
//! as a quantifier over strings, Z3 often can't find a model at all, so a
//! consistent contract comes back "couldn't decide". Two exact steps keep
//! most queries quantifier-free:
//!
//! - **Only lemmas that matter.** A lemma is stated when it shares an
//!   opaque function with the query, or with a lemma that is stated. The
//!   rest mention only functions nothing else constrains: the real
//!   implementations, which the trust says satisfy every lemma, give them
//!   values, so leaving them out changes no answer.
//! - **Instances instead of quantifiers.** A lemma is *local* when it
//!   speaks of one application `f(x, y)` of its bound variables and no
//!   other opaque term. When every stated lemma about `f` is local, and
//!   every `f(..)` in the query has ground arguments, each lemma is stated
//!   for exactly those arguments. That is complete as well as sound: the
//!   instances bring in no new `f(..)` terms, and at every other input the
//!   real `f` already satisfies the lemma, so a model of the instances
//!   extends to one of the quantifier.
//!
//! Anything else keeps the quantifier, as before.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use usef_hir::{DefId, DefKind, Expr, ExprKind, Program};

use super::Label;
use super::unbounded::subst;
use crate::sx::*;

/// A trusted lemma before it is stated: `forall vars. fact`.
#[derive(Clone, Debug)]
pub(crate) struct LemmaFact {
    pub label: Label,
    /// `(name sort)` pairs.
    pub binders: Vec<Sx>,
    pub fact: Sx,
}

impl LemmaFact {
    fn vars(&self) -> Vec<String> {
        self.binders
            .iter()
            .filter_map(|b| match b {
                Sx::L(xs) => match xs.first() {
                    Some(Sx::A(n)) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    fn quantified(&self) -> Sx {
        if self.binders.is_empty() {
            self.fact.clone()
        } else {
            app(
                "forall",
                vec![Sx::L(self.binders.clone()), self.fact.clone()],
            )
        }
    }
}

/// Each opaque application in `x`, with whether its arguments mention a
/// variable bound around it.
pub(crate) fn applications(
    x: &Sx,
    funs: &BTreeSet<String>,
    bound: &mut Vec<String>,
    out: &mut Vec<(Sx, bool)>,
) {
    let Sx::L(xs) = x else { return };
    match xs.first() {
        Some(Sx::A(q)) if matches!(q.as_str(), "forall" | "exists" | "lambda" | "let") => {
            let names: Vec<String> = match xs.get(1) {
                Some(Sx::L(bs)) => bs
                    .iter()
                    .filter_map(|b| match b {
                        Sx::L(p) => match p.first() {
                            Some(Sx::A(n)) => Some(n.clone()),
                            _ => None,
                        },
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            };
            // a let's values are outside its own names
            if q == "let"
                && let Some(Sx::L(bs)) = xs.get(1)
            {
                for b in bs {
                    applications(b, funs, bound, out);
                }
            }
            let n = bound.len();
            bound.extend(names);
            for y in &xs[2..] {
                applications(y, funs, bound, out);
            }
            bound.truncate(n);
        }
        Some(Sx::A(f)) if funs.contains(f) => {
            let open = xs[1..].iter().any(|arg| {
                bound
                    .iter()
                    .any(|b| super::unbounded::mentions(arg, &a(b.clone())))
            });
            out.push((x.clone(), open));
            for y in &xs[1..] {
                applications(y, funs, bound, out);
            }
        }
        _ => {
            for y in xs {
                applications(y, funs, bound, out);
            }
        }
    }
}

pub(crate) fn head(x: &Sx) -> Option<&str> {
    match x {
        Sx::L(xs) => match xs.first() {
            Some(Sx::A(f)) => Some(f),
            _ => None,
        },
        _ => None,
    }
}

/// A function's name as the lemmas compare it: `Text.split` for
/// `|Text.split|` and for a generic instance `|Text.split<Int>|`.
pub(crate) fn plain(f: &str) -> String {
    let f = f.trim_start_matches('|').trim_end_matches('|');
    f.split('<').next().unwrap_or(f).to_string()
}

/// The opaque functions an expression calls, also through the functions
/// with a body that it calls.
pub(crate) fn opaque_calls(
    p: &Program,
    e: &Expr,
    seen: &mut BTreeSet<DefId>,
    out: &mut BTreeSet<String>,
) {
    let go = |x: &Expr, seen: &mut BTreeSet<DefId>, out: &mut BTreeSet<String>| {
        opaque_calls(p, x, seen, out)
    };
    match &e.kind {
        ExprKind::Call { def, args, .. } => {
            if let DefKind::Fn(f) = &p.def(*def).kind {
                match &f.body {
                    None => {
                        out.insert(p.qualified_name(*def));
                    }
                    Some(b) => {
                        if seen.insert(*def) {
                            go(b, seen, out);
                        }
                    }
                }
            }
            for a in args {
                go(a, seen, out);
            }
        }
        ExprKind::Duration { count, .. } => go(count, seen, out),
        ExprKind::Unary { expr, .. } | ExprKind::Is { expr, .. } | ExprKind::Field { expr, .. } => {
            go(expr, seen, out)
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            go(lhs, seen, out);
            go(rhs, seen, out);
        }
        ExprKind::If { cond, then, els } => {
            go(cond, seen, out);
            go(then, seen, out);
            go(els, seen, out);
        }
        ExprKind::When { error, cond } => {
            go(error, seen, out);
            go(cond, seen, out);
        }
        ExprKind::Index { expr, key } => {
            go(expr, seen, out);
            go(key, seen, out);
        }
        ExprKind::Construct { args, .. } => {
            for a in args {
                go(a, seen, out);
            }
        }
        ExprKind::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                go(r, seen, out);
            }
            for a in args {
                go(a, seen, out);
            }
        }
        ExprKind::Lambda { body, .. } => go(body, seen, out),
        ExprKind::Eventually { cond, within } => {
            go(cond, seen, out);
            go(within, seen, out);
        }
        ExprKind::Int(_)
        | ExprKind::Decimal(_)
        | ExprKind::String(_)
        | ExprKind::Bool(_)
        | ExprKind::Null
        | ExprKind::Var(_)
        | ExprKind::It
        | ExprKind::State { .. }
        | ExprKind::Variant { .. }
        | ExprKind::Error => {}
    }
}

/// A trusted lemma that can't be stated exactly, and the opaque functions
/// it speaks of (plain names).
#[derive(Clone, Debug)]
pub(crate) struct LooseLemma {
    pub reason: String,
    pub funs: BTreeSet<String>,
}

/// What to assert for the lemmas, given the rest of the query, and which
/// loose lemmas the query would have needed.
pub(crate) fn state(
    lemmas: &[LemmaFact],
    loose: &[LooseLemma],
    query: &[&Sx],
    declared: &BTreeSet<String>,
) -> (Vec<(Label, Sx)>, Vec<String>) {
    // the opaque functions each lemma speaks of, and its applications
    let mut opaque = BTreeSet::new();
    let mut apps = Vec::new();
    for l in lemmas {
        let mut found = Vec::new();
        applications(&l.fact, declared, &mut l.vars(), &mut found);
        let mut seen: Vec<Sx> = Vec::new();
        for (t, _) in found {
            if !seen.contains(&t) {
                seen.push(t);
            }
        }
        for t in &seen {
            opaque.insert(head(t).unwrap_or_default().to_string());
        }
        apps.push(seen);
    }
    let fns = |i: usize| -> BTreeSet<String> {
        apps[i]
            .iter()
            .filter_map(|t| head(t).map(str::to_string))
            .collect()
    };

    // the query's own applications
    let mut used: Vec<(Sx, bool)> = Vec::new();
    for x in query {
        applications(x, &opaque, &mut Vec::new(), &mut used);
    }
    let mut relevant: BTreeSet<String> = used
        .iter()
        .filter_map(|(t, _)| head(t).map(str::to_string))
        .collect();
    let mut keep = vec![false; lemmas.len()];
    loop {
        let mut grew = false;
        for (i, k) in keep.iter_mut().enumerate() {
            let f = fns(i);
            // a lemma with no opaque term at all is stated as it is
            if !*k && (f.is_empty() || !f.is_disjoint(&relevant)) {
                *k = true;
                relevant.extend(f);
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }

    // a lemma's one application, when it is local
    let local = |i: usize| -> Option<&Sx> {
        let [t] = apps[i].as_slice() else { return None };
        let Sx::L(xs) = t else { return None };
        let mut args: Vec<String> = Vec::new();
        for arg in &xs[1..] {
            let Sx::A(n) = arg else { return None };
            args.push(n.clone());
        }
        let mut vars = lemmas[i].vars();
        let n = args.len();
        args.sort();
        args.dedup();
        vars.sort();
        (args.len() == n && args == vars).then_some(t)
    };
    let mut instantiable: BTreeSet<String> = relevant.clone();
    for (i, l) in keep.iter().enumerate() {
        if *l && local(i).is_none() {
            for f in fns(i) {
                instantiable.remove(&f);
            }
        }
    }
    let mut grounds: BTreeMap<String, Vec<Sx>> = BTreeMap::new();
    for (t, open) in &used {
        let f = head(t).unwrap_or_default().to_string();
        if *open {
            instantiable.remove(&f);
        } else {
            let g = grounds.entry(f).or_default();
            if !g.contains(t) {
                g.push(t.clone());
            }
        }
    }

    // a lemma left out only matters when the query constrains one of its
    // functions
    let plain_relevant: BTreeSet<String> = relevant.iter().map(|f| plain(f)).collect();
    let missing: Vec<String> = loose
        .iter()
        .filter(|l| l.funs.is_empty() || !l.funs.is_disjoint(&plain_relevant))
        .map(|l| l.reason.clone())
        .collect();

    let mut out = Vec::new();
    for (i, l) in lemmas.iter().enumerate() {
        if !keep[i] {
            continue;
        }
        let Some(t) = local(i) else {
            out.push((l.label.clone(), l.quantified()));
            continue;
        };
        let f = head(t).unwrap_or_default().to_string();
        if !instantiable.contains(&f) {
            out.push((l.label.clone(), l.quantified()));
            continue;
        }
        let Sx::L(params) = t else { continue };
        for g in grounds.get(&f).into_iter().flatten() {
            let Sx::L(args) = g else { continue };
            let map: HashMap<String, Sx> = params[1..]
                .iter()
                .zip(&args[1..])
                .filter_map(|(p, v)| match p {
                    Sx::A(n) => Some((n.clone(), v.clone())),
                    _ => None,
                })
                .collect();
            let fact = subst(&l.fact, &map);
            if fact != tru() {
                out.push((l.label.clone(), fact));
            }
        }
    }
    (out, missing)
}
