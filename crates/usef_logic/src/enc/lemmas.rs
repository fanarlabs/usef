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
    /// The lemma, when it is a plain one: a hint that only holds if the
    /// lemma itself is proven.
    pub hint: Option<DefId>,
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

    /// The lemma as a quantifier. `apps` are its opaque applications: one
    /// that names every bound variable, and whose function the lemma uses
    /// only there, tells the solver where the lemma applies (wherever that
    /// one term stands, such as a written value, before anything reads it
    /// back). Without such a term the solver chooses for itself.
    fn quantified(&self, apps: &[Sx]) -> Sx {
        if self.binders.is_empty() {
            return self.fact.clone();
        }
        let vars = self.vars();
        let covers = |t: &Sx| {
            vars.iter()
                .all(|v| super::unbounded::mentions(t, &a(v.clone())))
        };
        let alone = |t: &Sx| apps.iter().filter(|u| head(u) == head(t)).count() == 1;
        // a named text pattern is never where a lemma applies: the lemma
        // may say the same pattern of a text it builds, and would then
        // apply to that one too, without end
        let named = is_pattern;
        let fit: Vec<&Sx> = apps
            .iter()
            .filter(|t| !named(t) && covers(t) && alone(t))
            .collect();
        // the smallest ones: no other fitting term inside
        let patterns: Vec<Sx> = fit
            .iter()
            .filter(|t| !fit.iter().any(|u| u != *t && holds(t, u)))
            .map(|t| (*t).clone())
            .collect();
        // a variable the term names only as a present optional (`some v`)
        // is bound as the optional itself, so that the term is found
        // wherever any optional stands there
        let mut binders = self.binders.clone();
        let mut fact = self.fact.clone();
        let mut patterns = patterns;
        for b in &mut binders {
            let Sx::L(p) = b else { continue };
            let [Sx::A(v), Sx::A(sort)] = p.as_slice() else {
                continue;
            };
            let raw = sort.trim_matches('|');
            let some = app(unsym(&sym(&format!("some {raw}"))), vec![a(v.clone())]);
            if !patterns.iter().any(|t| holds(t, &some)) {
                continue;
            }
            let w = format!("{v}?");
            let w = unsym(&sym(&w));
            let whole = a(w.clone());
            let inner = app(unsym(&sym(&format!("val {raw}"))), vec![whole.clone()]);
            let lift = |x: &Sx| {
                let x = replace(x, &some, &whole);
                replace(&x, &a(v.clone()), &inner)
            };
            fact = implies(
                Sx::L(vec![
                    Sx::L(vec![a("_"), a("is"), sym(&format!("some {raw}"))]),
                    whole.clone(),
                ]),
                lift(&fact),
            );
            patterns = patterns.iter().map(lift).collect();
            *b = Sx::L(vec![whole.clone(), sym(&format!("Opt {raw}"))]);
        }
        let mut body = vec![fact];
        if patterns.is_empty() {
            // the solver chooses for itself, but not those
            let mut seen = Vec::new();
            for t in apps.iter().filter(|t| named(t)) {
                if !seen.contains(t) {
                    seen.push(t.clone());
                    body.push(a(":no-pattern"));
                    body.push(t.clone());
                }
            }
        }
        for t in patterns {
            body.push(a(":pattern"));
            body.push(Sx::L(vec![t]));
        }
        let body = if body.len() == 1 {
            body.remove(0)
        } else {
            app("!", body)
        };
        app("forall", vec![Sx::L(binders), body])
    }
}

/// Whether a term is a named text pattern said of some text.
fn is_pattern(t: &Sx) -> bool {
    matches!(head(t), Some(h) if h.starts_with("|matches!"))
}

fn unsym(x: &Sx) -> String {
    match x {
        Sx::A(s) => s.clone(),
        Sx::L(_) => String::new(),
    }
}

/// `x` with every `from` replaced by `to`.
fn replace(x: &Sx, from: &Sx, to: &Sx) -> Sx {
    if x == from {
        return to.clone();
    }
    match x {
        Sx::L(xs) => Sx::L(xs.iter().map(|y| replace(y, from, to)).collect()),
        Sx::A(_) => x.clone(),
    }
}

/// Whether the expression reads a state, itself or through the functions
/// it calls.
pub(crate) fn reads_state(p: &Program, e: &Expr, seen: &mut BTreeSet<DefId>) -> bool {
    let mut found = false;
    let mut calls: Vec<DefId> = Vec::new();
    e.visit(&mut |x: &Expr| match &x.kind {
        ExprKind::State { .. } => found = true,
        ExprKind::Call { def, .. } => calls.push(*def),
        _ => {}
    });
    if found {
        return true;
    }
    for def in calls {
        if seen.insert(def)
            && let DefKind::Fn(f) = &p.def(def).kind
            && let Some(b) = &f.body
            && reads_state(p, b, seen)
        {
            return true;
        }
    }
    false
}

/// The declared functions `x` names.
pub(crate) fn names(x: &Sx, declared: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match x {
        Sx::A(s) => {
            if declared.contains(s) {
                out.insert(s.clone());
            }
        }
        Sx::L(xs) => {
            for y in xs {
                names(y, declared, out);
            }
        }
    }
}

/// Whether `part` stands somewhere inside `x`.
fn holds(x: &Sx, part: &Sx) -> bool {
    x == part
        || match x {
            Sx::L(xs) => xs.iter().any(|y| holds(y, part)),
            Sx::A(_) => false,
        }
}

/// `fact` with every `(selector (constructor a b ..))` read off, for the
/// selectors in `sels` (selector name to its constructor and position).
pub(crate) fn read_fields(x: &Sx, sels: &HashMap<String, (String, usize)>) -> Sx {
    let Sx::L(xs) = x else { return x.clone() };
    let ys: Vec<Sx> = xs.iter().map(|y| read_fields(y, sels)).collect();
    if let [Sx::A(f), Sx::L(inner)] = ys.as_slice()
        && let Some((ctor, i)) = sels.get(f)
        && let Some(Sx::A(c)) = inner.first()
        && c == ctor
        && let Some(v) = inner.get(i + 1)
    {
        return v.clone();
    }
    Sx::L(ys)
}

/// Bound Bool variables the fact's own conditions pin (`b`, `(not b)`),
/// replaced by their value, and bound variables the fact doesn't mention,
/// dropped.
pub(crate) fn pin_binders(binders: Vec<Sx>, fact: Sx) -> (Vec<Sx>, Sx) {
    fn conditions(x: &Sx, out: &mut Vec<Sx>) {
        let Sx::L(xs) = x else { return };
        if let [Sx::A(op), p, q] = xs.as_slice()
            && op == "=>"
        {
            conjuncts(p, out);
            conditions(q, out);
        }
    }
    fn conjuncts(x: &Sx, out: &mut Vec<Sx>) {
        if let Sx::L(xs) = x
            && let Some(Sx::A(op)) = xs.first()
            && op == "and"
        {
            for y in &xs[1..] {
                conjuncts(y, out);
            }
        } else {
            out.push(x.clone());
        }
    }
    let mut conds = Vec::new();
    conditions(&fact, &mut conds);
    let mut map: HashMap<String, Sx> = HashMap::new();
    for b in &binders {
        let Sx::L(p) = b else { continue };
        let [Sx::A(n), Sx::A(sort)] = p.as_slice() else {
            continue;
        };
        if sort != "Bool" {
            continue;
        }
        if conds.contains(&a(n.clone())) {
            map.insert(n.clone(), tru());
        } else if conds.contains(&app("not", vec![a(n.clone())])) {
            map.insert(n.clone(), fls());
        }
    }
    let fact = if map.is_empty() {
        fact
    } else {
        subst(&fact, &map)
    };
    let binders = binders
        .into_iter()
        .filter(|b| match b {
            Sx::L(p) => match p.first() {
                Some(v @ Sx::A(_)) => super::unbounded::mentions(&fact, v),
                _ => true,
            },
            _ => true,
        })
        .collect();
    (binders, fact)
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

/// The lemma facts to assert (each with the lemma it came from, when it
/// has one), the loose lemmas the query would have needed, and the
/// lemmas used.
pub(crate) type Stated = (Vec<(Label, Sx, Option<DefId>)>, Vec<String>, Vec<DefId>);

/// What to assert for the lemmas, given the rest of the query, and which
/// loose lemmas the query would have needed.
pub(crate) fn state(
    lemmas: &[LemmaFact],
    loose: &[LooseLemma],
    query: &[&Sx],
    declared: &BTreeSet<String>,
) -> Stated {
    // the opaque functions each lemma speaks of, and its applications
    let mut opaque = BTreeSet::new();
    let mut apps = Vec::new();
    for l in lemmas {
        let mut found = Vec::new();
        applications(&l.fact, declared, &mut l.vars(), &mut found);
        let mut seen: Vec<Sx> = Vec::new();
        for (t, _) in found {
            // the name of a type's facts is a condition on the lemma's
            // inputs, not something the lemma speaks of
            if head(&t).is_some_and(|h| h.starts_with("|fits!")) {
                continue;
            }
            if !seen.contains(&t) {
                seen.push(t);
            }
        }
        // nor is a named text pattern: it is a condition too, and one
        // that many unrelated lemmas share
        for t in seen.iter().filter(|t| !is_pattern(t)) {
            opaque.insert(head(t).unwrap_or_default().to_string());
        }
        apps.push(seen);
    }
    let fns = |i: usize| -> BTreeSet<String> {
        apps[i]
            .iter()
            .filter(|t| !is_pattern(t))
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
            out.push((l.label.clone(), l.quantified(&apps[i]), l.hint));
            continue;
        };
        let f = head(t).unwrap_or_default().to_string();
        if !instantiable.contains(&f) {
            out.push((l.label.clone(), l.quantified(&apps[i]), l.hint));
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
                out.push((l.label.clone(), fact, l.hint));
            }
        }
    }
    let mut hints: Vec<DefId> = Vec::new();
    for (i, l) in lemmas.iter().enumerate() {
        if keep[i]
            && let Some(d) = l.hint
            && !hints.contains(&d)
        {
            hints.push(d);
        }
    }
    (out, missing, hints)
}

/// Where each hole (a placeholder variable) stands as a whole argument of
/// a function: the function and the argument's position.
pub(crate) fn argument_places(
    x: &Sx,
    holes: &[(Sx, usef_hir::Ty)],
    out: &mut [Vec<(String, usize)>],
) {
    let Sx::L(xs) = x else { return };
    if let Some(Sx::A(f)) = xs.first() {
        for (i, arg) in xs[1..].iter().enumerate() {
            if let Some(k) = holes.iter().position(|(h, _)| h == arg)
                && !out[k].contains(&(f.clone(), i))
            {
                out[k].push((f.clone(), i));
            }
        }
    }
    for y in xs {
        argument_places(y, holes, out);
    }
}

/// The arguments at those places in `x` that mention no variable bound
/// around them.
pub(crate) fn ground_arguments(
    x: &Sx,
    places: &[(String, usize)],
    bound: &mut Vec<String>,
    out: &mut Vec<Sx>,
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
            if q == "let"
                && let Some(Sx::L(bs)) = xs.get(1)
            {
                for b in bs {
                    ground_arguments(b, places, bound, out);
                }
            }
            let n = bound.len();
            bound.extend(names);
            for y in &xs[2..] {
                ground_arguments(y, places, bound, out);
            }
            bound.truncate(n);
        }
        Some(Sx::A(f)) => {
            for (g, i) in places {
                if g == f
                    && let Some(arg) = xs.get(i + 1)
                    && !bound
                        .iter()
                        .any(|b| super::unbounded::mentions(arg, &a(b.clone())))
                    && !out.contains(arg)
                {
                    out.push(arg.clone());
                }
            }
            for y in &xs[1..] {
                ground_arguments(y, places, bound, out);
            }
        }
        _ => {
            for y in xs {
                ground_arguments(y, places, bound, out);
            }
        }
    }
}
