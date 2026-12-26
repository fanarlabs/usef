//! A solver script with its "for every" facts stated value by value.
//!
//! A fact `forall x. P(f(x))` keeps a solver from ever answering "here is
//! an example": it would have to show the fact for every `x` there is.
//! This module rewrites a script so that each such fact is stated once
//! for every value in the script it applies to (every `f(t)` written
//! there), until that brings nothing new. Where the fact names a place it
//! applies (`:pattern`), that place is used; otherwise every application
//! of a declared function that names all the fact's variables is.
//!
//! The result says less than the script it came from, never more: each
//! instance follows from its fact. So "no example" for it is "no example"
//! for the original, and an example for it is a candidate that the caller
//! checks against the original facts.

use std::collections::{HashMap, HashSet};

use crate::sx::{self, Sx};

/// The most instances worth stating; past it the script is left alone.
const MOST: usize = 4000;
/// How often new instances are searched for more.
const ROUNDS: usize = 4;

struct Lemma {
    vars: Vec<String>,
    body: Sx,
    /// Terms that must all be found, with one choice of values.
    pattern: Vec<Sx>,
}

/// The parts of a script, when all its "for every" facts stand alone at
/// the top.
#[derive(Debug)]
pub struct Ground {
    /// The script with instances in place of the facts, up to and
    /// without its first `(check-sat)`.
    pub before_check: String,
    /// Its declared constants, with their sorts.
    pub consts: Vec<(String, Sx)>,
    pub instances: usize,
}

/// `script` with instances for its quantified facts. `None` when a fact
/// can't be stated that way: a quantifier inside another formula, a fact
/// with no place to apply, or too many instances.
pub fn ground(script: &str) -> Option<Ground> {
    // comments stand on lines of their own
    let script: String = script
        .lines()
        .filter(|l| !l.trim_start().starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n");
    let Sx::L(forms) = sx::parse(&format!("({script}\n)"))? else {
        return None;
    };
    let mut funs = HashSet::new();
    let mut consts = Vec::new();
    for f in &forms {
        if let Sx::L(xs) = f
            && let [Sx::A(h), Sx::A(name), rest @ ..] = xs.as_slice()
        {
            match (h.as_str(), rest) {
                ("declare-fun", [Sx::L(params), sort]) if params.is_empty() => {
                    consts.push((name.clone(), sort.clone()));
                }
                ("declare-fun", _) => {
                    funs.insert(name.clone());
                }
                ("declare-const", [sort]) => consts.push((name.clone(), sort.clone())),
                _ => {}
            }
        }
    }
    let const_names: HashSet<&str> = consts.iter().map(|(n, _)| n.as_str()).collect();
    let mut lemmas = Vec::new();
    let mut rest = Vec::new();
    for f in forms {
        if head(&f) == Some("check-sat") {
            break;
        }
        if matches!(
            head(&f),
            Some("get-unsat-core" | "get-value" | "echo" | "get-model")
        ) {
            continue;
        }
        if let Some((binders, body)) = top_forall(&f) {
            let vars: Vec<String> = binders
                .iter()
                .filter_map(|b| match b {
                    Sx::L(p) => match p.first() {
                        Some(Sx::A(n)) => Some(n.clone()),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            let (fact, patterns) = split_patterns(body);
            if binds(&fact) {
                return None;
            }
            let patterns = if patterns.is_empty() {
                auto_patterns(&fact, &vars, &funs)
            } else {
                patterns
            };
            if patterns.is_empty() {
                return None;
            }
            for pattern in patterns {
                lemmas.push(Lemma {
                    vars: vars.clone(),
                    body: fact.clone(),
                    pattern,
                });
            }
            continue;
        }
        if head(&f) == Some("assert") && binds(&f) {
            return None;
        }
        rest.push(f);
    }

    // every term written in the script, by its head
    let mut pool: HashMap<String, Vec<Sx>> = HashMap::new();
    let mut seen: HashSet<Sx> = HashSet::new();
    let mut fresh = Vec::new();
    for f in &rest {
        if head(f) == Some("assert") {
            subterms(f, &mut seen, &mut fresh);
        }
    }
    let mut instances: Vec<Sx> = Vec::new();
    let mut stated: HashSet<Sx> = HashSet::new();
    for _ in 0..ROUNDS {
        if fresh.is_empty() {
            break;
        }
        for t in fresh.drain(..) {
            if let Some(h) = head(&t) {
                pool.entry(h.to_string()).or_default().push(t);
            }
        }
        let mut new = Vec::new();
        for l in &lemmas {
            let mut found = Vec::new();
            matches(
                &l.pattern,
                0,
                &pool,
                &l.vars,
                &const_names,
                &mut Binding::default(),
                &mut found,
            );
            for b in found {
                if b.values.len() < l.vars.len() {
                    continue;
                }
                let inst = subst(&l.body, &b.values);
                if stated.insert(inst.clone()) {
                    new.push(inst);
                }
                if stated.len() > MOST {
                    return None;
                }
            }
        }
        for i in &new {
            subterms(i, &mut seen, &mut fresh);
        }
        instances.extend(new);
    }
    let mut out = String::new();
    for f in &rest {
        // cores are of no use to an example
        if let Sx::L(xs) = f
            && head(f) == Some("set-option")
            && xs.get(1) == Some(&sx::a(":produce-unsat-cores"))
        {
            continue;
        }
        out.push_str(&f.to_string());
        out.push('\n');
    }
    for i in &instances {
        out.push_str(&format!("(assert {i})\n"));
    }
    Some(Ground {
        before_check: out,
        consts,
        instances: instances.len(),
    })
}

fn head(x: &Sx) -> Option<&str> {
    match x {
        Sx::L(xs) => match xs.first() {
            Some(Sx::A(h)) => Some(h.as_str()),
            _ => None,
        },
        Sx::A(_) => None,
    }
}

/// `(assert (forall binders body))`, named or not.
fn top_forall(f: &Sx) -> Option<(&[Sx], &Sx)> {
    let Sx::L(xs) = f else { return None };
    let [Sx::A(h), x] = xs.as_slice() else {
        return None;
    };
    if h != "assert" {
        return None;
    }
    let x = match x {
        Sx::L(n) if head(x) == Some("!") && n.len() >= 2 => &n[1],
        _ => x,
    };
    match x {
        Sx::L(q) if head(x) == Some("forall") && q.len() == 3 => match &q[1] {
            Sx::L(binders) => Some((binders.as_slice(), &q[2])),
            _ => None,
        },
        _ => None,
    }
}

/// A quantifier's body and the places it says it applies.
fn split_patterns(body: &Sx) -> (Sx, Vec<Vec<Sx>>) {
    let Sx::L(xs) = body else {
        return (body.clone(), Vec::new());
    };
    if head(body) != Some("!") || xs.len() < 2 {
        return (body.clone(), Vec::new());
    }
    let mut patterns = Vec::new();
    let mut i = 2;
    while i + 1 < xs.len() {
        if xs[i] == sx::a(":pattern")
            && let Sx::L(p) = &xs[i + 1]
        {
            patterns.push(p.clone());
        }
        i += 2;
    }
    (xs[1].clone(), patterns)
}

/// Whether a formula binds names of its own.
fn binds(x: &Sx) -> bool {
    match x {
        Sx::A(_) => false,
        Sx::L(xs) => {
            matches!(head(x), Some("forall" | "exists" | "lambda" | "let")) || xs.iter().any(binds)
        }
    }
}

/// Applications of declared functions that name every variable.
fn auto_patterns(fact: &Sx, vars: &[String], funs: &HashSet<String>) -> Vec<Vec<Sx>> {
    fn names(t: &Sx, vars: &[String], out: &mut HashSet<String>) {
        match t {
            Sx::A(s) => {
                if vars.contains(s) {
                    out.insert(s.clone());
                }
            }
            Sx::L(xs) => xs.iter().for_each(|x| names(x, vars, out)),
        }
    }
    let mut all = Vec::new();
    let mut seen = HashSet::new();
    subterms(fact, &mut seen, &mut all);
    all.into_iter()
        .filter(|t| head(t).is_some_and(|h| funs.contains(h)))
        .filter(|t| {
            let mut n = HashSet::new();
            names(t, vars, &mut n);
            n.len() == vars.len()
        })
        .map(|t| vec![t])
        .collect()
}

/// Every compound term in `x`, outermost first, that `seen` lacks.
fn subterms(x: &Sx, seen: &mut HashSet<Sx>, out: &mut Vec<Sx>) {
    if let Sx::L(xs) = x {
        if !seen.insert(x.clone()) {
            return;
        }
        out.push(x.clone());
        for y in xs {
            subterms(y, seen, out);
        }
    }
}

#[derive(Clone, Default)]
struct Binding {
    values: HashMap<String, Sx>,
}

fn matches(
    pattern: &[Sx],
    i: usize,
    pool: &HashMap<String, Vec<Sx>>,
    vars: &[String],
    consts: &HashSet<&str>,
    b: &mut Binding,
    out: &mut Vec<Binding>,
) {
    let Some(p) = pattern.get(i) else {
        out.push(b.clone());
        return;
    };
    let Some(terms) = head(p).and_then(|h| pool.get(h)) else {
        return;
    };
    for t in terms {
        let mut b2 = b.clone();
        if fits(p, t, vars, consts, &mut b2) {
            matches(pattern, i + 1, pool, vars, consts, &mut b2, out);
        }
    }
}

fn fits(p: &Sx, t: &Sx, vars: &[String], consts: &HashSet<&str>, b: &mut Binding) -> bool {
    match p {
        Sx::A(name) => {
            if vars.contains(name) {
                return match b.values.get(name) {
                    Some(v) => v == t,
                    None => {
                        b.values.insert(name.clone(), t.clone());
                        true
                    }
                };
            }
            if p == t {
                return true;
            }
            // a written-out part of the pattern against a term that may
            // turn out equal to it: the fact is stated for the written
            // part, which is true whether or not the two are equal
            match t {
                Sx::L(_) => true,
                Sx::A(s) => consts.contains(s.as_str()),
            }
        }
        Sx::L(ps) => match t {
            Sx::L(ts) if ps.len() == ts.len() => {
                // the function itself is never a variable
                ps[0] == ts[0]
                    && ps[1..]
                        .iter()
                        .zip(&ts[1..])
                        .all(|(p, t)| fits(p, t, vars, consts, b))
            }
            _ => false,
        },
    }
}

fn subst(x: &Sx, values: &HashMap<String, Sx>) -> Sx {
    match x {
        Sx::A(s) => values.get(s).cloned().unwrap_or_else(|| x.clone()),
        Sx::L(xs) => Sx::L(xs.iter().map(|y| subst(y, values)).collect()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_fact_is_stated_for_each_value_it_applies_to() {
        let g = ground(
            "(declare-fun f (Int) Int)\n(declare-const a Int)\n\
             (assert (! (forall ((x Int)) (! (> (f x) x) :pattern ((f x)))) :named l))\n\
             (assert (= (f a) (f 3)))\n(check-sat)\n(get-value (a))\n",
        )
        .expect("grounds");
        assert_eq!(g.instances, 2);
        assert!(g.before_check.contains("(assert (> (f a) a))"));
        assert!(g.before_check.contains("(assert (> (f 3) 3))"));
        assert!(!g.before_check.contains("forall"));
        assert!(!g.before_check.contains("check-sat"));
        assert_eq!(g.consts.len(), 1);
    }

    #[test]
    fn instances_bring_more_instances() {
        let g = ground(
            "(declare-fun f (Int) Int)\n(declare-fun g (Int) Int)\n(declare-const a Int)\n\
             (assert (forall ((x Int)) (! (= (f x) (g x)) :pattern ((f x)))))\n\
             (assert (forall ((x Int)) (! (> (g x) 0) :pattern ((g x)))))\n\
             (assert (< (f a) 0))\n(check-sat)\n",
        )
        .expect("grounds");
        assert!(g.before_check.contains("(assert (> (g a) 0))"));
    }

    #[test]
    fn a_written_out_part_meets_a_term_that_may_equal_it() {
        let g = ground(
            "(declare-fun f (Int Bool) Int)\n(declare-const a Int)\n(declare-const b Bool)\n\
             (assert (forall ((x Int)) (! (> (f x true) 0) :pattern ((f x true)))))\n\
             (assert (< (f a b) 0))\n(assert (< (f a false) 0))\n(check-sat)\n",
        )
        .expect("grounds");
        assert_eq!(g.instances, 1);
        assert!(g.before_check.contains("(assert (> (f a true) 0))"));
    }

    #[test]
    fn a_fact_with_no_place_to_apply_is_not_dropped() {
        assert!(
            ground("(declare-const a Int)\n(assert (forall ((x Int)) (> x a)))\n(check-sat)\n")
                .is_none()
        );
        assert!(
            ground(
                "(declare-const a Int)\n(assert (or (> a 0) (forall ((x Int)) (> x a))))\n(check-sat)\n"
            )
            .is_none()
        );
    }
}
