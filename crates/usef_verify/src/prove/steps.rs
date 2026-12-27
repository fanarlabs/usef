//! Calls into other modules, and what they mean for this module's own
//! states. One rule covers every module.
//!
//! A call that reads or changes another module's state is a step: other
//! requests may have run since the last one, so the called module's
//! states are new there (only their types and its rules are known).
//!
//! A state of this module that a store line keeps in a place of the
//! called module (`store P = E`) is new there too, and the store line
//! says what it is: the place holds exactly `E` of the state.
//!
//! An action of that module changes the place. Whether this module's
//! state changed with it is decided when the path ends:
//!
//! - On a path that returns a result, the contract is checked at the last
//!   such action. The state after it is the state before, changed where
//!   the contract's `then` lines say (`after.s[k] == x`, `k !in after.s`,
//!   `after.s[k].f == x`), and a goal says that the place now holds
//!   exactly `E` of that state. Every earlier action must have left the
//!   place as it was.
//! - On a path that returns an error or tries again, every action must
//!   have left the place as it was.
//! - On a path that stops, the last action left the place as it was, or
//!   did what it does on a path that returns: its promises hold for the
//!   result a returning path saw there.

use std::collections::HashMap;

use usef_hir::{self as hir, DefId, DefKind, ModuleId, StateView, Ty, TypeBody};
use usef_logic::enc::Env;
use usef_logic::sx::{Sx, and, app, eq, not, or};
use usef_span::Span;

use super::{Flow, Run, Show, V, Var};
use crate::ir::{self, ExprKind};

/// A call to another module's action, as the path made it.
pub(super) struct Act {
    pub def: DefId,
    pub span: Span,
    /// The called module's states before and after the call.
    pub before: Vec<(DefId, Sx)>,
    pub after: Vec<(DefId, Sx)>,
    /// This module's stored states at the call.
    pub own: HashMap<DefId, Sx>,
    /// The callee's parameters, bound to the call's arguments.
    pub env: Env,
    /// What it gave, on a path where it didn't fail.
    pub result: Option<(Sx, Ty)>,
    /// The decisions taken before the call, and how many path
    /// conditions there were.
    pub taken: Vec<bool>,
    pub conds: usize,
}

/// A path that returns a result saw this result at its last action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Sibling {
    pub span: Span,
    pub taken: Vec<bool>,
    pub variant: String,
}

pub(super) fn module_states(p: &hir::Program, m: ModuleId) -> Vec<DefId> {
    (0..p.module(m).defs.len())
        .map(|i| DefId {
            module: m,
            index: i as u32,
        })
        .filter(|d| matches!(p.def(*d).kind, DefKind::State(_)))
        .collect()
}

/// The store lines of a module.
pub(super) fn store_lines(p: &hir::Program, m: ModuleId) -> Vec<DefId> {
    (0..p.module(m).defs.len())
        .map(|i| DefId {
            module: m,
            index: i as u32,
        })
        .filter(|d| matches!(p.def(*d).kind, DefKind::Store(_)))
        .collect()
}

fn store(p: &hir::Program, d: DefId) -> &hir::StoreDef {
    match &p.def(d).kind {
        DefKind::Store(s) => s,
        _ => unreachable!("a store line"),
    }
}

impl<'a> Run<'_, 'a> {
    /// The store lines whose place belongs to module `m`.
    pub(super) fn lines_in(&self, m: ModuleId) -> Vec<DefId> {
        let p = self.v.p;
        self.lines
            .iter()
            .copied()
            .filter(|l| store(p, *l).provider == m)
            .collect()
    }

    /// A step into module `m`: its states as other requests left them,
    /// and with them this module's states that are kept there.
    pub(super) fn enter(&mut self, m: ModuleId, span: Span) -> Vec<(DefId, Sx)> {
        let p = self.v.p;
        let line = self.line(span);
        let hint = format!("line{line}");
        let mut now = Vec::new();
        // inside a `for` over elements of any number: a moment for each
        // element, so each state there is one for each element
        let each = self.in_bound_for();
        if each && !self.loop_entered.contains(&m) {
            self.loop_entered.push(m);
        }
        for s in module_states(p, m) {
            let t = self.state_now(s, &hint, each);
            self.e.set_state(s, StateView::Before, t.clone());
            now.push((s, t));
        }
        self.e.assume_rules(m, &format!("at line {line}"));
        let lines = self.lines_in(m);
        if lines.is_empty() {
            return now;
        }
        let own = self.v.def.module;
        for l in &lines {
            let st = store(p, *l).state;
            let t = self.state_now(st, &hint, each);
            self.e.set_state(st, StateView::Before, t.clone());
            self.stores.insert(st, t.clone());
            let entries: Vec<(Sx, Sx, Sx)> = self
                .e
                .entries_of(&t)
                .unwrap_or_default()
                .into_iter()
                .map(|(p, k, v)| (p, k, v.unwrap_or(usef_logic::sx::a("true"))))
                .collect();
            self.shows.push(Show {
                line,
                text: format!("`{}` as other requests left it", p.def(st).name),
                term: if entries.is_empty() { Some(t) } else { None },
                entries,
            });
        }
        self.e.assume_rules(own, &format!("at line {line}"));
        let env = Env::new(own, StateView::Before);
        for l in &lines {
            let s = store(p, *l);
            let place = self.e.ex(&s.place, &env);
            let value = self.e.ex(&s.value, &env);
            let label = self.e.label(
                *l,
                format!(
                    "the store line of `{}`: its place holds exactly that value (line {line})",
                    p.def(s.state).name
                ),
            );
            self.e.assume(Some(label), eq(place, value));
        }
        self.stepped = true;
        now
    }

    /// A state as some moment left it: a new value of its type, or one
    /// for each element of the `for` being run.
    fn state_now(&mut self, s: DefId, hint: &str, each: bool) -> Sx {
        if !each {
            return self.e.fresh_state(s, hint);
        }
        let p = self.v.p;
        let ty = match &p.def(s).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => Ty::Error,
        };
        let sort = self.e.sort(&ty);
        let t = self
            .e
            .fresh_const(&format!("{}@{hint}", p.qualified_name(s)), sort);
        let env = Env::new(s.module, StateView::Before);
        let inv = self.e.inv(&ty, t.clone(), &env);
        let label = self
            .e
            .label(s, format!("the type of `{}` ({hint})", p.def(s).name));
        self.e.assume(Some(label), inv);
        t
    }

    /// Read `f` with module `m`'s states as given, then put back what was
    /// there.
    fn with_states<T>(
        &mut self,
        states: &[(DefId, Sx)],
        view: StateView,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let held: Vec<(DefId, Option<Sx>)> = states
            .iter()
            .map(|(s, t)| (*s, self.e.swap_state(*s, view, Some(t.clone()))))
            .collect();
        let r = f(self);
        for (s, t) in held {
            self.e.swap_state(s, view, t);
        }
        r
    }

    /// The action at `i` left every place of this module as it was.
    fn unchanged(&mut self, i: usize) -> Sx {
        let p = self.v.p;
        let m = self.acts[i].def.module;
        let own = self.v.def.module;
        let env = Env::new(own, StateView::Before);
        let (before, after) = (self.acts[i].before.clone(), self.acts[i].after.clone());
        let mut same = Vec::new();
        for l in self.lines_in(m) {
            let s = store(p, l);
            let was = self.with_states(&before, StateView::Before, |r| r.e.ex(&s.place, &env));
            let is = self.with_states(&after, StateView::Before, |r| r.e.ex(&s.place, &env));
            same.push(eq(is, was));
        }
        and(same)
    }

    /// Whether the action at `i` matters to this module's states.
    fn keeps_here(&self, i: usize) -> bool {
        !self.lines_in(self.acts[i].def.module).is_empty()
    }

    /// Goals: each of these actions left this module's places as they
    /// were.
    pub(super) fn unchanged_goals(&mut self, which: impl Iterator<Item = usize>) {
        for i in which {
            if !self.keeps_here(i) {
                continue;
            }
            let x = self.unchanged(i);
            let callee = self.v.p.qualified_name(self.acts[i].def);
            let line = self.line(self.acts[i].span);
            self.goal(
                format!("`{callee}` at line {line} leaves what this module stores as it was (the action changes its state only where it returns its result)"),
                x,
            );
        }
    }

    /// The last action that matters to this module's states.
    pub(super) fn last_act(&self) -> Option<usize> {
        (0..self.acts.len()).rev().find(|&i| self.keeps_here(i))
    }

    /// The contract is read at the action at `i`: this module's states
    /// before are what they were there.
    pub(super) fn settle(&mut self, i: usize) {
        let own: Vec<(DefId, Sx)> = self.acts[i]
            .own
            .iter()
            .map(|(s, t)| (*s, t.clone()))
            .collect();
        for (s, t) in own {
            self.e.set_state(s, StateView::Before, t.clone());
            self.stores.insert(s, t);
        }
        for (s, t) in self.acts[i].before.clone() {
            self.e.set_state(s, StateView::Before, t);
        }
    }

    /// The module's rules hold for its states after an action of its.
    pub(super) fn rules_after(&mut self, m: ModuleId, after: &[(DefId, Sx)], line: usize) {
        self.with_states(after, StateView::Before, |r| {
            r.e.assume_rules(m, &format!("after the call at line {line}"));
        });
    }

    /// A state with one entry changed.
    pub(super) fn updated(&mut self, s: DefId, cur: &Sx, k: &Sx, new: &Sx, hint: &str) -> Sx {
        let ty = match &self.v.p.def(s).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => Ty::Error,
        };
        let sname = self.v.p.def(s).name.clone();
        self.put(&ty, cur, k, new, &format!("{sname}@{hint}"))
    }

    /// A map with one entry changed (`new` is an option: none takes the
    /// entry away), as a named map whose entries can be listed.
    pub(super) fn put(&mut self, ty: &Ty, cur: &Sx, k: &Sx, new: &Sx, name: &str) -> Sx {
        let Ty::Map(_, vt) = self.e.base(ty) else {
            return cur.clone();
        };
        let opt = Ty::Optional(vt);
        let after = app("store", vec![cur.clone(), k.clone(), new.clone()]);
        let sort = self.e.sort(ty);
        let named = self.e.fresh_const(name, sort.clone());
        self.e.assume(None, eq(named.clone(), after));
        if self.e.unbounded {
            self.e
                .register_store(named.clone(), cur.clone(), k.clone(), sort);
        }
        let old = self.e.entries_of(cur).unwrap_or_default();
        let mut entries: Vec<(Sx, Sx, Option<Sx>)> = old
            .into_iter()
            .map(|(present, key, val)| {
                (
                    and(vec![present, not(eq(key.clone(), k.clone()))]),
                    key,
                    val,
                )
            })
            .collect();
        let has = self.e.is_some(&opt, new.clone());
        let v = self.e.val(&opt, new.clone());
        entries.push((has, k.clone(), Some(v)));
        self.e.register_entries(named.clone(), entries);
        named
    }

    /// The states after the action at `i`, on a path that returns a
    /// result: the states before, changed where the contract's `then`
    /// lines say. Goals say that each place then holds exactly what its
    /// store line says of them.
    pub(super) fn witness(&mut self, act: &hir::ActionDef, i: usize, aenv: &Env) {
        let p = self.v.p;
        let own = self.v.def.module;
        let m = self.acts[i].def.module;
        let lines = self.lines_in(m);
        let kept: Vec<DefId> = lines.iter().map(|l| store(p, *l).state).collect();
        let line = self.line(self.acts[i].span);
        let mut env = aenv.clone();
        env.view = StateView::After;
        // read `after` as built so far
        let held: Vec<(DefId, Option<Sx>)> = kept
            .iter()
            .map(|s| {
                let now = self.stores[s].clone();
                (*s, self.e.swap_state(*s, StateView::After, Some(now)))
            })
            .collect();
        for t in act.then.iter().flatten() {
            let (target, value) = match &t.kind {
                hir::ExprKind::Binary {
                    op: hir::BinaryOp::Eq,
                    lhs,
                    rhs,
                } => {
                    if let Some(loc) = after_place(lhs) {
                        (loc, Some(&**rhs))
                    } else if let Some(loc) = after_place(rhs) {
                        (loc, Some(&**lhs))
                    } else {
                        continue;
                    }
                }
                hir::ExprKind::Binary {
                    op: hir::BinaryOp::NotIn,
                    lhs,
                    rhs,
                } => match &rhs.kind {
                    hir::ExprKind::State {
                        def,
                        view: StateView::After,
                    } => ((*def, vec![Part::Key(lhs)]), None),
                    _ => continue,
                },
                _ => continue,
            };
            let (s, parts) = target;
            if !kept.contains(&s) {
                continue;
            }
            let ty = match &p.def(s).kind {
                DefKind::State(d) => d.ty.clone(),
                _ => continue,
            };
            let cur = self.stores[&s].clone();
            let new = match (parts.as_slice(), self.e.base(&ty)) {
                ([], _) => {
                    let Some(v) = value else { continue };
                    self.whole.push(s);
                    self.e.ex_as(v, &ty, &env)
                }
                ([Part::Key(k)], Ty::Map(kt, vt)) => {
                    let opt = Ty::Optional(vt.clone());
                    let k = self.e.ex_as(k, &kt, &env);
                    let new = match value {
                        Some(v) => self.e.ex_as(v, &opt, &env),
                        None => self.e.none(&opt),
                    };
                    self.written.push((s, k.clone(), new.clone()));
                    self.updated(s, &cur, &k, &new, &format!("line{line}"))
                }
                ([Part::Key(k), Part::Field(f)], Ty::Map(kt, vt)) => {
                    let Some(v) = value else { continue };
                    let opt = Ty::Optional(vt.clone());
                    let k = self.e.ex_as(k, &kt, &env);
                    let old = app("select", vec![cur.clone(), k.clone()]);
                    let oldv = self.e.val(&opt, old);
                    let Some(rec) = self.with_field(&vt, oldv, f, v, &env) else {
                        continue;
                    };
                    let new = self.e.some(&opt, rec);
                    self.written.retain(|(s2, k2, _)| !(*s2 == s && *k2 == k));
                    self.written.push((s, k.clone(), new.clone()));
                    self.updated(s, &cur, &k, &new, &format!("line{line}"))
                }
                _ => continue,
            };
            self.stores.insert(s, new.clone());
            self.e.set_state(s, StateView::After, new);
        }
        for (s, t) in held {
            self.e.swap_state(s, StateView::After, t);
        }
        // each place now holds what its store line says of that state
        let benv = Env::new(own, StateView::Before);
        let after = self.acts[i].after.clone();
        let now: Vec<(DefId, Sx)> = kept.iter().map(|s| (*s, self.stores[s].clone())).collect();
        let callee = p.qualified_name(self.acts[i].def);
        for l in lines {
            let s = store(p, l);
            let x = self.with_states(&after, StateView::Before, |r| {
                r.with_states(&now, StateView::Before, |r| {
                    let place = r.e.ex(&s.place, &benv);
                    let value = r.e.ex(&s.value, &benv);
                    eq(place, value)
                })
            });
            self.goal(
                format!(
                    "after `{callee}` at line {line}, the place of `{}` holds exactly what its store line says of the state the contract promises",
                    p.def(s.state).name
                ),
                x,
            );
        }
        self.witnessed = true;
    }

    /// A record with one field replaced.
    fn with_field(
        &mut self,
        ty: &Ty,
        old: Sx,
        field: &str,
        value: &hir::Expr,
        env: &Env,
    ) -> Option<Sx> {
        let Ty::Named { def, args } = self.e.base(ty) else {
            return None;
        };
        let fields: Vec<(String, Ty)> = match &self.v.p.def(def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Record { fields, .. } => fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.subst(&args)))
                    .collect(),
                _ => return None,
            },
            _ => return None,
        };
        let mut xs = Vec::new();
        for (f, ft) in &fields {
            let x = if f == field {
                self.e.ex_as(value, ft, env)
            } else {
                self.e.field_of(ty, old.clone(), f)?
            };
            xs.push(self.bind(x, ft));
        }
        let c = hir::Expr {
            kind: hir::ExprKind::Construct {
                def,
                variant: None,
                args: xs,
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        Some(self.e.ex(&c, &env))
    }

    /// On a path that returns a result: which variant the result of its
    /// last action is, when the path tests nothing else after it.
    pub(super) fn sibling(&mut self, i: usize) -> Option<Sibling> {
        let (x, ty) = self.acts[i].result.clone()?;
        let def = self.variants_of(&ty)?;
        let DefKind::Type(td) = &self.v.p.def(def).kind else {
            return None;
        };
        let TypeBody::Variants(vs) = &td.body else {
            return None;
        };
        let names: Vec<String> = vs.iter().map(|v| v.name.clone()).collect();
        let mut tests = Vec::new();
        for n in &names {
            tests.push(self.is_variant(x.clone(), &ty, n)?);
        }
        let mut could: Vec<bool> = vec![true; names.len()];
        let conds = self.path[self.acts[i].conds..].to_vec();
        if conds.is_empty() {
            return None;
        }
        for c in conds {
            if let Some(j) = tests.iter().position(|t| *t == c) {
                for (k, x) in could.iter_mut().enumerate() {
                    *x &= k == j;
                }
            } else {
                let j = tests.iter().position(|t| not(t.clone()) == c)?;
                could[j] = false;
            }
        }
        let mut left = (0..names.len()).filter(|&j| could[j]);
        let (Some(j), None) = (left.next(), left.next()) else {
            return None;
        };
        Some(Sibling {
            span: self.acts[i].span,
            taken: self.acts[i].taken.clone(),
            variant: names[j].clone(),
        })
    }

    /// What the callee at `i` promises (`then`), had it given the
    /// variant named.
    fn promised(&mut self, i: usize, variant: &str) -> Option<Sx> {
        let p = self.v.p;
        let def = self.acts[i].def;
        let DefKind::Action(ca) = &p.def(def).kind else {
            return None;
        };
        let r = ca.result.as_ref()?;
        let tdef = self.variants_of(&r.ty)?;
        let c = hir::Expr {
            kind: hir::ExprKind::Variant {
                ty: tdef,
                variant: variant.to_string(),
            },
            ty: r.ty.clone(),
            span: Span::at(0),
        };
        let mut env = self.acts[i].env.clone();
        let (before, after) = (self.acts[i].before.clone(), self.acts[i].after.clone());
        let acting = self.e.acting;
        self.e.acting = Some(def.module);
        let x = self.with_states(&before, StateView::Before, |run| {
            run.with_states(&after, StateView::After, |run| {
                for l in &ca.locals {
                    let x = run.e.ex_as(&l.expr, &l.ty, &env);
                    env.bind(&l.name, x, l.ty.clone());
                }
                let v = run.e.ex(&c, &env);
                env.bind(&r.name, v, r.ty.clone());
                let mut after = env.clone();
                after.view = StateView::After;
                let xs: Vec<Sx> = ca
                    .then
                    .iter()
                    .flatten()
                    .map(|t| run.e.ex(t, &after))
                    .collect();
                and(xs)
            })
        });
        self.e.acting = acting;
        Some(x)
    }

    /// A path that stops: the last action left this module's places as
    /// they were, or did what it does on a path that returns.
    pub(super) fn stopped_goals(&mut self) {
        let Some(last) = self.last_act() else {
            return;
        };
        self.unchanged_goals(0..last);
        let mut ways = vec![self.unchanged(last)];
        let siblings: Vec<Sibling> = self
            .v
            .siblings
            .borrow()
            .iter()
            .filter(|s| s.span == self.acts[last].span && s.taken == self.acts[last].taken)
            .cloned()
            .collect();
        for s in siblings {
            if let Some(x) = self.promised(last, &s.variant) {
                ways.push(x);
            }
        }
        let callee = self.v.p.qualified_name(self.acts[last].def);
        let line = self.line(self.acts[last].span);
        self.goal(
            format!("where the request stops, `{callee}` at line {line} did nothing to what this module stores, or did what it does on a path that returns"),
            or(ways),
        );
    }
}

enum Part<'e> {
    Key(&'e hir::Expr),
    Field(&'e str),
}

/// `after.s`, `after.s[k]` or `after.s[k].f`.
fn after_place(e: &hir::Expr) -> Option<(DefId, Vec<Part<'_>>)> {
    match &e.kind {
        hir::ExprKind::State {
            def,
            view: StateView::After,
        } => Some((*def, Vec::new())),
        hir::ExprKind::Index { expr, key } => {
            let (d, mut s) = after_place(expr)?;
            s.push(Part::Key(key));
            Some((d, s))
        }
        hir::ExprKind::Field { expr, name, .. } => {
            let (d, mut s) = after_place(expr)?;
            s.push(Part::Field(name));
            Some((d, s))
        }
        _ => None,
    }
}

// ---- values the code builds

impl<'a> Run<'_, 'a> {
    /// `[a, b]`: a list (or a set) of the type wanted.
    pub(super) fn array(&mut self, xs: &[ir::Expr], want: Option<&Ty>, span: Span) -> V {
        let (et, set) = match want.map(|w| self.e.base(w)) {
            Some(Ty::List(t)) => (*t, false),
            Some(Ty::Set(t)) => (*t, true),
            _ => {
                return self.fail(
                    span,
                    "an array needs its type: write `[..] as Mod.Type`, or declare the variable's type",
                );
            }
        };
        let mut es = Vec::new();
        for x in xs {
            let v = self.eval(x, Some(&et), false);
            let t = self.term_of(v, &et, x.span, "an element");
            es.push(self.bind(t, &et));
        }
        let ty = if set {
            Ty::Set(Box::new(et))
        } else {
            Ty::List(Box::new(et))
        };
        let op = match (set, es.is_empty()) {
            (false, true) => hir::Builtin::ListEmpty,
            (false, false) => hir::Builtin::ListOf,
            (true, true) => hir::Builtin::SetEmpty,
            (true, false) => hir::Builtin::SetOf,
        };
        let c = hir::Expr {
            kind: hir::ExprKind::Builtin {
                op,
                receiver: None,
                args: es,
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        V::T(self.e.ex(&c, &env), ty)
    }

    /// `new Map([[k, v], ..])`: a map of the type wanted. A JavaScript
    /// map finds a key by identity, so the keys written must differ.
    pub(super) fn new_map(&mut self, args: &[ir::Expr], want: Option<&Ty>, span: Span) -> V {
        let Some(want) = want.cloned() else {
            return self.fail(
                span,
                "a new map needs its type: declare the variable's type, or pass it where a map is taken",
            );
        };
        let Ty::Map(kt, vt) = self.e.base(&want) else {
            return self.fail(span, "a map isn't what is taken here");
        };
        let pairs: &[ir::Expr] = match args.first() {
            None => &[],
            Some(ir::Expr {
                kind: ExprKind::Array(xs),
                ..
            }) => xs,
            Some(_) => {
                return self.fail(span, "a new map is written `new Map([[key, value], ..])`");
            }
        };
        let ty = Ty::Map(kt.clone(), vt.clone());
        let empty = hir::Expr {
            kind: hir::ExprKind::Builtin {
                op: hir::Builtin::MapEmpty,
                receiver: None,
                args: Vec::new(),
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        let mut m = self.e.ex(&empty, &env);
        let opt = Ty::Optional(vt.clone());
        let line = self.line(span);
        let mut keys: Vec<Sx> = Vec::new();
        for pair in pairs {
            let ExprKind::Array(kv) = &pair.kind else {
                return self.fail(pair.span, "an entry is written `[key, value]`");
            };
            let [k, v] = kv.as_slice() else {
                return self.fail(pair.span, "an entry is written `[key, value]`");
            };
            let kv = self.eval(k, Some(&kt), false);
            let kx = self.term_of(kv, &kt, k.span, "the key");
            let vv = self.eval(v, Some(&vt), false);
            let vx = self.term_of(vv, &vt, v.span, "the value");
            let new = self.e.some(&opt, vx);
            self.fresh += 1;
            let name = format!("map@line{line}!{}", self.fresh);
            m = self.put(&ty, &m, &kx, &new, &name);
            keys.push(kx);
        }
        if keys.len() > 1 {
            let mut differ = Vec::new();
            for i in 0..keys.len() {
                for j in i + 1..keys.len() {
                    differ.push(not(eq(keys[i].clone(), keys[j].clone())));
                }
            }
            self.goal(
                format!("the keys of the map built at line {line} differ"),
                and(differ),
            );
        }
        V::T(m, ty)
    }

    /// A call to a function of the implementation file: its body, in
    /// place.
    pub(super) fn helper(&mut self, h: &ir::Helper, args: &[ir::Expr], span: Span) -> V {
        if self.depth > 16 {
            return self.fail(span, format!("`{}` calls itself", h.name));
        }
        if h.params.len() != args.len() {
            return self.fail(
                span,
                format!("`{}` takes {} argument(s)", h.name, h.params.len()),
            );
        }
        let mut vars = Vec::new();
        for ((name, ty), a0) in h.params.iter().zip(args) {
            let want = ty.as_ref().and_then(|t| self.resolve_quiet(t));
            let v = self.eval(a0, want.as_ref(), false);
            let v = match (v, &want) {
                (V::T(x, t), Some(w)) => V::T(self.e.coerce(x, &t, w), w.clone()),
                (V::Null, Some(w)) => V::T(self.e.none(w), w.clone()),
                (v, _) => v,
            };
            vars.push(Var {
                name: name.clone(),
                val: v,
                mutable: false,
            });
        }
        let ret = h.ret.as_ref().and_then(|t| self.resolve_quiet(t));
        let outer = std::mem::replace(&mut self.vars, vars);
        let loop_mark = self.loop_mark.take();
        let returns = std::mem::replace(&mut self.returns, ret.clone());
        self.depth += 1;
        let flow = self.block(&h.body);
        self.depth -= 1;
        self.returns = returns;
        self.loop_mark = loop_mark;
        self.vars = outer;
        match flow {
            Flow::Return(v, _) => match (v, &ret) {
                (V::T(x, t), Some(w)) => V::T(self.e.coerce(x, &t, w), w.clone()),
                (V::Null, Some(w)) => V::T(self.e.none(w), w.clone()),
                (v, _) => v,
            },
            _ if !self.diags.is_empty() => V::Undef,
            _ => self.fail(
                span,
                format!("`{}` must return a value on every path", h.name),
            ),
        }
    }

    /// A type as written, or none where the verifier doesn't know it
    /// (such as the type of `ctx`).
    pub(super) fn resolve_quiet(&mut self, t: &ir::TypeRef) -> Option<Ty> {
        let n = self.diags.len();
        let r = self.resolve(t);
        self.diags.truncate(n);
        r
    }

    /// Bind a generic function's type parameters by matching a
    /// parameter's type against an argument's.
    pub(super) fn unify(&mut self, p: &Ty, a: &Ty, bind: &mut [Option<Ty>]) {
        match p {
            Ty::Param { index, .. } => {
                let i = *index as usize;
                if i < bind.len() && bind[i].is_none() && !matches!(a, Ty::Null | Ty::Error) {
                    bind[i] = Some(a.clone());
                }
            }
            Ty::Optional(t) => self.unify(t, a.non_null(), bind),
            Ty::Refined { base, .. } => self.unify(base, a, bind),
            Ty::List(t) | Ty::Set(t) => match self.e.base(a.non_null()) {
                Ty::List(x) | Ty::Set(x) => self.unify(t, &x, bind),
                _ => {}
            },
            Ty::Map(k, v) => {
                if let Ty::Map(x, y) = self.e.base(a.non_null()) {
                    self.unify(k, &x, bind);
                    self.unify(v, &y, bind);
                }
            }
            Ty::Named { def, args } => {
                let found = match a.non_null() {
                    Ty::Named { def: d2, args: a2 } if d2 == def => Some(a2.clone()),
                    _ => match self.e.base(a.non_null()) {
                        Ty::Named { def: d2, args: a2 } if d2 == *def => Some(a2),
                        _ => None,
                    },
                };
                if let Some(a2) = found {
                    for (x, y) in args.iter().zip(&a2) {
                        self.unify(x, y, bind);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Whether a type names a type parameter.
pub(super) fn has_params(t: &Ty) -> bool {
    match t {
        Ty::Param { .. } => true,
        Ty::Optional(t) | Ty::List(t) | Ty::Set(t) => has_params(t),
        Ty::Refined { base, .. } => has_params(base),
        Ty::Map(k, v) => has_params(k) || has_params(v),
        Ty::Named { args, .. } => args.iter().any(has_params),
        Ty::Record(fs) => fs.iter().any(|(_, t)| has_params(t)),
        _ => false,
    }
}
