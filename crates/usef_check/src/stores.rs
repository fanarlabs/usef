//! Store lines: where each state lives, and the rules that span them.

use std::collections::HashMap;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, ExprKind, ModuleId, Ty};
use usef_span::Span;
use usef_syntax::ast::{self, DeclKind};

use crate::codes::*;
use crate::collect::unquote;
use crate::expr::{Cx, Place};
use crate::{Checker, UsesOf};

impl<'p> Checker<'p> {
    pub(crate) fn stores(&mut self) {
        let mut places: HashMap<(DefId, Vec<String>), (Span, usef_span::FileId)> = HashMap::new();
        for d in self.def_ids() {
            let DeclKind::Store(s) = &self.decl(d).kind else {
                continue;
            };
            self.enter(d.module);
            self.store(d, s, &mut places);
        }
        self.first_values();
        self.one_store_per_action();
    }

    /// `store P = E`: `P` is a call of another module's function that
    /// reads that module's state, and `E` reads one state of this module
    /// and fits what the place holds.
    fn store(
        &mut self,
        d: DefId,
        s: &'p ast::StoreDecl,
        places: &mut HashMap<(DefId, Vec<String>), (Span, usef_span::FileId)>,
    ) {
        let m = d.module;
        // the place: a function of another module
        let Some(provider) = self.module_alias(UsesOf::Module(m), &s.place.module) else {
            return;
        };
        let place_fn = match self.info(provider).values.get(&s.place.name.text).copied() {
            Some(i) => DefId {
                module: provider,
                index: i,
            },
            None => {
                let p = self.program.module(provider).path.clone();
                self.report(
                    Diagnostic::error(
                        STORE_PROVIDER,
                        format!("`{p}` has no place `{}`", s.place.name.text),
                    )
                    .primary(s.place.name.span, "not found"),
                );
                return;
            }
        };
        self.check_visible(place_fn, s.place.name.span);
        let reads = match &self.program.def(place_fn).kind {
            DefKind::Fn(f) => Some(f.reads_state),
            _ => None,
        };
        if reads != Some(true) {
            let p = self.program.module(provider).path.clone();
            self.report(
                Diagnostic::error(
                    STORE_PROVIDER,
                    format!("`{}` is not a place", s.place.name.text),
                )
                .primary(
                    s.place.name.span,
                    format!("a place is a function that reads the state of `{p}`"),
                )
                .note("a store line says what a place always holds, so the place is something a module keeps, such as `Postgres.table(\"todos\")`"),
            );
            return;
        }
        let mut cx = Cx::new(d, Place::Store);
        let arg_refs: Vec<&'p ast::Expr> = s.args.iter().collect();
        let place = self.call_def(
            &mut cx,
            place_fn,
            hir::StateView::Current,
            arg_refs,
            s.place.span,
            None,
        );
        if cx.reads_state {
            self.report(
                Diagnostic::error(
                    STORE_PROVIDER,
                    "a place doesn't depend on this module's state",
                )
                .primary(s.place.span, "reads state of this module"),
            );
        }
        // two store lines on one place, as far as the text shows; the
        // rest is proven action by action
        let literal: Option<Vec<String>> = s
            .args
            .iter()
            .map(|a| match &a.kind {
                ast::ExprKind::String(t) => Some(unquote(t)),
                _ => None,
            })
            .collect();
        if let Some(args) = literal {
            if let Some((first, file)) = places.get(&(place_fn, args.clone())) {
                let other = self.project.files.get(*file).name().to_string();
                let mut dg = Diagnostic::error(PLACE_TAKEN, "two stores name the same place")
                    .primary(s.place.span, "already used");
                dg = if *file == self.file {
                    dg.secondary(*first, "by this store")
                } else {
                    dg.note(format!("a store in {other} uses it too"))
                };
                self.report(dg);
            } else {
                places.insert((place_fn, args), (s.place.span, self.file));
            }
        }

        // the value: what the place always holds
        let mut cx = Cx::new(d, Place::Store);
        let value = self.expr(&mut cx, &s.value, Some(&place.ty));
        if !place.ty.is_unknown() && !value.ty.is_unknown() {
            self.require_fit(&cx, &value, &place.ty, "what this place holds");
        }
        // it reads exactly one state of this module, and no other module's
        let mut states: Vec<DefId> = Vec::new();
        let mut outside: Vec<DefId> = Vec::new();
        self.states_read(&value, &mut Vec::new(), &mut states, &mut outside, m);
        if let Some(f) = outside.first() {
            let name = self.program.qualified_name(*f);
            self.report(
                Diagnostic::error(
                    STORE_STATE,
                    format!("a stored value can't read `{name}`, which another module changes"),
                )
                .primary(s.value.span, "reads another module's state")
                .note("the value is read from one state of this module, so the place changes only when that state does"),
            );
            return;
        }
        let state = match states.as_slice() {
            [one] => *one,
            [] => {
                self.report(
                    Diagnostic::error(STORE_STATE, "this store line stores no state")
                        .primary(s.value.span, "reads no state of this module")
                        .note("the value after `=` is built from the state it stores, such as `todos.map { ... }.toSet`"),
                );
                return;
            }
            many => {
                let names: Vec<String> = many
                    .iter()
                    .map(|x| format!("`{}`", self.program.def(*x).name))
                    .collect();
                self.report(
                    Diagnostic::error(
                        STORE_STATE,
                        format!(
                            "this store line reads {} states: {}",
                            names.len(),
                            names.join(", ")
                        ),
                    )
                    .primary(s.value.span, "one store line stores one state")
                    .note("write one store line per state; several lines may read the same state"),
                );
                return;
            }
        };
        self.def_mut(d).kind = DefKind::Store(hir::StoreDef {
            state,
            provider,
            place_fn,
            place,
            value,
        });
        if let DefKind::State(st) = &mut self.def_mut(state).kind {
            st.stores.push(d);
        }
    }

    /// The states of this module an expression reads, also through the
    /// functions it calls, and the functions of other modules it calls
    /// that read their own.
    fn states_read(
        &self,
        e: &hir::Expr,
        seen: &mut Vec<DefId>,
        states: &mut Vec<DefId>,
        outside: &mut Vec<DefId>,
        own: ModuleId,
    ) {
        let mut calls: Vec<DefId> = Vec::new();
        e.visit(&mut |x| match &x.kind {
            ExprKind::State { def, .. } => {
                if !states.contains(def) {
                    states.push(*def);
                }
            }
            ExprKind::Call { def, .. } => calls.push(*def),
            _ => {}
        });
        for c in calls {
            if seen.contains(&c) {
                continue;
            }
            seen.push(c);
            let DefKind::Fn(f) = &self.program.def(c).kind else {
                continue;
            };
            if c.module != own {
                if f.reads_state || self.impure.contains(&c) {
                    outside.push(c);
                }
                continue;
            }
            if let Some(b) = &f.body {
                self.states_read(b, seen, states, outside, own);
            }
        }
    }

    /// A state that always has a value (not a collection, not optional)
    /// has no value in an empty store: its first one comes from a
    /// migration, never from a hidden default.
    fn first_values(&mut self) {
        for d in self.def_ids() {
            let (stored, ty) = match &self.program.def(d).kind {
                DefKind::State(st) => (!st.stores.is_empty(), st.ty.clone()),
                _ => continue,
            };
            if !stored
                || ty.is_unknown()
                || matches!(
                    self.base(&ty),
                    Ty::Map(..) | Ty::Set(_) | Ty::List(_) | Ty::Optional(_)
                )
            {
                continue;
            }
            let given = self.def_ids().into_iter().any(|x| {
                x.module == d.module
                    && match &self.program.def(x).kind {
                        DefKind::Migration(mg) => mg.then.iter().any(|t| gives(t, d)),
                        _ => false,
                    }
            });
            if given {
                continue;
            }
            self.enter(d.module);
            let n = self.program.def(d).name.clone();
            let span = self.program.def(d).span;
            self.report(
                Diagnostic::error(
                    STORE_FIRST_VALUE,
                    format!("`{n}` always has a value, but nothing gives it its first one"),
                )
                .primary(span, "what is here before any action runs?")
                .note(format!("add a migration whose `then` says `after.{n} == ...`, or make the state optional (`{}?`) so that an empty store means null", self.show(&ty))),
            );
        }
    }

    /// All state an action changes lives in one storage module.
    fn one_store_per_action(&mut self) {
        for d in self.def_ids() {
            let roots: Vec<DefId> = match &self.program.def(d).kind {
                DefKind::Action(a) => a
                    .changes
                    .iter()
                    .flatten()
                    .filter_map(location_root)
                    .collect(),
                _ => continue,
            };
            let mut providers: Vec<ModuleId> = Vec::new();
            for r in roots {
                if let DefKind::State(st) = &self.program.def(r).kind {
                    for store in &st.stores {
                        if let DefKind::Store(sd) = &self.program.def(*store).kind
                            && !providers.contains(&sd.provider)
                        {
                            providers.push(sd.provider);
                        }
                    }
                }
            }
            if providers.len() > 1 {
                self.enter(d.module);
                let names: Vec<String> = providers
                    .iter()
                    .map(|p| self.program.module(*p).path.clone())
                    .collect();
                let n = self.program.def(d).name.clone();
                let span = self.program.def(d).span;
                self.report(
                    Diagnostic::error(ONE_STORE, format!("`{n}` changes state in {} storage modules", names.len()))
                        .primary(span, format!("changes state in {}", names.join(" and ")))
                        .note("one transaction must cover an action, so all state it changes lives in one storage module; call the other module's action through a call local"),
                );
            }
        }
    }
}

/// The state a location in `changes` is rooted in.
pub(crate) fn location_root(e: &hir::Expr) -> Option<DefId> {
    match &e.kind {
        ExprKind::State { def, .. } => Some(*def),
        ExprKind::Index { expr, .. } | ExprKind::Field { expr, .. } => location_root(expr),
        ExprKind::Builtin {
            op: hir::Builtin::Each,
            args,
            ..
        } => match args.first().map(|a| &a.kind) {
            Some(ExprKind::Lambda { body, .. }) => location_root(body),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a `then` line says what a state is afterwards: `after.s == ..`.
fn gives(t: &hir::Expr, state: DefId) -> bool {
    match &t.kind {
        ExprKind::Binary { op, lhs, rhs } if *op == hir::BinaryOp::Eq => {
            [lhs, rhs].iter().any(|x| {
                matches!(&x.kind, ExprKind::State { def, view } if *def == state && *view == hir::StateView::After)
            })
        }
        _ => false,
    }
}
