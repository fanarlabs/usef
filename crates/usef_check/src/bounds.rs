//! Length bounds: every string stored in state, or taken or returned by an
//! exposed action or query, has a written length bound. Plain `String`
//! is never enough: `String { it.length <= 200 }` is.
//!
//! A bound is written when a refinement on the way to the string says
//! `it.length <= N` (or `<`, either way round), or `it.matches("...")`
//! with a pattern of bounded length, or the type is `Id`. Opaque types and
//! generic parameters count as bounded: nothing can be said about them
//! here. A bound that is only proven, not written, isn't recognised yet.

use std::collections::HashSet;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, BinaryOp, Builtin, DefId, DefKind, ExprKind, Ty, TypeBody};
use usef_span::Span;

use crate::Checker;
use crate::codes::*;

impl Checker<'_> {
    pub(crate) fn bounds(&mut self) {
        // stored state
        let mut found: Vec<(DefId, Span, String, String)> = Vec::new();
        for (mi, m) in self.program.modules.iter().enumerate() {
            if m.is_std || m.kind != hir::ModuleKind::Module {
                continue;
            }
            for (i, d) in m.defs.iter().enumerate() {
                if let DefKind::State(s) = &d.kind
                    && let Some(at) = self.unbounded(&s.ty, &mut HashSet::new())
                {
                    let def = DefId {
                        module: hir::ModuleId(mi as u32),
                        index: i as u32,
                    };
                    found.push((
                        def,
                        d.span,
                        format!("`{}` stores {at}", d.name),
                        "stored".into(),
                    ));
                }
            }
        }
        // what exposed actions and queries take and return
        let mut seen = HashSet::new();
        for s in &self.program.systems {
            for &def in &s.exposes {
                if !seen.insert(def) {
                    continue;
                }
                let d = self.program.def(def);
                let qn = self.program.qualified_name(def);
                let params: Vec<&hir::Param> = match &d.kind {
                    DefKind::Action(a) => a.params.iter().chain(&a.result).collect(),
                    DefKind::Fn(f) => f.params.iter().collect(),
                    _ => continue,
                };
                for prm in params {
                    if let Some(at) = self.unbounded(&prm.ty, &mut HashSet::new()) {
                        found.push((
                            def,
                            prm.span,
                            format!("`{}` of `{qn}` holds {at}", prm.name),
                            "exposed".into(),
                        ));
                    }
                }
                if let DefKind::Fn(f) = &d.kind
                    && let Some(at) = self.unbounded(&f.ret, &mut HashSet::new())
                {
                    found.push((
                        def,
                        d.span,
                        format!("`{qn}` returns {at}"),
                        "exposed".into(),
                    ));
                }
            }
        }
        self.collection_bounds();
        for (def, span, message, how) in found {
            self.enter(def.module);
            self.report(
                Diagnostic::error(UNBOUNDED_TEXT, message)
                    .primary(span, format!("{how} text needs a length bound"))
                    .note("write one on its type, such as `String { it.length <= 200 }`"),
            );
        }
    }

    /// Collections an exposed action or query takes or returns need a
    /// known size bound. One it takes must be written (`it.size <= 100`).
    /// One it returns may instead be proven: that is left to
    /// `usef consistency` as a size goal.
    fn collection_bounds(&mut self) {
        let mut seen = HashSet::new();
        let mut errors = Vec::new();
        let mut goals = Vec::new();
        for s in &self.program.systems {
            for &def in &s.exposes {
                if !seen.insert(def) {
                    continue;
                }
                let d = self.program.def(def);
                let qn = self.program.qualified_name(def);
                let (params, results): (Vec<&hir::Param>, Vec<(&Ty, Span, String)>) = match &d.kind
                {
                    DefKind::Action(a) => (
                        a.params.iter().collect(),
                        a.result
                            .iter()
                            .map(|r| (&r.ty, r.span, format!("`{}` of `{qn}`", r.name)))
                            .collect(),
                    ),
                    DefKind::Fn(f) => (
                        f.params.iter().collect(),
                        vec![(&f.ret, d.span, format!("what `{qn}` returns"))],
                    ),
                    _ => continue,
                };
                for prm in params {
                    if let Some(at) = self.no_size(&prm.ty, &mut HashSet::new()) {
                        errors.push((
                            def,
                            prm.span,
                            format!("`{}` of `{qn}` holds {at}", prm.name),
                        ));
                    }
                }
                let is_fn = matches!(d.kind, DefKind::Fn(_));
                for (ty, span, what) in results {
                    let Some(at) = self.no_size(ty, &mut HashSet::new()) else {
                        continue;
                    };
                    // a function's own result, a collection whose elements
                    // are sized, can have its bound proven instead
                    let whole = !matches!(ty, Ty::Optional(_))
                        && at == "a collection with no size bound"
                        && self.inner_no_size(ty, &mut HashSet::new()).is_none();
                    if is_fn && whole {
                        goals.push(hir::SizeGoal {
                            def,
                            span,
                            at: format!("{what} holds {at}"),
                        });
                    } else {
                        errors.push((def, span, format!("{what} holds {at}")));
                    }
                }
            }
        }
        self.program.size_goals.extend(goals);
        for (def, span, message) in errors {
            self.enter(def.module);
            self.report(
                Diagnostic::error(UNBOUNDED_COLLECTION, message)
                    .primary(span, "a collection that crosses the door needs a size bound")
                    .note("write one on its type, such as `List<Line> { it.size <= 100 }`; only what a function returns, as a whole, can have its bound proven instead"),
            );
        }
    }

    /// Where a type holds a collection with no written size bound, if it
    /// does. Collections inside state need none; this is for what crosses
    /// the door.
    fn no_size(&self, ty: &Ty, seen: &mut HashSet<DefId>) -> Option<String> {
        match ty {
            Ty::List(_) | Ty::Set(_) | Ty::Map(..) => {
                Some("a collection with no size bound".into())
            }
            Ty::Optional(t) => self.no_size(t, seen),
            Ty::Record(fields) => fields.iter().find_map(|(n, t)| {
                self.no_size(t, seen)
                    .map(|at| format!("{at} (in field `{n}`)"))
            }),
            Ty::Refined {
                base,
                module,
                index,
            } => {
                let r = &self.program.module(*module).refinements[*index as usize];
                if r.facts.iter().any(bounds_size) {
                    self.inner_no_size(base, seen)
                } else {
                    self.no_size(base, seen)
                }
            }
            Ty::Named { def, args } => {
                if !seen.insert(*def) {
                    return None;
                }
                let found = match &self.program.def(*def).kind {
                    DefKind::Type(t) => match &t.body {
                        TypeBody::Opaque => None,
                        TypeBody::Alias { ty, refinement } => {
                            if refinement
                                .as_ref()
                                .is_some_and(|r| r.facts.iter().any(bounds_size))
                            {
                                self.inner_no_size(ty, seen)
                            } else {
                                self.no_size(ty, seen)
                            }
                        }
                        TypeBody::Record { fields, .. } => fields.iter().find_map(|f| {
                            self.no_size(&f.ty, seen)
                                .map(|at| format!("{at} (in field `{}`)", f.name))
                        }),
                        TypeBody::Variants(vs) => vs.iter().find_map(|v| {
                            v.fields.iter().flatten().find_map(|f| {
                                self.no_size(&f.ty, seen).map(|at| {
                                    format!("{at} (in field `{}` of `{}`)", f.name, v.name)
                                })
                            })
                        }),
                    },
                    DefKind::Error(e) => e.fields.iter().find_map(|f| {
                        self.no_size(&f.ty, seen)
                            .map(|at| format!("{at} (in field `{}`)", f.name))
                    }),
                    _ => None,
                };
                seen.remove(def);
                found.or_else(|| args.iter().find_map(|a| self.no_size(a, seen)))
            }
            _ => None,
        }
    }

    /// A bounded collection's elements (and a map's keys) may still hold
    /// unbounded collections.
    fn inner_no_size(&self, ty: &Ty, seen: &mut HashSet<DefId>) -> Option<String> {
        match ty {
            Ty::List(t) | Ty::Set(t) => self.no_size(t, seen),
            Ty::Map(k, v) => self.no_size(k, seen).or_else(|| self.no_size(v, seen)),
            Ty::Named { .. } | Ty::Refined { .. } => {
                // an alias of an alias: look through it
                match ty {
                    Ty::Named { def, .. } => match &self.program.def(*def).kind {
                        DefKind::Type(t) => match &t.body {
                            TypeBody::Alias { ty, .. } => self.inner_no_size(ty, seen),
                            _ => None,
                        },
                        _ => None,
                    },
                    Ty::Refined { base, .. } => self.inner_no_size(base, seen),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Where a type holds text with no written length bound, if it does.
    fn unbounded(&self, ty: &Ty, seen: &mut HashSet<DefId>) -> Option<String> {
        match ty {
            Ty::String => Some("text with no length bound".into()),
            Ty::List(t) | Ty::Set(t) | Ty::Optional(t) => self.unbounded(t, seen),
            Ty::Map(k, v) => self.unbounded(k, seen).or_else(|| self.unbounded(v, seen)),
            Ty::Record(fields) => fields.iter().find_map(|(n, t)| {
                self.unbounded(t, seen)
                    .map(|at| format!("{at} (in field `{n}`)"))
            }),
            Ty::Refined {
                base,
                module,
                index,
            } => {
                let r = &self.program.module(*module).refinements[*index as usize];
                if r.facts.iter().any(bounds_length) {
                    None
                } else {
                    self.unbounded(base, seen)
                }
            }
            Ty::Named { def, args } => {
                if !seen.insert(*def) {
                    return None;
                }
                let found = match &self.program.def(*def).kind {
                    DefKind::Type(t) => match &t.body {
                        TypeBody::Opaque => None,
                        TypeBody::Alias { ty, refinement } => {
                            if refinement
                                .as_ref()
                                .is_some_and(|r| r.facts.iter().any(bounds_length))
                            {
                                None
                            } else {
                                self.unbounded(ty, seen)
                            }
                        }
                        TypeBody::Record { fields, .. } => fields.iter().find_map(|f| {
                            self.unbounded(&f.ty, seen)
                                .map(|at| format!("{at} (in field `{}`)", f.name))
                        }),
                        TypeBody::Variants(vs) => vs.iter().find_map(|v| {
                            v.fields.iter().flatten().find_map(|f| {
                                self.unbounded(&f.ty, seen).map(|at| {
                                    format!("{at} (in field `{}` of `{}`)", f.name, v.name)
                                })
                            })
                        }),
                    },
                    DefKind::Error(e) => e.fields.iter().find_map(|f| {
                        self.unbounded(&f.ty, seen)
                            .map(|at| format!("{at} (in field `{}`)", f.name))
                    }),
                    _ => None,
                };
                seen.remove(def);
                found.or_else(|| args.iter().find_map(|a| self.unbounded(a, seen)))
            }
            _ => None,
        }
    }
}

/// Whether a refinement fact bounds the length of `it`.
fn bounds_length(e: &hir::Expr) -> bool {
    let is_len = |x: &hir::Expr| {
        matches!(&x.kind, ExprKind::Builtin { op: Builtin::Length, receiver: Some(r), .. }
            if matches!(r.kind, ExprKind::It))
    };
    let is_num = |x: &hir::Expr| matches!(x.kind, ExprKind::Int(_));
    match &e.kind {
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => bounds_length(lhs) || bounds_length(rhs),
            BinaryOp::Le | BinaryOp::Lt => is_len(lhs) && is_num(rhs),
            BinaryOp::Ge | BinaryOp::Gt => is_num(lhs) && is_len(rhs),
            _ => false,
        },
        ExprKind::Builtin {
            op: Builtin::Matches,
            receiver: Some(r),
            args,
        } if matches!(r.kind, ExprKind::It) => match args.first().map(|a| &a.kind) {
            Some(ExprKind::String(p)) => finite_pattern(p),
            _ => false,
        },
        _ => false,
    }
}

/// Whether every string a pattern matches is at most some length: no
/// `*`, `+` or open `{m,}` outside a character class.
fn finite_pattern(p: &str) -> bool {
    let cs: Vec<char> = p.chars().collect();
    let mut i = 0;
    let mut in_class = false;
    while i < cs.len() {
        match cs[i] {
            '\\' => i += 1,
            '[' if !in_class => in_class = true,
            ']' if in_class => in_class = false,
            '*' | '+' if !in_class => return false,
            '{' if !in_class => {
                let close = cs[i..].iter().position(|&c| c == '}').map(|n| i + n);
                if let Some(c) = close {
                    let inner: String = cs[i + 1..c].iter().collect();
                    if inner.ends_with(',') {
                        return false;
                    }
                    i = c;
                }
            }
            _ => {}
        }
        i += 1;
    }
    true
}

/// Whether a refinement fact bounds the size of `it`.
fn bounds_size(e: &hir::Expr) -> bool {
    let is_size = |x: &hir::Expr| {
        matches!(&x.kind, ExprKind::Builtin { op: Builtin::Size, receiver: Some(r), .. }
            if matches!(r.kind, ExprKind::It))
    };
    let is_num = |x: &hir::Expr| matches!(x.kind, ExprKind::Int(_));
    match &e.kind {
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => bounds_size(lhs) || bounds_size(rhs),
            BinaryOp::Le | BinaryOp::Lt => is_size(lhs) && is_num(rhs),
            BinaryOp::Ge | BinaryOp::Gt => is_num(lhs) && is_size(rhs),
            _ => false,
        },
        _ => false,
    }
}
