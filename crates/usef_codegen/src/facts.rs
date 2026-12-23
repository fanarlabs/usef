//! Trusted lemmas as facts a build can run (see [`crate::ir::Fact`]).

use std::collections::BTreeSet;

use usef_hir::{self as hir, DefId, DefKind, ExprKind as H, ModuleId, Ty, TypeBody as HBody};

use crate::ir::*;
use crate::lower::{Lower, fact_bounds_of};

impl Lower<'_> {
    pub(crate) fn fact(&mut self, m: ModuleId, d: &hir::Def, l: &hir::LemmaDef) -> Fact {
        let mut unsampled = None;
        let mut provider = false;
        let params: Vec<(Field, Domain)> = l
            .params
            .iter()
            .map(|p| {
                let d = self.domain(&p.ty).unwrap_or_else(|| {
                    unsampled.get_or_insert_with(|| p.name.clone());
                    Domain::Text
                });
                (
                    Field {
                        name: p.name.clone(),
                        ty: self.ty(&p.ty),
                    },
                    d,
                )
            })
            .collect();
        let body = if !l.type_params.is_empty() {
            Err("it has type parameters".to_string())
        } else if let Some(p) = unsampled {
            Err(format!("this version can't make inputs for `{p}`"))
        } else if let Some(why) = self.cant_run(m, &l.body, &mut BTreeSet::new(), &mut provider) {
            Err(why)
        } else {
            // a part this version can't generate leaves the fact trusted,
            // not the build broken
            let mark = self.diagnostics.len();
            let x = self.expr(m, &l.body);
            if self.diagnostics.len() > mark {
                self.diagnostics.truncate(mark);
                Err("it uses a part this version can't run".to_string())
            } else {
                Ok(x)
            }
        };
        Fact {
            name: d.name.clone(),
            reason: d.trust.clone().unwrap_or_default(),
            params,
            body,
            provider,
        }
    }

    /// Why an expression can't run in a build, if it can't: it reads
    /// state, or calls a function nothing here implements. A function
    /// without a body of `m` itself, an external module, is its provider's:
    /// that sets `provider`, and the fact runs against one.
    fn cant_run(
        &self,
        m: ModuleId,
        e: &hir::Expr,
        seen: &mut BTreeSet<DefId>,
        provider: &mut bool,
    ) -> Option<String> {
        let mut why = None;
        walk(e, &mut |x| {
            if why.is_some() {
                return;
            }
            match &x.kind {
                H::State { .. } => why = Some("it reads state".to_string()),
                H::Call { def, .. } => {
                    let DefKind::Fn(f) = &self.p.def(*def).kind else {
                        why = Some("it calls an action".to_string());
                        return;
                    };
                    if f.reads_state {
                        why = Some("it reads state".to_string());
                        return;
                    }
                    match &f.body {
                        // the runtime implements Std's
                        None if self.p.module(def.module).is_std => {}
                        // the provider implements its own module's
                        None if def.module == m
                            && self.p.module(m).kind == hir::ModuleKind::External =>
                        {
                            *provider = true;
                        }
                        None => {
                            why = Some(format!(
                                "`{}` has no implementation the build can run",
                                self.p.qualified_name(*def)
                            ));
                        }
                        Some(b) => {
                            if seen.insert(*def) {
                                why = self.cant_run(m, b, seen, provider);
                            }
                        }
                    }
                }
                _ => {}
            }
        });
        why
    }

    /// What inputs a parameter of this type can take.
    fn domain(&self, t: &Ty) -> Option<Domain> {
        let mut facts: Vec<&hir::Expr> = Vec::new();
        let mut t = t.clone();
        loop {
            match t {
                Ty::Named { def, .. } => match &self.p.def(def).kind {
                    DefKind::Type(td) => match &td.body {
                        HBody::Alias { ty, refinement } => {
                            if let Some(r) = refinement {
                                facts.extend(r.facts.iter());
                            }
                            t = ty.clone();
                        }
                        HBody::Variants(vs) if vs.iter().all(|v| v.fields.is_none()) => {
                            return Some(Domain::Tags(vs.iter().map(|v| v.name.clone()).collect()));
                        }
                        _ => return None,
                    },
                    _ => return None,
                },
                Ty::Refined {
                    base,
                    module,
                    index,
                } => {
                    let r = &self.p.module(module).refinements[index as usize];
                    facts.extend(r.facts.iter());
                    t = *base;
                }
                _ => break,
            }
        }
        Some(match t {
            Ty::Bool => Domain::Bool,
            Ty::Int => {
                let (lo, hi) = fact_bounds_of(&facts);
                match (lo, hi) {
                    (Some(lo), Some(hi)) if (hi - lo + 1) as u128 <= EVERY_CASE_LIMIT => {
                        Domain::IntRange(lo, hi)
                    }
                    _ => Domain::Int,
                }
            }
            Ty::String if facts.iter().any(|f| one_char(f)) => Domain::Char,
            // any other text is sampled, and checked against its type
            Ty::String => Domain::Text,
            Ty::Decimal => Domain::Decimal,
            // ids are sampled as text; the door keeps the ones that are ids
            Ty::Id => Domain::Text,
            Ty::List(e) => Domain::List(Box::new(self.domain(&e)?)),
            _ => return None,
        })
    }
}

/// `it.length == 1`, alone or in a conjunction.
fn one_char(e: &hir::Expr) -> bool {
    match &e.kind {
        H::Binary {
            op: hir::BinaryOp::And,
            lhs,
            rhs,
        } => one_char(lhs) || one_char(rhs),
        H::Binary {
            op: hir::BinaryOp::Eq,
            lhs,
            rhs,
        } => {
            let len = |x: &hir::Expr| {
                matches!(&x.kind, H::Builtin { op: hir::Builtin::Length, receiver: Some(r), .. }
                    if matches!(r.kind, H::It))
            };
            let one = |x: &hir::Expr| matches!(&x.kind, H::Int(s) if s == "1");
            (len(lhs) && one(rhs)) || (one(lhs) && len(rhs))
        }
        _ => false,
    }
}

/// Visit every sub-expression.
fn walk(e: &hir::Expr, f: &mut dyn FnMut(&hir::Expr)) {
    f(e);
    let mut go = |x: &hir::Expr| walk(x, f);
    match &e.kind {
        H::Duration { count, .. } => go(count),
        H::Unary { expr, .. } | H::Is { expr, .. } | H::Field { expr, .. } => go(expr),
        H::Binary { lhs, rhs, .. } => {
            go(lhs);
            go(rhs);
        }
        H::If { cond, then, els } => {
            go(cond);
            go(then);
            go(els);
        }
        H::When { error, cond } => {
            go(error);
            go(cond);
        }
        H::Index { expr, key } => {
            go(expr);
            go(key);
        }
        H::Call { args, .. } | H::Construct { args, .. } => args.iter().for_each(go),
        H::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                go(r);
            }
            args.iter().for_each(go);
        }
        H::Lambda { body, .. } => go(body),
        H::Eventually { cond, within } => {
            go(cond);
            go(within);
        }
        _ => {}
    }
}
