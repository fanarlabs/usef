//! From the checked program to the target-neutral description.

use std::collections::{BTreeSet, HashSet};

use usef_diagnostics::{Code, Diagnostic};
use usef_hir::{
    self as hir, DefId, DefKind, ExprKind as H, ModuleId, ModuleKind as HKind, Program, Ty,
    TypeBody as HBody,
};
use usef_span::{FileId, Span};

use crate::ir::*;

/// A part of a contract this version can't generate code for.
pub const CANT_GENERATE: Code = Code("G0001");

/// The largest whole number a 64-bit float holds exactly.
const SAFE: i128 = (1 << 53) - 1;

pub struct Lower<'a> {
    pub(crate) p: &'a Program,
    /// The type of `it` in the refinement being lowered, when it differs
    /// from what the checker gave it (a small Int).
    it_ty: Option<Type>,
    source: &'a dyn Fn(FileId, Span) -> String,
    pub diagnostics: Vec<Diagnostic>,
}

/// Bounds a whole number is known to stay within.
#[derive(Clone, Copy, Debug)]
struct Bounds {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Bounds {
    fn none() -> Bounds {
        Bounds { lo: None, hi: None }
    }

    fn and(self, o: Bounds) -> Bounds {
        Bounds {
            lo: match (self.lo, o.lo) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (a, b) => a.or(b),
            },
            hi: match (self.hi, o.hi) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }

    fn repr(self) -> IntRepr {
        match (self.lo, self.hi) {
            (Some(lo), Some(hi)) if lo >= -SAFE && hi <= SAFE => IntRepr::Small,
            _ => IntRepr::Big,
        }
    }
}

impl<'a> Lower<'a> {
    pub fn new(p: &'a Program, source: &'a dyn Fn(FileId, Span) -> String) -> Lower<'a> {
        Lower {
            p,
            source,
            it_ty: None,
            diagnostics: Vec::new(),
        }
    }

    pub fn package(&mut self) -> Package {
        // the project's modules, and the Std modules they use
        let mut wanted: BTreeSet<u32> = BTreeSet::new();
        let mut stack: Vec<ModuleId> = (0..self.p.modules.len() as u32)
            .map(ModuleId)
            .filter(|m| !self.p.module(*m).is_std)
            .collect();
        while let Some(m) = stack.pop() {
            if wanted.insert(m.0) {
                stack.extend(self.p.module(m).uses.iter().copied());
            }
        }
        let modules = wanted
            .into_iter()
            .map(|m| self.module(ModuleId(m)))
            .collect();
        let systems = self
            .p
            .systems
            .iter()
            .map(|s| System {
                name: s.name.clone(),
                exposes: s.exposes.iter().map(|d| self.path(*d)).collect(),
                performs: s.performs.iter().map(|d| self.path(*d)).collect(),
            })
            .collect();
        Package { modules, systems }
    }

    fn path(&self, d: DefId) -> Path {
        Path {
            module: self.p.module(d.module).path.clone(),
            name: self.p.def(d).name.clone(),
        }
    }

    fn cant(&mut self, m: ModuleId, span: Span, what: String) {
        let file = self.p.module(m).file;
        self.diagnostics.push(
            Diagnostic::error(CANT_GENERATE, format!("can't generate code for {what}"))
                .in_file(file)
                .primary(span, "here")
                .note("this version generates the checks and functions that use plain values, strings, numbers, records and collections"),
        );
    }

    fn module(&mut self, m: ModuleId) -> Module {
        let hm = self.p.module(m);
        let kind = if hm.is_std {
            ModuleKind::Std
        } else if hm.kind == HKind::External {
            ModuleKind::External
        } else {
            ModuleKind::Module
        };
        let mut out = Module {
            path: hm.path.clone(),
            name: hm.name.clone(),
            kind,
            imports: hm
                .uses
                .iter()
                .map(|u| self.p.module(*u).path.clone())
                .collect(),
            types: Vec::new(),
            refinements: Vec::new(),
            errors: Vec::new(),
            functions: Vec::new(),
            states: Vec::new(),
            operations: Vec::new(),
            facts: Vec::new(),
        };
        for (i, r) in hm.refinements.iter().enumerate() {
            let checks = r
                .facts
                .iter()
                .map(|f| self.check(m, "refinement", f, true))
                .collect();
            debug_assert_eq!(out.refinements.len(), i);
            out.refinements.push(checks);
        }
        for (i, d) in hm.defs.iter().enumerate() {
            let id = DefId {
                module: m,
                index: i as u32,
            };
            match &d.kind {
                DefKind::Type(t) => {
                    let params: Vec<String> = t.params.iter().map(|p| p.name.clone()).collect();
                    let body = match &t.body {
                        HBody::Opaque => TypeBody::Opaque,
                        HBody::Alias {
                            ty,
                            refinement: None,
                        } => TypeBody::Alias(self.ty(ty)),
                        HBody::Alias {
                            ty,
                            refinement: Some(r),
                        } => {
                            // a refinement right on Int picks the representation
                            // from its bounds; one on another type keeps that
                            // type's, so a value can always be passed up
                            let base = match ty {
                                Ty::Int => Type::Int(
                                    r.facts
                                        .iter()
                                        .fold(Bounds::none(), |b, f| b.and(fact_bounds(f)))
                                        .repr(),
                                ),
                                _ => self.ty(ty),
                            };
                            self.it_ty = match ty {
                                Ty::Int => Some(base.clone()),
                                _ => None,
                            };
                            let checks = r
                                .facts
                                .iter()
                                .map(|f| self.check(m, "refinement", f, true))
                                .collect();
                            self.it_ty = None;
                            TypeBody::Refined { base, checks }
                        }
                        HBody::Record { fields, rules } => TypeBody::Record {
                            fields: fields
                                .iter()
                                .map(|f| Field {
                                    name: f.name.clone(),
                                    ty: self.ty(&f.ty),
                                })
                                .collect(),
                            checks: rules
                                .iter()
                                .map(|r| self.check(m, &r.name, &r.expr, false))
                                .collect(),
                        },
                        HBody::Variants(vs) => TypeBody::Union(
                            vs.iter()
                                .map(|v| Variant {
                                    name: v.name.clone(),
                                    fields: v.fields.as_ref().map(|fs| {
                                        fs.iter()
                                            .map(|f| Field {
                                                name: f.name.clone(),
                                                ty: self.ty(&f.ty),
                                            })
                                            .collect()
                                    }),
                                })
                                .collect(),
                        ),
                    };
                    out.types.push(TypeDecl {
                        name: d.name.clone(),
                        params,
                        body,
                    });
                }
                DefKind::Error(e) => out.errors.push(ErrorDecl {
                    name: d.name.clone(),
                    fields: e
                        .fields
                        .iter()
                        .map(|f| Field {
                            name: f.name.clone(),
                            ty: self.ty(&f.ty),
                        })
                        .collect(),
                }),
                DefKind::State(s) if kind == ModuleKind::Module => out.states.push(StateDecl {
                    name: d.name.clone(),
                    ty: self.ty(&s.ty),
                    stored: !s.stores.is_empty(),
                }),
                DefKind::Fn(f) => {
                    let params: Vec<Field> = f
                        .params
                        .iter()
                        .map(|p| Field {
                            name: p.name.clone(),
                            ty: self.ty(&p.ty),
                        })
                        .collect();
                    if f.reads_state {
                        if d.is_pub {
                            let needs = self.needs(id);
                            out.operations.push(Operation {
                                name: d.name.clone(),
                                kind: OperationKind::Query,
                                params,
                                result: Some(self.ty(&f.ret)),
                                errors: Vec::new(),
                                needs,
                                trust: d.trust.clone().or_else(|| self.state_trust(m)),
                            });
                        }
                        continue;
                    }
                    let body = f.body.as_ref().map(|b| self.expr(m, b));
                    let needs = if body.is_some() {
                        self.needs(id)
                    } else {
                        Vec::new()
                    };
                    out.functions.push(Function {
                        name: d.name.clone(),
                        is_pub: d.is_pub,
                        type_params: f.type_params.iter().map(|p| p.name.clone()).collect(),
                        params,
                        ret: self.ty(&f.ret),
                        body,
                        trust: d.trust.clone(),
                        needs,
                    });
                }
                DefKind::Action(a) => {
                    let needs = self.needs(id);
                    out.operations.push(Operation {
                        name: d.name.clone(),
                        kind: if a.auto.is_some() {
                            OperationKind::Auto
                        } else {
                            OperationKind::Action
                        },
                        params: a
                            .params
                            .iter()
                            .map(|p| Field {
                                name: p.name.clone(),
                                ty: self.ty(&p.ty),
                            })
                            .collect(),
                        result: a.result.as_ref().map(|r| self.ty(&r.ty)),
                        errors: a.errors.iter().map(|e| self.path(*e)).collect(),
                        needs,
                        trust: d.trust.clone().or_else(|| self.state_trust(m)),
                    });
                }
                DefKind::Lemma(l) if d.trust.is_some() => {
                    let f = self.fact(m, d, l);
                    out.facts.push(f);
                }
                _ => {}
            }
        }
        out
    }

    // ---- types

    /// A type as declarations write it: names kept.
    pub fn ty(&mut self, t: &Ty) -> Type {
        match t {
            Ty::Int => Type::Int(IntRepr::Big),
            Ty::Decimal => Type::Decimal,
            Ty::String => Type::String,
            Ty::Bool => Type::Bool,
            Ty::Id => Type::Id,
            Ty::Time => Type::Time,
            Ty::Duration => Type::Duration,
            Ty::List(e) => Type::List(Box::new(self.ty(e))),
            Ty::Set(e) => Type::Set(Box::new(self.ty(e))),
            Ty::Map(k, v) => Type::Map(Box::new(self.ty(k)), Box::new(self.ty(v))),
            Ty::Optional(e) => Type::Optional(Box::new(self.ty(e))),
            Ty::Record(fs) => Type::Record(
                fs.iter()
                    .map(|(n, t)| Field {
                        name: n.clone(),
                        ty: self.ty(t),
                    })
                    .collect(),
            ),
            Ty::Named { def, args } => Type::Named {
                path: self.path(*def),
                args: args.iter().map(|a| self.ty(a)).collect(),
            },
            // a refinement in place keeps its base's representation
            Ty::Refined {
                base,
                module,
                index,
            } => {
                let base = self.ty(base);
                Type::InPlace {
                    base: Box::new(base),
                    module: self.p.module(*module).path.clone(),
                    index: *index as usize,
                }
            }
            Ty::Param { name, .. } => Type::Param(name.clone()),
            Ty::Null | Ty::Any | Ty::Error => Type::Unknown,
        }
    }

    /// A type as expressions see it: aliases and refinements taken off,
    /// so a backend sees the plain value underneath.
    fn value_ty(&mut self, t: &Ty) -> Type {
        if let Some(b) = self.int_bounds(t) {
            return Type::Int(b.repr());
        }
        match t {
            Ty::Refined { base, .. } => self.value_ty(base),
            Ty::Named { def, args } => match &self.p.def(*def).kind {
                DefKind::Type(td) => match &td.body {
                    HBody::Alias { ty, .. } => self.value_ty(&ty.subst(args)),
                    _ => self.ty(t),
                },
                _ => self.ty(t),
            },
            Ty::Optional(e) => Type::Optional(Box::new(self.value_ty(e))),
            Ty::List(e) => Type::List(Box::new(self.value_ty(e))),
            Ty::Set(e) => Type::Set(Box::new(self.value_ty(e))),
            Ty::Map(k, v) => Type::Map(Box::new(self.value_ty(k)), Box::new(self.value_ty(v))),
            _ => self.ty(t),
        }
    }

    /// For a type that is a whole number underneath, the bounds its facts
    /// give it.
    fn int_bounds(&self, t: &Ty) -> Option<Bounds> {
        match t {
            Ty::Int => Some(Bounds::none()),
            // only a declared refinement right on Int narrows the
            // representation; one in place, or on another type, keeps its
            // base's
            Ty::Refined { base, .. } => self.int_bounds(base),
            Ty::Named { def, args } => match &self.p.def(*def).kind {
                DefKind::Type(td) => match &td.body {
                    HBody::Alias { ty, refinement } => {
                        let ty = ty.subst(args);
                        let inner = self.int_bounds(&ty)?;
                        Some(match refinement {
                            Some(r) if ty == Ty::Int => {
                                r.facts.iter().fold(inner, |b, f| b.and(fact_bounds(f)))
                            }
                            _ => inner,
                        })
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    // ---- what an operation reaches

    /// The modules an action or query reaches: whose state it reads or
    /// changes, whose actions it calls, and whose opaque functions it
    /// uses, through functions it calls too. Std modules are pure and
    /// left out.
    fn needs(&self, d: DefId) -> Vec<String> {
        let mut seen: HashSet<DefId> = HashSet::new();
        let mut out: BTreeSet<u32> = BTreeSet::new();
        self.reach(d, &mut seen, &mut out);
        // a module's own state is reached through its storage modules
        let mut paths: BTreeSet<String> = BTreeSet::new();
        for m in out.into_iter().map(ModuleId) {
            if self.p.module(m).is_std {
                continue;
            }
            let providers = self.providers(m);
            if providers.is_empty() || self.unstored(m) {
                paths.insert(self.p.module(m).path.clone());
            }
            paths.extend(providers);
        }
        paths.into_iter().collect()
    }

    /// The module has state without a store block (an external module's).
    /// The trust lines on an external module's states, joined: what its
    /// queries and actions answer from.
    fn state_trust(&self, m: ModuleId) -> Option<String> {
        if self.p.module(m).kind != hir::ModuleKind::External {
            return None;
        }
        let reasons: Vec<String> = self
            .p
            .module(m)
            .defs
            .iter()
            .filter(|d| matches!(d.kind, DefKind::State(_)))
            .filter_map(|d| d.trust.clone())
            .collect();
        (!reasons.is_empty()).then(|| reasons.join("; "))
    }

    fn unstored(&self, m: ModuleId) -> bool {
        let stored: HashSet<DefId> = self
            .p
            .module(m)
            .defs
            .iter()
            .filter_map(|d| match &d.kind {
                DefKind::Store(s) => Some(s.state),
                _ => None,
            })
            .collect();
        self.p.module(m).defs.iter().enumerate().any(|(i, d)| {
            matches!(d.kind, DefKind::State(_))
                && !stored.contains(&DefId {
                    module: m,
                    index: i as u32,
                })
        })
    }

    /// The storage modules a module's state lives in.
    fn providers(&self, m: ModuleId) -> BTreeSet<String> {
        self.p
            .module(m)
            .defs
            .iter()
            .filter_map(|d| match &d.kind {
                DefKind::Store(s) => Some(self.p.module(s.provider).path.clone()),
                _ => None,
            })
            .collect()
    }

    fn reach(&self, d: DefId, seen: &mut HashSet<DefId>, out: &mut BTreeSet<u32>) {
        if !seen.insert(d) {
            return;
        }
        let mut exprs: Vec<&hir::Expr> = Vec::new();
        match &self.p.def(d).kind {
            DefKind::Fn(f) => match &f.body {
                Some(b) => exprs.push(b),
                None => {
                    out.insert(d.module.0);
                }
            },
            DefKind::Action(a) => {
                for l in &a.locals {
                    exprs.push(&l.expr);
                    if let Some(c) = l.calls {
                        out.insert(c.module.0);
                    }
                }
                for list in [&a.needs, &a.fails, &a.changes, &a.then]
                    .into_iter()
                    .flatten()
                {
                    exprs.extend(list.iter());
                }
                if let Some(auto) = &a.auto {
                    exprs.extend(auto.on.iter());
                }
                if a.changes.is_some() {
                    out.insert(d.module.0);
                }
            }
            _ => {}
        }
        for e in exprs {
            walk(e, &mut |x| match &x.kind {
                H::State { def, .. } => {
                    out.insert(def.module.0);
                }
                H::Call { def, .. } => self.reach(*def, seen, out),
                _ => {}
            });
        }
    }

    // ---- expressions

    fn check(&mut self, m: ModuleId, name: &str, e: &hir::Expr, _about_it: bool) -> Check {
        let text = (self.source)(self.p.module(m).file, e.span);
        Check {
            name: name.to_string(),
            text,
            expr: self.expr(m, e),
        }
    }

    pub(crate) fn expr(&mut self, m: ModuleId, e: &hir::Expr) -> Expr {
        let ty = self.value_ty(&e.ty);
        let mk = |kind| Expr {
            kind,
            ty: ty.clone(),
        };
        let bx = |s: &mut Self, x: &hir::Expr| Box::new(s.expr(m, x));
        let kind = match &e.kind {
            H::Int(s) => ExprKind::Int(s.replace('_', "")),
            H::Decimal(s) => ExprKind::Decimal(s.replace('_', "")),
            H::String(s) => ExprKind::String(s.clone()),
            H::Bool(b) => ExprKind::Bool(*b),
            H::Null => ExprKind::Null,
            H::Duration { count, unit } => {
                // count × unit, in milliseconds
                let c = self.expr(m, count);
                let ms = Expr {
                    kind: ExprKind::Int(unit.millis().to_string()),
                    ty: Type::Int(IntRepr::Small),
                };
                ExprKind::Binary {
                    op: BinOp::Mul,
                    lhs: Box::new(c),
                    rhs: Box::new(ms),
                }
            }
            H::Var(n) => ExprKind::Var(n.clone()),
            H::It => {
                if let Some(t) = &self.it_ty {
                    return Expr {
                        kind: ExprKind::It,
                        ty: t.clone(),
                    };
                }
                ExprKind::It
            }
            H::Unary {
                op: hir::UnaryOp::Not,
                expr,
            } => ExprKind::Not(bx(self, expr)),
            H::Unary {
                op: hir::UnaryOp::Neg,
                expr,
            } => ExprKind::Neg(bx(self, expr)),
            H::Binary {
                op: hir::BinaryOp::Elvis,
                lhs,
                rhs,
            } => ExprKind::Else {
                value: bx(self, lhs),
                fallback: bx(self, rhs),
            },
            H::Binary { op, lhs, rhs } => {
                use hir::BinaryOp as B;
                let op = match op {
                    B::Implies => BinOp::Implies,
                    B::Or => BinOp::Or,
                    B::And => BinOp::And,
                    B::Eq => BinOp::Eq,
                    B::Ne => BinOp::Ne,
                    B::Lt => BinOp::Lt,
                    B::Le => BinOp::Le,
                    B::Gt => BinOp::Gt,
                    B::Ge => BinOp::Ge,
                    B::In => BinOp::In,
                    B::NotIn => BinOp::NotIn,
                    B::Add => BinOp::Add,
                    B::Sub => BinOp::Sub,
                    B::Mul => BinOp::Mul,
                    B::Div => BinOp::Div,
                    B::Elvis => unreachable!(),
                };
                ExprKind::Binary {
                    op,
                    lhs: bx(self, lhs),
                    rhs: bx(self, rhs),
                }
            }
            H::Is { expr, variant, .. } => ExprKind::Is {
                expr: bx(self, expr),
                variant: variant.clone(),
            },
            H::If { cond, then, els } => ExprKind::If {
                cond: bx(self, cond),
                then: bx(self, then),
                els: bx(self, els),
            },
            H::Field { expr, name, safe } => ExprKind::Field {
                expr: bx(self, expr),
                name: name.clone(),
                safe: *safe,
            },
            H::Index { expr, key } => ExprKind::Lookup {
                map: bx(self, expr),
                key: bx(self, key),
            },
            H::Call { def, args, .. } => {
                let reads = matches!(&self.p.def(*def).kind, DefKind::Fn(f) if f.reads_state);
                if !matches!(self.p.def(*def).kind, DefKind::Fn(_)) || reads {
                    self.cant(
                        m,
                        e.span,
                        "a call that reads state or runs an action".into(),
                    );
                    return mk(ExprKind::Null);
                }
                ExprKind::Call {
                    path: self.path(*def),
                    args: args.iter().map(|a| self.expr(m, a)).collect(),
                }
            }
            H::Construct { def, variant, args } => ExprKind::Construct {
                path: self.path(*def),
                variant: variant.clone(),
                args: args.iter().map(|a| self.expr(m, a)).collect(),
            },
            H::Builtin { op, receiver, args } => {
                if *op == hir::Builtin::Each {
                    self.cant(m, e.span, "`.each`".into());
                    return mk(ExprKind::Null);
                }
                ExprKind::Builtin {
                    op: *op,
                    receiver: receiver.as_ref().map(|r| bx(self, r)),
                    args: args.iter().map(|a| self.expr(m, a)).collect(),
                }
            }
            H::Lambda { params, body } => ExprKind::Lambda {
                params: params.clone(),
                body: bx(self, body),
            },
            H::State { .. } => {
                self.cant(m, e.span, "state outside an action".into());
                ExprKind::Null
            }
            H::When { .. } | H::Eventually { .. } | H::Variant { .. } | H::Error => match &e.kind {
                H::Variant { ty: def, variant } => ExprKind::Construct {
                    path: self.path(*def),
                    variant: Some(variant.clone()),
                    args: Vec::new(),
                },
                _ => {
                    self.cant(m, e.span, "this expression".into());
                    ExprKind::Null
                }
            },
        };
        mk(kind)
    }
}

/// Bounds one fact gives `it`: `it >= 0`, `it < 100`, `0 <= it`.
/// The bounds a list of refinement facts puts on a whole number.
pub(crate) fn fact_bounds_of(facts: &[&hir::Expr]) -> (Option<i128>, Option<i128>) {
    let b = facts
        .iter()
        .fold(Bounds::none(), |b, f| b.and(fact_bounds(f)));
    (b.lo, b.hi)
}

fn fact_bounds(f: &hir::Expr) -> Bounds {
    use hir::BinaryOp as B;
    let H::Binary { op, lhs, rhs } = &f.kind else {
        return Bounds::none();
    };
    if *op == B::And {
        return fact_bounds(lhs).and(fact_bounds(rhs));
    }
    let lit = |e: &hir::Expr| -> Option<i128> {
        match &e.kind {
            H::Int(s) => s.replace('_', "").parse().ok(),
            H::Unary {
                op: hir::UnaryOp::Neg,
                expr,
            } => match &expr.kind {
                H::Int(s) => s.replace('_', "").parse::<i128>().ok().map(|n| -n),
                _ => None,
            },
            _ => None,
        }
    };
    let is_it = |e: &hir::Expr| matches!(e.kind, H::It);
    // normalise to `it OP n`
    let (op, n) = if is_it(lhs) {
        match lit(rhs) {
            Some(n) => (*op, n),
            None => return Bounds::none(),
        }
    } else if is_it(rhs) {
        let flipped = match op {
            B::Lt => B::Gt,
            B::Le => B::Ge,
            B::Gt => B::Lt,
            B::Ge => B::Le,
            o => *o,
        };
        match lit(lhs) {
            Some(n) => (flipped, n),
            None => return Bounds::none(),
        }
    } else {
        return Bounds::none();
    };
    match op {
        B::Ge => Bounds {
            lo: Some(n),
            hi: None,
        },
        B::Gt => Bounds {
            lo: Some(n + 1),
            hi: None,
        },
        B::Le => Bounds {
            lo: None,
            hi: Some(n),
        },
        B::Lt => Bounds {
            lo: None,
            hi: Some(n - 1),
        },
        B::Eq => Bounds {
            lo: Some(n),
            hi: Some(n),
        },
        _ => Bounds::none(),
    }
}

/// Visit an expression and everything inside it.
fn walk(e: &hir::Expr, f: &mut dyn FnMut(&hir::Expr)) {
    f(e);
    match &e.kind {
        H::Duration { count, .. } => walk(count, f),
        H::Unary { expr, .. }
        | H::Is { expr, .. }
        | H::Field { expr, .. }
        | H::Lambda { body: expr, .. } => walk(expr, f),
        H::Binary { lhs, rhs, .. } => {
            walk(lhs, f);
            walk(rhs, f);
        }
        H::If { cond, then, els } => {
            walk(cond, f);
            walk(then, f);
            walk(els, f);
        }
        H::When { error, cond } => {
            walk(error, f);
            walk(cond, f);
        }
        H::Index { expr, key } => {
            walk(expr, f);
            walk(key, f);
        }
        H::Call { args, .. } | H::Construct { args, .. } => args.iter().for_each(|a| walk(a, f)),
        H::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                walk(r, f);
            }
            args.iter().for_each(|a| walk(a, f));
        }
        H::Eventually { cond, within } => {
            walk(cond, f);
            walk(within, f);
        }
        _ => {}
    }
}
