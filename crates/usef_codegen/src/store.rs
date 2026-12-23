//! Store blocks as conversions between a state's values and its storage
//! module's cells (see [`crate::ir::StoreDecl`]).

use usef_hir::{
    self as hir, DefId, DefKind, ExprKind as H, ModuleId, StateView, Ty, TypeBody as HBody,
};
use usef_span::Span;

use crate::ir::*;
use crate::lower::Lower;

impl Lower<'_> {
    pub(crate) fn store(&mut self, m: ModuleId, b: DefId) -> Option<StoreDecl> {
        let DefKind::Store(s) = &self.p.def(b).kind else {
            return None;
        };
        let DefKind::State(st) = &self.p.def(s.state).kind else {
            return None;
        };
        let state_ty = st.ty.clone();
        let place_fn = match &self.p.def(s.place).kind {
            DefKind::Fn(f) => f,
            _ => return None,
        };
        let place = hir::Expr {
            kind: H::Call {
                def: s.place,
                view: StateView::Current,
                type_args: Vec::new(),
                args: s
                    .args
                    .iter()
                    .map(|a| hir::Expr {
                        kind: H::String(a.clone()),
                        ty: Ty::String,
                        span: Span::at(0),
                    })
                    .collect(),
            },
            ty: place_fn.ret.clone(),
            span: Span::at(0),
        };
        let place = self.expr(m, &place);
        let shape = match self.base(&state_ty) {
            Ty::Map(k, v) => match self.base(&v) {
                Ty::Named { def, .. } if matches!(&self.p.def(def).kind, DefKind::Type(t) if matches!(t.body, HBody::Record { .. })) => {
                    StoreShape::Records {
                        key: self.ty(&k),
                        record: self.ty(&v),
                    }
                }
                _ => StoreShape::Values {
                    key: self.ty(&k),
                    value: self.ty(&v),
                },
            },
            Ty::Set(k) => StoreShape::Keys { key: self.ty(&k) },
            _ => StoreShape::Single {
                value: self.ty(&state_ty),
            },
        };
        let mut columns = Vec::new();
        let mut key_fields = Vec::new();
        for item in &s.items {
            if matches!(&item.expr.kind, H::Var(k) if k == "key") && item.name != "key" {
                key_fields.push(item.name.clone());
                continue;
            }
            // `Column<T>`: the field's type is its argument
            let ty = match &item.expr.ty {
                Ty::Named { args, .. } if args.len() == 1 => self.ty(&args[0]),
                _ => continue,
            };
            let x = self.expr(m, &item.expr);
            columns.push((item.name.clone(), ty, x));
        }
        Some(StoreDecl {
            provider: self.p.module(s.provider).path.clone(),
            place,
            shape,
            columns,
            key_fields,
            tables: self.tables(s.provider, &place_fn.ret),
        })
    }

    /// The storage module keeps rows in tables (see `StoreDecl::tables`).
    fn tables(&self, provider: ModuleId, place: &Ty) -> bool {
        let named = |name: &str| -> Option<&hir::TypeDef> {
            self.p
                .module(provider)
                .defs
                .iter()
                .find_map(|d| match &d.kind {
                    DefKind::Type(t) if d.name == name => Some(t),
                    _ => None,
                })
        };
        let cell = self
            .p
            .module(provider)
            .defs
            .iter()
            .position(|d| d.name == "Cell")
            .map(|i| Ty::Named {
                def: DefId {
                    module: provider,
                    index: i as u32,
                },
                args: Vec::new(),
            });
        let Some(cell) = cell else { return false };
        let has_name = |t: &Ty| -> bool {
            match self.base(t) {
                Ty::Record(fs) => fs.iter().any(|(n, _)| n == "name"),
                Ty::Named { def, .. } => match &self.p.def(def).kind {
                    DefKind::Type(t) => match &t.body {
                        HBody::Record { fields, .. } => fields.iter().any(|f| f.name == "name"),
                        HBody::Alias { ty, .. } => {
                            matches!(self.base(ty), Ty::Record(fs) if fs.iter().any(|(n, _)| n == "name"))
                        }
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            }
        };
        let rec_fields = |t: &hir::TypeDef| -> Vec<(String, Ty)> {
            match &t.body {
                HBody::Record { fields, .. } => fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect(),
                HBody::Alias { ty, .. } => match self.base(ty) {
                    Ty::Record(fs) => fs,
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            }
        };
        let ref_ok = named("Ref").is_some_and(|t| {
            let fs = rec_fields(t);
            fs.iter().any(|(n, _)| n == "table") && fs.iter().any(|(n, t)| n == "key" && *t == cell)
        });
        let row_ok = named("Row").is_some_and(|t| match &t.body {
            HBody::Alias { ty, .. } => matches!(self.base(ty), Ty::Map(_, v) if *v == cell),
            _ => false,
        });
        let column_ok =
            named("Column").is_some_and(|t| rec_fields(t).iter().any(|(n, _)| n == "name"));
        ref_ok && row_ok && column_ok && has_name(place)
    }
}

impl Lower<'_> {
    /// `t` with aliases unfolded, refinements dropped.
    fn base(&self, t: &Ty) -> Ty {
        let mut t = t.clone();
        for _ in 0..32 {
            match &t {
                Ty::Named { def, .. } => match &self.p.def(*def).kind {
                    DefKind::Type(d) => match &d.body {
                        HBody::Alias { ty, .. } => t = ty.clone(),
                        _ => return t,
                    },
                    _ => return t,
                },
                _ => return t,
            }
        }
        t
    }
}
