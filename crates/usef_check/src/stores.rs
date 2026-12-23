//! Store blocks: where each state lives, and the rules that span them.

use std::collections::HashMap;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, ExprKind, Fit, ModuleId, ObligationKind, Ty};
use usef_span::Span;
use usef_syntax::ast::{self, DeclKind};

use crate::codes::*;
use crate::collect::unquote;
use crate::expr::{Cx, Place};
use crate::{Checker, UsesOf};

/// What a store block must say, from the type of its state.
enum Shape {
    /// A map of records: `key` and one line per field.
    Records { key: Ty, fields: Vec<(String, Ty)> },
    /// A map of plain values: `key` and `value`.
    Values { key: Ty, value: Ty },
    /// A set: `key` only.
    Keys { key: Ty },
    /// A single value: `value` only.
    Single { value: Ty },
}

impl<'p> Checker<'p> {
    pub(crate) fn stores(&mut self) {
        let mut places: HashMap<(ModuleId, DefId, Vec<String>), (Span, usef_span::FileId)> =
            HashMap::new();
        for d in self.def_ids() {
            let DeclKind::Store(s) = &self.decl(d).kind else {
                continue;
            };
            self.enter(d.module);
            self.store(d, s, &mut places);
        }
        self.one_store_per_action();
    }

    fn store(
        &mut self,
        d: DefId,
        s: &'p ast::StoreDecl,
        places: &mut HashMap<(ModuleId, DefId, Vec<String>), (Span, usef_span::FileId)>,
    ) {
        let m = d.module;
        // the state it stores, right above it
        let state = self
            .info(m)
            .values
            .get(&s.state.text)
            .copied()
            .map(|i| DefId {
                module: m,
                index: i,
            });
        let state = match state.map(|x| (x, &self.program.def(x).kind)) {
            Some((x, DefKind::State(_))) => x,
            _ => {
                self.report(
                    Diagnostic::error(
                        STORE_STATE,
                        format!("this module has no state `{}`", s.state.text),
                    )
                    .primary(s.state.span, "not state of this module"),
                );
                return;
            }
        };
        if d.index == 0
            || (DefId {
                module: m,
                index: d.index - 1,
            }) != state
        {
            let ss = self.program.def(state).span;
            self.report(
                Diagnostic::error(
                    STORE_PLACEMENT,
                    "a store block goes right under the state it stores",
                )
                .primary(s.state.span, "move this block")
                .secondary(ss, "under this state"),
            );
        }
        if let DefKind::State(st) = &self.program.def(state).kind
            && let Some(other) = st.store
        {
            let os = self.decl(other).span;
            self.report(
                Diagnostic::error(
                    STORE_STATE,
                    format!("`{}` already has a store", s.state.text),
                )
                .primary(s.state.span, "a second store")
                .secondary(os, "the first one"),
            );
            return;
        }
        let state_ty = match &self.program.def(state).kind {
            DefKind::State(st) => st.ty.clone(),
            _ => Ty::Error,
        };

        // the storage module and its place
        let Some(provider) = self.module_alias(UsesOf::Module(m), &s.place.module) else {
            return;
        };
        if self.program.module(provider).kind != hir::ModuleKind::External {
            let p = self.program.module(provider).path.clone();
            self.report(
                Diagnostic::error(STORE_PROVIDER, format!("`{p}` is not a storage module"))
                    .primary(
                        s.place.module.span,
                        "a storage module is an `external module`",
                    ),
            );
            return;
        }
        let place = match self.info(provider).values.get(&s.place.name.text).copied() {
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
        self.check_visible(place, s.place.name.span);
        if !matches!(self.program.def(place).kind, DefKind::Fn(_)) {
            self.report(
                Diagnostic::error(
                    STORE_PROVIDER,
                    format!("`{}` is not a place function", s.place.name.text),
                )
                .primary(
                    s.place.name.span,
                    "a place is a function such as `table(\"todos\")`",
                ),
            );
            return;
        }
        let mut args = Vec::new();
        for a in &s.args {
            match &a.kind {
                ast::ExprKind::String(t) => args.push(unquote(t)),
                _ => self.report(
                    Diagnostic::error(STORE_PROVIDER, "a place name is a string literal")
                        .primary(a.span, "write the name in quotes"),
                ),
            }
        }
        let mut cx = Cx::new(d, Place::Store);
        cx.provider = Some(provider);
        let arg_refs: Vec<&'p ast::Expr> = s.args.iter().collect();
        let _ = self.call_def(
            &mut cx,
            place,
            hir::StateView::Current,
            arg_refs,
            s.place.span,
            None,
        );
        let key = (provider, place, args.clone());
        if args.len() == s.args.len() {
            if let Some((first, file)) = places.get(&key) {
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
                places.insert(key, (s.place.span, self.file));
            }
        }

        // the items
        let shape = match self.base(&state_ty) {
            Ty::Map(k, v) => match self.record_fields(&v) {
                Some(fields) if self.variants_of(&v).is_none() => {
                    Shape::Records { key: *k, fields }
                }
                _ => Shape::Values { key: *k, value: *v },
            },
            Ty::Set(k) => Shape::Keys { key: *k },
            t if t.is_unknown() => return,
            _ => Shape::Single {
                value: state_ty.clone(),
            },
        };
        let mut wanted: Vec<(String, Ty)> = match &shape {
            Shape::Records { key, fields } => {
                let mut w = vec![("key".to_string(), key.clone())];
                w.extend(fields.iter().cloned());
                w
            }
            Shape::Values { key, value } => {
                vec![("key".into(), key.clone()), ("value".into(), value.clone())]
            }
            Shape::Keys { key } => vec![("key".into(), key.clone())],
            Shape::Single { value } => vec![("value".into(), value.clone())],
        };
        let key_ty = match &shape {
            Shape::Records { key, .. } | Shape::Values { key, .. } | Shape::Keys { key } => {
                Some(key.clone())
            }
            Shape::Single { .. } => None,
        };
        let column = self
            .info(provider)
            .types
            .get("Column")
            .copied()
            .map(|i| DefId {
                module: provider,
                index: i,
            });
        if let Some(column) = column
            && !self.storage_shape(provider, column, s.place.module.span)
        {
            return;
        }
        let mut items: Vec<hir::StoreItem> = Vec::new();
        let mut done: Vec<String> = Vec::new();
        for item in &s.items {
            let n = item.name.text.as_str();
            if done.iter().any(|x| x == n) {
                self.report(
                    Diagnostic::error(STORE_SHAPE, format!("`{n}` is stored twice"))
                        .primary(item.name.span, "every field is stored exactly once"),
                );
                continue;
            }
            let Some(pos) = wanted.iter().position(|(w, _)| w == n) else {
                let what = match &shape {
                    Shape::Records { .. } => {
                        let names: Vec<&str> = wanted.iter().map(|(w, _)| w.as_str()).collect();
                        format!("this store has the lines: {}", names.join(", "))
                    }
                    Shape::Values { .. } => {
                        "a map of plain values is stored with `key` and `value`".to_string()
                    }
                    Shape::Keys { .. } => "a set is stored with `key` only".to_string(),
                    Shape::Single { .. } => {
                        "a single value is stored with `value` only".to_string()
                    }
                };
                self.report(
                    Diagnostic::error(STORE_SHAPE, format!("`{n}` has no place in this store"))
                        .primary(item.name.span, "not a field of the stored value")
                        .note(what),
                );
                continue;
            };
            let (_, target) = wanted.remove(pos);
            done.push(n.to_string());
            let mut cx = Cx::new(d, Place::Store);
            cx.provider = Some(provider);
            // `id = key`: the field is the map key
            if let ast::ExprKind::Name(k) = &item.expr.kind
                && k == "key"
                && n != "key"
            {
                let kt = key_ty.clone().unwrap_or(Ty::Error);
                if !self.comparable(&kt, &target) {
                    let (a, b) = (self.show(&target), self.show(&kt));
                    self.report(
                        Diagnostic::error(
                            STORE_COLUMN,
                            format!("`{n}` is `{a}`, but the key is `{b}`"),
                        )
                        .primary(item.span, "can't be the key"),
                    );
                }
                let x = hir::Expr {
                    kind: ExprKind::Var("key".into()),
                    ty: kt,
                    span: item.expr.span,
                };
                items.push(hir::StoreItem {
                    name: n.to_string(),
                    expr: x,
                    span: item.span,
                });
                continue;
            }
            let Some(column) = column else {
                let p = self.program.module(provider).path.clone();
                self.report(
                    Diagnostic::error(STORE_PROVIDER, format!("`{p}` has no `Column<T>` type"))
                        .primary(
                            s.place.module.span,
                            "every storage module declares `Column<T>`",
                        ),
                );
                return;
            };
            let expected = Ty::Named {
                def: column,
                args: vec![target.clone()],
            };
            let x = self.expr(&mut cx, &item.expr, Some(&expected));
            self.column_fits(&cx, n, &x, &target, column, item.span);
            items.push(hir::StoreItem {
                name: n.to_string(),
                expr: x,
                span: item.span,
            });
        }
        if !wanted.is_empty() {
            let names: Vec<String> = wanted.iter().map(|(w, _)| format!("`{w}`")).collect();
            self.report(
                Diagnostic::error(STORE_SHAPE, format!("this store doesn't say where {} {} stored", names.join(", "), if names.len() == 1 { "is" } else { "are" }))
                    .primary(s.state.span, "incomplete")
                    .note("every field is stored exactly once; a field equal to the key is written `id = key`"),
            );
        }
        self.def_mut(d).kind = DefKind::Store(hir::StoreDef {
            state,
            provider,
            place,
            args,
            items,
        });
        if let DefKind::State(st) = &mut self.def_mut(state).kind {
            st.store = Some(d);
        }
    }

    /// The storage module offers what a store block uses, by shape and
    /// never by name: `pub fn write<T>(c: Column<T>, v: T): Cell` and
    /// `pub fn read<T>(c: Column<T>, cell: Cell): T?`, `Cell` being any
    /// type of its own. Reports what is missing.
    fn storage_shape(&mut self, provider: ModuleId, column: DefId, at: Span) -> bool {
        let path = self.program.module(provider).path.clone();
        let mut cell: Option<Ty> = None;
        for (name, want) in [
            ("write", "pub fn write<T>(c: Column<T>, v: T): Cell"),
            ("read", "pub fn read<T>(c: Column<T>, cell: Cell): T?"),
        ] {
            let def = self.info(provider).values.get(name).map(|&i| DefId {
                module: provider,
                index: i,
            });
            let fits = def.is_some_and(|d| {
                let def = self.program.def(d);
                let DefKind::Fn(f) = &def.kind else {
                    return false;
                };
                let is_t = |t: &Ty| matches!(t, Ty::Param { index: 0, .. });
                let is_col = |t: &Ty| {
                    matches!(t, Ty::Named { def, args } if *def == column && args.len() == 1 && is_t(&args[0]))
                };
                if !def.is_pub || f.type_params.len() != 1 || f.params.len() != 2 {
                    return false;
                }
                if !is_col(&f.params[0].ty) {
                    return false;
                }
                let (c, ok) = if name == "write" {
                    (f.ret.clone(), is_t(&f.params[1].ty))
                } else {
                    (
                        f.params[1].ty.clone(),
                        matches!(&f.ret, Ty::Optional(x) if is_t(x)),
                    )
                };
                let same = cell.as_ref().is_none_or(|x| *x == c);
                cell.get_or_insert(c);
                ok && same
            });
            if !fits {
                self.report(
                    Diagnostic::error(
                        STORE_PROVIDER,
                        format!("{path} can't be used in a store block: it has no `{want}`"),
                    )
                    .primary(at, "not a storage module")
                    .note("a store block works with any external module that has `pub type Column<T>`, `pub fn write` and `pub fn read`"),
                );
                return false;
            }
        }
        true
    }

    /// The field's type fits its column type.
    fn column_fits(
        &mut self,
        cx: &Cx,
        n: &str,
        x: &hir::Expr,
        target: &Ty,
        column: DefId,
        span: Span,
    ) {
        if x.ty.is_unknown() {
            return;
        }
        let mut bind = vec![None];
        let pattern = Ty::Named {
            def: column,
            args: vec![Ty::Param {
                index: 0,
                name: "T".into(),
            }],
        };
        self.unify(&pattern, &x.ty, &mut bind);
        let is_column = matches!(&x.ty, Ty::Named { def, .. } if *def == column);
        let Some(col) = bind[0].clone().filter(|_| is_column) else {
            let h = self.show(&x.ty);
            self.report(
                Diagnostic::error(
                    STORE_COLUMN,
                    format!("`{n}` needs a column type, but this is `{h}`"),
                )
                .primary(x.span, "not a column")
                .note("write a column type of the storage module, such as `text(\"title\")`"),
            );
            return;
        };
        if col.is_unknown() {
            return;
        }
        let (t, c) = (self.show(target), self.show(&col));
        if col.is_optional() && !target.is_optional() {
            self.report(
                Diagnostic::error(
                    STORE_COLUMN,
                    format!("`{n}` is never null, so its column isn't nullable"),
                )
                .primary(x.span, format!("drop `nullable(...)`; `{n}` is `{t}`")),
            );
            return;
        }
        match self.fits(target, &col) {
            Fit::Yes => {}
            Fit::IfProven { non_null: true, .. } => {
                self.report(
                    Diagnostic::error(
                        STORE_COLUMN,
                        format!("`{n}` may be null, but its column can't hold null"),
                    )
                    .primary(x.span, format!("`{n}` is `{t}`"))
                    .note("wrap the column type in `nullable(...)`"),
                );
            }
            Fit::IfProven { .. } => {
                let mut cx2 = Cx::new(cx.def, Place::Store);
                cx2.module = cx.module;
                self.obligation(&cx2, ObligationKind::Fits(col), span);
            }
            Fit::No => {
                self.report(
                    Diagnostic::error(
                        STORE_COLUMN,
                        format!("`{n}` is `{t}`, which doesn't fit the column type `{c}`"),
                    )
                    .primary(x.span, format!("holds `{c}`")),
                );
            }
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
                if let DefKind::State(st) = &self.program.def(r).kind
                    && let Some(store) = st.store
                    && let DefKind::Store(sd) = &self.program.def(store).kind
                    && !providers.contains(&sd.provider)
                {
                    providers.push(sd.provider);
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
