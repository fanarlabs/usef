//! Types: resolving written types, and how one type fits another.

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, Fit, ModuleId, Program, Ty, TypeBody};
use usef_syntax::ast;

use crate::codes::*;
use crate::{Checker, PendingRefinement, RefinementOf, UsesOf};

/// What a type name refers to.
pub(crate) enum TypeRef {
    Builtin(&'static str),
    Param(u32, String),
    Def(DefId),
}

/// A number type, after aliases and refinements are taken off.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Num {
    Int,
    Decimal,
}

impl<'p> Checker<'p> {
    /// Resolve generic parameters; each bound may name the ones before it.
    pub(crate) fn type_params(
        &mut self,
        m: ModuleId,
        tps: &'p [ast::TypeParam],
    ) -> Vec<hir::TypeParam> {
        let mut out: Vec<hir::TypeParam> = Vec::new();
        for tp in tps {
            if out.iter().any(|p| p.name == tp.name.text) {
                self.report(
                    Diagnostic::error(
                        DUPLICATE_NAME,
                        format!("two type parameters are called `{}`", tp.name.text),
                    )
                    .primary(tp.name.span, "rename one"),
                );
            }
            let bound = tp
                .bound
                .as_ref()
                .map(|b| self.resolve_type(m, &out.clone(), b));
            out.push(hir::TypeParam {
                name: tp.name.text.clone(),
                bound,
            });
        }
        out
    }

    /// Resolve a written type. A refinement written in place, such as
    /// `String { it.length <= 200 }`, gets an entry in the module's
    /// refinements; its facts are checked later.
    pub(crate) fn resolve_type(
        &mut self,
        m: ModuleId,
        tps: &[hir::TypeParam],
        t: &'p ast::Type,
    ) -> Ty {
        let base = self.resolve_atom(m, tps, &t.atom, t.span);
        match &t.suffix {
            ast::TypeSuffix::None => base,
            ast::TypeSuffix::Optional => base.optional(),
            ast::TypeSuffix::Refined(facts) => {
                let module = &mut self.program.modules[m.0 as usize];
                let index = module.refinements.len() as u32;
                module
                    .refinements
                    .push(hir::Refinement { facts: Vec::new() });
                self.pending.push(PendingRefinement {
                    target: RefinementOf::Inline(m, index),
                    base: base.clone(),
                    facts,
                    def: self.sig_def,
                    tparams: tps.to_vec(),
                });
                Ty::Refined {
                    base: Box::new(base),
                    module: m,
                    index,
                }
            }
        }
    }

    /// The type without its suffix.
    pub(crate) fn resolve_atom(
        &mut self,
        m: ModuleId,
        tps: &[hir::TypeParam],
        atom: &'p ast::TypeAtom,
        span: usef_span::Span,
    ) -> Ty {
        match atom {
            ast::TypeAtom::Structural(fields) => {
                let mut out: Vec<(String, Ty)> = Vec::new();
                for f in fields {
                    if out.iter().any(|(n, _)| *n == f.name.text) {
                        self.report(
                            Diagnostic::error(
                                DUPLICATE_NAME,
                                format!("the field `{}` is written twice", f.name.text),
                            )
                            .primary(f.name.span, "again here"),
                        );
                        continue;
                    }
                    let ty = self.resolve_type(m, tps, &f.ty);
                    out.push((f.name.text.clone(), ty));
                }
                Ty::Record(out)
            }
            ast::TypeAtom::Named { path, args } => {
                let Some(r) = self.resolve_type_path(m, tps, path) else {
                    return Ty::Error;
                };
                let args: Vec<Ty> = args.iter().map(|a| self.resolve_type(m, tps, a)).collect();
                self.apply_type_args(r, args, path, span)
            }
        }
    }

    fn apply_type_args(
        &mut self,
        r: TypeRef,
        args: Vec<Ty>,
        path: &ast::Path,
        span: usef_span::Span,
    ) -> Ty {
        let name = path_text(path);
        let want = match &r {
            TypeRef::Builtin("List" | "Set") => 1,
            TypeRef::Builtin("Map") => 2,
            TypeRef::Builtin(_) | TypeRef::Param(..) => 0,
            TypeRef::Def(d) => self.type_param_count(*d),
        };
        if args.len() != want {
            let msg = match want {
                0 => format!("`{name}` takes no type arguments"),
                1 => format!("`{name}` takes one type argument"),
                n => format!("`{name}` takes {n} type arguments"),
            };
            self.report(
                Diagnostic::error(TYPE_ARGS, msg).primary(span, format!("{} given", args.len())),
            );
            return Ty::Error;
        }
        let mut args = args.into_iter();
        match r {
            TypeRef::Builtin(b) => match b {
                "Int" => Ty::Int,
                "Decimal" => Ty::Decimal,
                "String" => Ty::String,
                "Bool" => Ty::Bool,
                "Id" => Ty::Id,
                "Time" => Ty::Time,
                "Duration" => Ty::Duration,
                "List" => Ty::List(Box::new(args.next().unwrap())),
                "Set" => Ty::Set(Box::new(args.next().unwrap())),
                "Map" => {
                    let k = args.next().unwrap();
                    Ty::Map(Box::new(k), Box::new(args.next().unwrap()))
                }
                _ => Ty::Error,
            },
            TypeRef::Param(index, name) => Ty::Param { index, name },
            TypeRef::Def(def) => Ty::Named {
                def,
                args: args.collect(),
            },
        }
    }

    /// How many type parameters a type declares, read from its syntax so
    /// it works before signatures are resolved.
    fn type_param_count(&self, d: DefId) -> usize {
        match &self.decl(d).kind {
            ast::DeclKind::Type(t) => t.params.len(),
            _ => 0,
        }
    }

    pub(crate) fn resolve_type_path(
        &mut self,
        m: ModuleId,
        tps: &[hir::TypeParam],
        path: &ast::Path,
    ) -> Option<TypeRef> {
        let segs = &path.segments;
        match segs.as_slice() {
            [one] => {
                let name = one.text.as_str();
                if let Some(i) = tps.iter().position(|p| p.name == name) {
                    return Some(TypeRef::Param(i as u32, name.to_string()));
                }
                if let Some(b) = crate::collect::BUILTIN_TYPES.iter().find(|b| **b == name) {
                    return Some(TypeRef::Builtin(b));
                }
                if let Some(&i) = self.info(m).types.get(name) {
                    return Some(TypeRef::Def(DefId {
                        module: m,
                        index: i,
                    }));
                }
                let mut d = Diagnostic::error(UNKNOWN_TYPE, format!("there is no type `{name}`"))
                    .primary(one.span, "not declared in this module");
                if self.info(m).values.contains_key(name) {
                    d = d.note(format!("`{name}` is a value, not a type"));
                } else if let Some(other) = self.type_elsewhere(m, name) {
                    d = d.note(format!("did you mean `{other}.{name}`? Names from other modules are always qualified"));
                }
                self.report(d);
                None
            }
            [module, name] => {
                let target = self.module_alias(UsesOf::Module(m), module)?;
                let found = self.info(target).types.get(&name.text).copied();
                let Some(i) = found else {
                    let mpath = self.program.module(target).path.clone();
                    self.report(
                        Diagnostic::error(
                            UNKNOWN_TYPE,
                            format!("`{mpath}` has no type `{}`", name.text),
                        )
                        .primary(name.span, "not found"),
                    );
                    return None;
                };
                let def = DefId {
                    module: target,
                    index: i,
                };
                self.check_visible(def, path.span);
                Some(TypeRef::Def(def))
            }
            _ => {
                self.report(
                    Diagnostic::error(UNKNOWN_TYPE, format!("`{}` is not a type", path_text(path)))
                        .primary(path.span, "a type is `Name` or `Module.Name`"),
                );
                None
            }
        }
    }

    /// Find a module by its name in a use list, reporting when it isn't
    /// there. `None` when there is no such module (already reported).
    pub(crate) fn module_alias(&mut self, uses: UsesOf, name: &ast::Ident) -> Option<ModuleId> {
        match self.alias(uses, &name.text) {
            Some(m) => m,
            None => {
                let mut d = Diagnostic::error(
                    NOT_IN_USE_LIST,
                    format!("`{}` isn't in this file's use list", name.text),
                )
                .primary(name.span, "not used by this file");
                if let Some(hint) = self.use_hint(&name.text) {
                    d = d.note(hint);
                }
                self.report(d);
                None
            }
        }
    }

    /// Report a reference to another module's private declaration.
    pub(crate) fn check_visible(&mut self, def: DefId, span: usef_span::Span) {
        let d = self.program.def(def);
        if d.is_pub {
            return;
        }
        let what = d.kind.describe();
        let name = self.program.qualified_name(def);
        let note = match d.kind {
            DefKind::State(_) => {
                "state is always private; other modules read it through a `pub fn`"
            }
            _ => "only `pub` declarations can be used from other modules",
        };
        self.report(
            Diagnostic::error(
                PRIVATE,
                format!("the {what} `{name}` is private to its module"),
            )
            .primary(span, "not visible here")
            .note(note),
        );
    }

    fn type_elsewhere(&self, m: ModuleId, name: &str) -> Option<String> {
        self.info(m)
            .uses
            .iter()
            .filter_map(|u| u.module.map(|t| (u, t)))
            .find(|(_, t)| self.info(*t).types.contains_key(name))
            .map(|(u, _)| u.alias.clone())
    }

    // ---- looking through aliases

    pub(crate) fn type_def(&self, d: DefId) -> Option<&hir::TypeDef> {
        match &self.program.def(d).kind {
            DefKind::Type(t) => Some(t),
            _ => None,
        }
    }

    /// One alias or refinement less: `Qty` gives `Int`, `String { .. }`
    /// gives `String`. `None` for anything else.
    pub(crate) fn unwrap_once(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Refined { base, .. } => Some((**base).clone()),
            Ty::Named { def, args } => match &self.type_def(*def)?.body {
                TypeBody::Alias { ty, .. } => Some(ty.subst(args)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether the type itself carries a refinement (not one further down
    /// its chain of aliases).
    pub(crate) fn is_refined(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Refined { .. } => true,
            Ty::Named { def, .. } => matches!(
                self.type_def(*def).map(|t| &t.body),
                Some(TypeBody::Alias {
                    refinement: Some(_),
                    ..
                })
            ),
            _ => false,
        }
    }

    /// The type with every alias and refinement on the outside taken off.
    /// An optional stays optional.
    pub(crate) fn base(&self, ty: &Ty) -> Ty {
        let mut t = ty.clone();
        for _ in 0..64 {
            match t {
                Ty::Optional(inner) => return self.base(&inner).optional(),
                _ => match self.unwrap_once(&t) {
                    Some(next) => t = next,
                    None => return t,
                },
            }
        }
        Ty::Error
    }

    pub(crate) fn num(&self, ty: &Ty) -> Option<Num> {
        match self.base(ty) {
            Ty::Int => Some(Num::Int),
            Ty::Decimal => Some(Num::Decimal),
            _ => None,
        }
    }

    /// The fields of a record value: a record type, a structural type, an
    /// error, or a type parameter bounded by one.
    pub(crate) fn record_fields(&self, ty: &Ty) -> Option<Vec<(String, Ty)>> {
        match self.base(ty) {
            Ty::Record(fs) => Some(fs),
            Ty::Named { def, args } => match &self.program.def(def).kind {
                DefKind::Type(t) => match &t.body {
                    TypeBody::Record { fields, .. } => Some(
                        fields
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.subst(&args)))
                            .collect(),
                    ),
                    _ => None,
                },
                DefKind::Error(e) => Some(
                    e.fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect(),
                ),
                _ => None,
            },
            Ty::Param { index, .. } => {
                let bound = self.cur_tparams.get(index as usize)?.bound.clone()?;
                self.record_fields(&bound)
            }
            _ => None,
        }
    }

    /// The variants of a type with variants.
    pub(crate) fn variants_of(&self, ty: &Ty) -> Option<(DefId, &Vec<hir::Variant>, Vec<Ty>)> {
        match self.base(ty) {
            Ty::Named { def, args } => match &self.type_def(def)?.body {
                TypeBody::Variants(vs) => Some((def, vs, args)),
                _ => None,
            },
            _ => None,
        }
    }

    /// The error declaration a type names, if it is an error (or an
    /// optional one).
    pub(crate) fn error_def(&self, ty: &Ty) -> Option<DefId> {
        match self.base(ty).non_null() {
            Ty::Named { def, .. } if matches!(self.program.def(*def).kind, DefKind::Error(_)) => {
                Some(*def)
            }
            _ => None,
        }
    }

    // ---- fitting

    /// How a value of type `from` fits where `to` is expected.
    pub(crate) fn fits(&self, from: &Ty, to: &Ty) -> Fit {
        self.fits_depth(from, to, 0)
    }

    fn fits_depth(&self, from: &Ty, to: &Ty, depth: u32) -> Fit {
        if depth > 64 {
            return Fit::Yes;
        }
        let d = depth + 1;
        if from.is_unknown() || to.is_unknown() || from == to {
            return Fit::Yes;
        }
        if let Ty::Optional(t) = to {
            return match from {
                Ty::Null => Fit::Yes,
                Ty::Optional(f) => self.fits_depth(f, t, d),
                _ => self.fits_depth(from, t, d),
            };
        }
        if *from == Ty::Null {
            return Fit::No;
        }
        if let Ty::Optional(f) = from {
            return self.fits_depth(f, to, d).and(Fit::IfProven {
                non_null: true,
                refined: false,
            });
        }
        // a plain alias is another name: look through it
        if !self.is_refined(to)
            && let Some(next) = self.unwrap_once(to)
        {
            return self.fits_depth(from, &next, d);
        }
        if self.is_refined(to) {
            // a value of a narrower type already meets the refinement
            let mut chain = from.clone();
            for _ in 0..64 {
                match self.unwrap_once(&chain) {
                    Some(next) => {
                        if next == *to {
                            return Fit::Yes;
                        }
                        chain = next;
                    }
                    None => break,
                }
            }
            let base = self.unwrap_once(to).unwrap_or(Ty::Error);
            return self.fits_depth(from, &base, d).and(Fit::IfProven {
                non_null: false,
                refined: true,
            });
        }
        if let Some(next) = self.unwrap_once(from) {
            return self.fits_depth(&next, to, d);
        }
        match (from, to) {
            (Ty::Int, Ty::Decimal) => Fit::Yes,
            (Ty::List(a), Ty::List(b)) | (Ty::Set(a), Ty::Set(b)) => self.fits_depth(a, b, d),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => {
                self.fits_depth(k1, k2, d).and(self.fits_depth(v1, v2, d))
            }
            (Ty::Named { def: d1, args: a1 }, Ty::Named { def: d2, args: a2 }) if d1 == d2 => a1
                .iter()
                .zip(a2)
                .fold(Fit::Yes, |acc, (x, y)| acc.and(self.fits_depth(x, y, d))),
            (_, Ty::Record(want)) => {
                let Some(have) = self.record_fields(from) else {
                    return Fit::No;
                };
                let mut fit = Fit::Yes;
                for (name, ty) in want {
                    match have.iter().find(|(n, _)| n == name) {
                        Some((_, t)) => fit = fit.and(self.fits_depth(t, ty, d)),
                        None => return Fit::No,
                    }
                }
                fit
            }
            (Ty::Param { index, .. }, _) => match self
                .cur_tparams
                .get(*index as usize)
                .and_then(|p| p.bound.clone())
            {
                Some(bound) => self.fits_depth(&bound, to, d),
                None => Fit::No,
            },
            _ => Fit::No,
        }
    }

    /// One type both fit, as for the branches of an `if`.
    pub(crate) fn join(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if a.is_unknown() {
            return Some(b.clone());
        }
        if b.is_unknown() {
            return Some(a.clone());
        }
        if a.is_optional() || b.is_optional() {
            return match (a, b) {
                (Ty::Null, Ty::Null) => Some(Ty::Null),
                (Ty::Null, t) | (t, Ty::Null) => Some(t.clone().optional()),
                _ => self.join(a.non_null(), b.non_null()).map(Ty::optional),
            };
        }
        if self.fits(a, b) == Fit::Yes {
            Some(b.clone())
        } else if self.fits(b, a) == Fit::Yes {
            Some(a.clone())
        } else if !self.fits(a, b).is_no() {
            Some(self.base(b))
        } else if !self.fits(b, a).is_no() {
            Some(self.base(a))
        } else {
            None
        }
    }

    /// Whether `==` can compare the two.
    pub(crate) fn comparable(&self, a: &Ty, b: &Ty) -> bool {
        if *a == Ty::Null || *b == Ty::Null {
            return true;
        }
        let (a, b) = (a.non_null(), b.non_null());
        !self.fits(a, b).is_no() || !self.fits(b, a).is_no()
    }

    /// A type as messages write it: the current module's own names
    /// unqualified, other modules' names qualified.
    pub(crate) fn show(&self, ty: &Ty) -> String {
        show_ty_in(&self.program, ty, self.cur_module)
    }
}

/// A type as messages write it.
pub fn show_ty(program: &Program, ty: &Ty) -> String {
    show_ty_in(program, ty, None)
}

fn show_ty_in(program: &Program, ty: &Ty, here: Option<ModuleId>) -> String {
    let show_ty = |p: &Program, t: &Ty| show_ty_in(p, t, here);
    let list = |ts: &[Ty]| {
        ts.iter()
            .map(|t| show_ty(program, t))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        Ty::Int => "Int".into(),
        Ty::Decimal => "Decimal".into(),
        Ty::String => "String".into(),
        Ty::Bool => "Bool".into(),
        Ty::Id => "Id".into(),
        Ty::Time => "Time".into(),
        Ty::Duration => "Duration".into(),
        Ty::List(t) => format!("List<{}>", show_ty(program, t)),
        Ty::Set(t) => format!("Set<{}>", show_ty(program, t)),
        Ty::Map(k, v) => format!("Map<{}, {}>", show_ty(program, k), show_ty(program, v)),
        Ty::Optional(t) => format!("{}?", show_ty(program, t)),
        Ty::Record(fs) => {
            let fs: Vec<String> = fs
                .iter()
                .map(|(n, t)| format!("{n}: {}", show_ty(program, t)))
                .collect();
            format!("{{ {} }}", fs.join(", "))
        }
        Ty::Named { def, args } => {
            let name = if Some(def.module) == here {
                program.def(*def).name.clone()
            } else {
                program.qualified_name(*def)
            };
            if args.is_empty() {
                name
            } else {
                format!("{name}<{}>", list(args))
            }
        }
        Ty::Refined { base, .. } => format!("{} {{ ... }}", show_ty(program, base)),
        Ty::Param { name, .. } => name.clone(),
        Ty::Null => "null".into(),
        Ty::Any => "_".into(),
        Ty::Error => "?".into(),
    }
}

pub(crate) fn path_text(p: &ast::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.text.as_str())
        .collect::<Vec<_>>()
        .join(".")
}
