//! Phases 2 and 3 for declarations other than actions: signatures,
//! function bodies, refinements, rules and lemmas.

use std::collections::{HashMap, HashSet};

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, ModuleId, Ty, TypeBody};
use usef_span::Span;
use usef_syntax::ast::{self, DeclKind};

use crate::codes::*;
use crate::expr::{Cx, Place};
use crate::{Checker, PendingRefinement, RefinementOf};

impl<'p> Checker<'p> {
    pub(crate) fn def_ids(&self) -> Vec<DefId> {
        self.module_ids()
            .flat_map(|m| {
                (0..self.program.module(m).defs.len() as u32)
                    .map(move |index| DefId { module: m, index })
            })
            .collect()
    }

    pub(crate) fn def_mut(&mut self, d: DefId) -> &mut hir::Def {
        &mut self.program.modules[d.module.0 as usize].defs[d.index as usize]
    }

    // ---- phase 2

    pub(crate) fn signatures(&mut self) {
        for d in self.def_ids() {
            self.enter(d.module);
            self.sig_def = d;
            self.signature(d);
        }
        for d in self.def_ids() {
            self.enter(d.module);
            self.pub_rules(d);
        }
        self.alias_cycles();
    }

    fn params(
        &mut self,
        m: ModuleId,
        tps: &[hir::TypeParam],
        ps: &'p [ast::Param],
    ) -> Vec<hir::Param> {
        let mut out: Vec<hir::Param> = Vec::new();
        for p in ps {
            if out.iter().any(|q| q.name == p.name.text) {
                self.report(
                    Diagnostic::error(
                        DUPLICATE_NAME,
                        format!("two parameters are called `{}`", p.name.text),
                    )
                    .primary(p.name.span, "rename one"),
                );
            }
            let ty = self.resolve_type(m, tps, &p.ty);
            out.push(hir::Param {
                name: p.name.text.clone(),
                ty,
                span: p.span,
            });
        }
        out
    }

    fn fields(
        &mut self,
        m: ModuleId,
        tps: &[hir::TypeParam],
        fs: &'p [ast::Field],
    ) -> Vec<hir::Field> {
        let mut out: Vec<hir::Field> = Vec::new();
        for f in fs {
            if out.iter().any(|g| g.name == f.name.text) {
                self.report(
                    Diagnostic::error(
                        DUPLICATE_NAME,
                        format!("two fields are called `{}`", f.name.text),
                    )
                    .primary(f.name.span, "rename one"),
                );
                continue;
            }
            let ty = self.resolve_type(m, tps, &f.ty);
            out.push(hir::Field {
                name: f.name.text.clone(),
                ty,
                span: f.span,
            });
        }
        out
    }

    fn signature(&mut self, d: DefId) {
        let m = d.module;
        let decl = self.decl(d);
        let kind = match &decl.kind {
            DeclKind::Type(t) => {
                let params = self.type_params(m, &t.params);
                let body = match &t.body {
                    None => TypeBody::Opaque,
                    Some(ast::TypeBody::Alias(ty)) => match &ty.suffix {
                        ast::TypeSuffix::Refined(facts) => {
                            let base = self.resolve_atom(m, &params, &ty.atom, ty.span);
                            self.pending.push(PendingRefinement {
                                target: RefinementOf::Alias(d),
                                base: base.clone(),
                                facts,
                                def: d,
                                tparams: params.clone(),
                            });
                            TypeBody::Alias {
                                ty: base,
                                refinement: Some(hir::Refinement { facts: Vec::new() }),
                            }
                        }
                        _ => TypeBody::Alias {
                            ty: self.resolve_type(m, &params, ty),
                            refinement: None,
                        },
                    },
                    Some(ast::TypeBody::Record(members)) => {
                        let fs: Vec<ast::Field> = Vec::new();
                        let _ = fs;
                        let mut fields: Vec<hir::Field> = Vec::new();
                        for mem in members {
                            if let ast::Member::Field(f) = mem {
                                if fields.iter().any(|g| g.name == f.name.text) {
                                    self.report(
                                        Diagnostic::error(
                                            DUPLICATE_NAME,
                                            format!("two fields are called `{}`", f.name.text),
                                        )
                                        .primary(f.name.span, "rename one"),
                                    );
                                    continue;
                                }
                                let ty = self.resolve_type(m, &params, &f.ty);
                                fields.push(hir::Field {
                                    name: f.name.text.clone(),
                                    ty,
                                    span: f.span,
                                });
                            }
                        }
                        TypeBody::Record {
                            fields,
                            rules: Vec::new(),
                        }
                    }
                    Some(ast::TypeBody::Variants(vs)) => {
                        let mut out: Vec<hir::Variant> = Vec::new();
                        for v in vs {
                            if out.iter().any(|w| w.name == v.name.text) {
                                self.report(
                                    Diagnostic::error(
                                        DUPLICATE_NAME,
                                        format!("two variants are called `{}`", v.name.text),
                                    )
                                    .primary(v.name.span, "rename one"),
                                );
                                continue;
                            }
                            let fields = v.fields.as_ref().map(|fs| self.fields(m, &params, fs));
                            out.push(hir::Variant {
                                name: v.name.text.clone(),
                                fields,
                                span: v.span,
                            });
                        }
                        TypeBody::Variants(out)
                    }
                };
                DefKind::Type(hir::TypeDef { params, body })
            }
            DeclKind::Error(e) => DefKind::Error(hir::ErrorDef {
                fields: self.fields(m, &[], &e.fields),
            }),
            DeclKind::State(s) => DefKind::State(hir::StateDef {
                ty: self.resolve_type(m, &[], &s.ty),
                stores: Vec::new(),
            }),
            DeclKind::Fn(f) => {
                let type_params = self.type_params(m, &f.type_params);
                let params = self.params(m, &type_params, &f.params);
                let ret = self.resolve_type(m, &type_params, &f.ret);
                DefKind::Fn(hir::FnDef {
                    type_params,
                    params,
                    ret,
                    body: None,
                    reads_state: false,
                })
            }
            DeclKind::Lemma(l) => {
                let type_params = self.type_params(m, &l.type_params);
                let params = match &l.params {
                    Some(ps) => self.params(m, &type_params, ps),
                    None => Vec::new(),
                };
                let span = l.name.span;
                DefKind::Lemma(hir::LemmaDef {
                    type_params,
                    params,
                    body: crate::collect::error_expr(span),
                })
            }
            DeclKind::Action(a) => {
                let params = self.params(m, &[], &a.params);
                let result = a.result.as_ref().map(|r| {
                    let ty = self.resolve_type(m, &[], &r.ty);
                    hir::Param {
                        name: r.name.text.clone(),
                        ty,
                        span: r.span,
                    }
                });
                if let Some(r) = &result
                    && params.iter().any(|p| p.name == r.name)
                {
                    self.report(
                        Diagnostic::error(
                            DUPLICATE_NAME,
                            format!("the result has the same name as a parameter, `{}`", r.name),
                        )
                        .primary(r.span, "rename one"),
                    );
                }
                let errors = self.error_list(m, &a.errors);
                DefKind::Action(hir::ActionDef {
                    params,
                    result,
                    errors,
                    locals: Vec::new(),
                    needs: None,
                    fails: None,
                    changes: None,
                    then: None,
                    auto: None,
                })
            }
            DeclKind::Auto(a) => {
                let params = self.params(m, &[], &a.params);
                DefKind::Action(hir::ActionDef {
                    params,
                    result: None,
                    errors: Vec::new(),
                    locals: Vec::new(),
                    needs: None,
                    fails: None,
                    changes: None,
                    then: None,
                    auto: Some(hir::AutoTrigger {
                        on: Vec::new(),
                        within: crate::collect::error_expr(a.name.span),
                    }),
                })
            }
            _ => return,
        };
        self.def_mut(d).kind = kind;
    }

    /// `errors A | B | M.C`: every entry is an error declaration.
    fn error_list(&mut self, m: ModuleId, paths: &'p [ast::Path]) -> Vec<DefId> {
        let mut out = Vec::new();
        for p in paths {
            let Some(crate::types::TypeRef::Def(def)) = self.resolve_type_path(m, &[], p) else {
                if p.segments.len() == 1
                    && crate::collect::BUILTIN_TYPES.contains(&p.segments[0].text.as_str())
                {
                    self.report(
                        Diagnostic::error(NOT_AN_ERROR, "only an `error` can be in an errors list")
                            .primary(p.span, "a built-in type"),
                    );
                }
                continue;
            };
            if !matches!(self.program.def(def).kind, DefKind::Error(_)) {
                let what = self.program.def(def).kind.describe();
                self.report(
                    Diagnostic::error(
                        NOT_AN_ERROR,
                        format!("`{}` is a {what}, not an error", crate::types::path_text(p)),
                    )
                    .primary(p.span, "only an `error` can be in an errors list")
                    .note("declare it with `error Name { ... }`"),
                );
                continue;
            }
            if out.contains(&def) {
                self.report(
                    Diagnostic::error(
                        DUPLICATE_NAME,
                        format!("`{}` is listed twice", crate::types::path_text(p)),
                    )
                    .primary(p.span, "listed again"),
                );
                continue;
            }
            out.push(def);
        }
        out
    }

    /// `pub` only on type, error, fn and action; and a `pub` signature
    /// names only `pub` types of its own module.
    fn pub_rules(&mut self, d: DefId) {
        let decl = self.decl(d);
        let def = self.program.def(d);
        let what = match &decl.kind {
            DeclKind::Auto(_) => {
                Some("an automatic action is never `pub`; only a system's `perform` reaches it")
            }
            DeclKind::State(_) => {
                Some("state is never `pub`; other modules read it through a `pub fn`")
            }
            DeclKind::Rule(_) => Some("a rule is never `pub`"),
            DeclKind::Lemma(_) => Some("a lemma is never `pub`"),
            DeclKind::Migration(_) => Some("a migration is never `pub`"),
            DeclKind::Store(_) => Some("a store is never `pub`"),
            _ => None,
        };
        if decl.is_pub {
            if let Some(note) = what {
                let span = def.span;
                self.report(
                    Diagnostic::error(PUB_NOT_ALLOWED, "`pub` is not allowed here")
                        .primary(span, "remove `pub`")
                        .note(note),
                );
                return;
            }
        } else {
            return;
        }
        let mut tys: Vec<(Ty, Span)> = Vec::new();
        match &def.kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Alias { ty, .. } => tys.push((ty.clone(), def.span)),
                TypeBody::Record { fields, .. } => {
                    tys.extend(fields.iter().map(|f| (f.ty.clone(), f.span)))
                }
                TypeBody::Variants(vs) => {
                    for v in vs {
                        tys.extend(v.fields.iter().flatten().map(|f| (f.ty.clone(), f.span)));
                    }
                }
                TypeBody::Opaque => {}
            },
            DefKind::Error(e) => tys.extend(e.fields.iter().map(|f| (f.ty.clone(), f.span))),
            DefKind::Fn(f) => {
                tys.extend(f.params.iter().map(|p| (p.ty.clone(), p.span)));
                tys.push((f.ret.clone(), def.span));
            }
            DefKind::Action(a) => {
                tys.extend(a.params.iter().map(|p| (p.ty.clone(), p.span)));
                tys.extend(a.result.iter().map(|p| (p.ty.clone(), p.span)));
                tys.extend(a.errors.iter().map(|e| {
                    (
                        Ty::Named {
                            def: *e,
                            args: Vec::new(),
                        },
                        def.span,
                    )
                }));
            }
            _ => {}
        }
        let mut seen = HashSet::new();
        for (ty, span) in tys {
            let mut private = Vec::new();
            self.private_names(d.module, &ty, &mut private);
            for p in private {
                if seen.insert(p) {
                    let name = self.program.def(p).name.clone();
                    let what = self.program.def(p).kind.describe();
                    let ps = self.program.def(p).span;
                    self.report(
                        Diagnostic::error(
                            PRIVATE_IN_PUB,
                            format!("this `pub` signature names the private {what} `{name}`"),
                        )
                        .primary(span, format!("uses `{name}`"))
                        .secondary(ps, "declared without `pub`")
                        .note(format!(
                            "mark `{name}` as `pub`, or keep it out of the public signature"
                        )),
                    );
                }
            }
        }
    }

    fn private_names(&self, m: ModuleId, ty: &Ty, out: &mut Vec<DefId>) {
        match ty {
            Ty::Named { def, args } => {
                if def.module == m && !self.program.def(*def).is_pub {
                    out.push(*def);
                }
                for a in args {
                    self.private_names(m, a, out);
                }
            }
            Ty::List(t) | Ty::Set(t) | Ty::Optional(t) => self.private_names(m, t, out),
            Ty::Refined { base, .. } => self.private_names(m, base, out),
            Ty::Map(k, v) => {
                self.private_names(m, k, out);
                self.private_names(m, v, out);
            }
            Ty::Record(fs) => {
                for (_, t) in fs {
                    self.private_names(m, t, out);
                }
            }
            _ => {}
        }
    }

    /// `type A = B` and `type B = A` never end.
    fn alias_cycles(&mut self) {
        for d in self.def_ids() {
            let mut cur = Ty::Named {
                def: d,
                args: Vec::new(),
            };
            let mut seen = vec![d];
            let is_alias = matches!(
                self.type_def(d).map(|t| &t.body),
                Some(TypeBody::Alias { .. })
            );
            if !is_alias {
                continue;
            }
            for _ in 0..64 {
                let next = match &cur {
                    Ty::Named { def, .. } => match self.type_def(*def).map(|t| &t.body) {
                        Some(TypeBody::Alias { ty, .. }) => ty.clone(),
                        _ => break,
                    },
                    Ty::Optional(t) => (**t).clone(),
                    Ty::Refined { base, .. } => (**base).clone(),
                    _ => break,
                };
                if let Ty::Named { def, .. } = &next {
                    if *def == d {
                        self.enter(d.module);
                        let name = self.program.def(d).name.clone();
                        let span = self.program.def(d).span;
                        self.report(
                            Diagnostic::error(
                                ALIAS_CYCLE,
                                format!("`{name}` is defined in terms of itself"),
                            )
                            .primary(span, "this alias never reaches a real type"),
                        );
                        if let DefKind::Type(t) = &mut self.def_mut(d).kind {
                            t.body = TypeBody::Alias {
                                ty: Ty::Error,
                                refinement: None,
                            };
                        }
                        break;
                    }
                    if seen.contains(def) {
                        break;
                    }
                    seen.push(*def);
                }
                cur = next;
            }
        }
    }

    // ---- phase 3

    pub(crate) fn bodies(&mut self) {
        // functions first: whether each reads state decides how it may be
        // called everywhere else
        for d in self.def_ids() {
            if matches!(self.decl(d).kind, DeclKind::Fn(_)) {
                self.enter(d.module);
                self.fn_body(d);
            }
        }
        self.reads_state();
        self.check_pending();
        for d in self.def_ids() {
            self.enter(d.module);
            let decl = self.decl(d);
            match &decl.kind {
                DeclKind::Type(t) => self.record_rules(d, t),
                DeclKind::Rule(r) => {
                    let mut cx = Cx::new(d, Place::Rule);
                    let e = self.fact(&mut cx, &r.expr);
                    self.def_mut(d).kind = DefKind::Rule(hir::RuleDef { expr: e });
                }
                DeclKind::Lemma(l) => self.lemma_body(d, l),
                DeclKind::Action(_) | DeclKind::Auto(_) | DeclKind::Migration(_) => {
                    self.action_body(d)
                }
                _ => {}
            }
            self.check_pending();
        }
        self.cur_tparams.clear();
    }

    fn fn_body(&mut self, d: DefId) {
        let DeclKind::Fn(f) = &self.decl(d).kind else {
            return;
        };
        let Some(body) = &f.body else {
            self.fn_reads.insert(d, (false, Vec::new()));
            return;
        };
        let (tps, params, ret) = match &self.program.def(d).kind {
            DefKind::Fn(f) => (
                f.type_params.clone(),
                f.params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect::<Vec<_>>(),
                f.ret.clone(),
            ),
            _ => return,
        };
        self.cur_tparams = tps;
        let mut cx = Cx::new(d, Place::Fn);
        cx.vars = params;
        let e = self.expect(&mut cx, body, &ret, "the result");
        self.fn_reads.insert(d, (cx.reads_state, cx.calls));
        if let DefKind::Fn(f) = &mut self.def_mut(d).kind {
            f.body = Some(e);
        }
    }

    /// Which functions read state, and no function calls itself.
    fn reads_state(&mut self) {
        let fns: Vec<DefId> = self.fn_reads.keys().copied().collect();
        // own state, through own functions
        let mut own: HashSet<DefId> = fns.iter().copied().filter(|d| self.fn_reads[d].0).collect();
        let mut any: HashSet<DefId> = own.clone();
        loop {
            let mut changed = false;
            for d in &fns {
                for c in &self.fn_reads[d].1 {
                    if c.module == d.module && own.contains(c) && own.insert(*d) {
                        changed = true;
                    }
                    if any.contains(c) && any.insert(*d) {
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for d in &fns {
            let reads = own.contains(d);
            if let DefKind::Fn(f) = &mut self.def_mut(*d).kind {
                f.reads_state = reads;
            }
        }
        self.impure = any;
        // recursion: a cycle in the call graph
        let graph: HashMap<DefId, Vec<DefId>> = self
            .fn_reads
            .iter()
            .map(|(d, (_, c))| (*d, c.clone()))
            .collect();
        let mut state: HashMap<DefId, u8> = HashMap::new(); // 1 visiting, 2 done
        let mut sorted = fns.clone();
        sorted.sort();
        let mut reported = HashSet::new();
        for d in sorted {
            self.find_cycle(d, &graph, &mut state, &mut Vec::new(), &mut reported);
        }
    }

    fn find_cycle(
        &mut self,
        d: DefId,
        graph: &HashMap<DefId, Vec<DefId>>,
        state: &mut HashMap<DefId, u8>,
        stack: &mut Vec<DefId>,
        reported: &mut HashSet<DefId>,
    ) {
        match state.get(&d) {
            Some(2) => return,
            Some(1) => {
                let start = stack.iter().position(|x| *x == d).unwrap_or(0);
                let cycle: Vec<DefId> = stack[start..].to_vec();
                if cycle.iter().any(|c| reported.contains(c)) {
                    return;
                }
                reported.extend(cycle.iter().copied());
                let names: Vec<String> = cycle
                    .iter()
                    .map(|c| self.program.def(*c).name.clone())
                    .collect();
                let first = cycle[0];
                self.enter(first.module);
                let span = self.program.def(first).span;
                let msg = if names.len() == 1 {
                    format!("`{}` calls itself", names[0])
                } else {
                    format!("these functions call each other: {}", names.join(" → "))
                };
                self.report(
                    Diagnostic::error(RECURSION, msg)
                        .primary(span, "recursion")
                        .note("functions can't recurse, which keeps proofs decidable; use collection operations"),
                );
                return;
            }
            _ => {}
        }
        state.insert(d, 1);
        stack.push(d);
        for c in graph.get(&d).cloned().unwrap_or_default() {
            if graph.contains_key(&c) {
                self.find_cycle(c, graph, state, stack, reported);
            }
        }
        stack.pop();
        state.insert(d, 2);
    }

    /// Check the facts of refinements whose signatures are resolved.
    fn check_pending(&mut self) {
        while let Some(p) = self.pending.pop() {
            let (file, here) = (self.file, self.cur_module);
            self.enter(p.def.module);
            let saved = std::mem::replace(&mut self.cur_tparams, p.tparams.clone());
            let mut cx = Cx::new(p.def, Place::TypeFact);
            cx.module = match p.target {
                RefinementOf::Inline(m, _) => m,
                RefinementOf::Alias(d) => d.module,
            };
            cx.it.push(p.base.clone());
            let facts: Vec<hir::Expr> = p.facts.iter().map(|f| self.fact(&mut cx, f)).collect();
            self.cur_tparams = saved;
            self.file = file;
            self.cur_module = here;
            match p.target {
                RefinementOf::Inline(m, i) => {
                    self.program.modules[m.0 as usize].refinements[i as usize].facts = facts;
                }
                RefinementOf::Alias(d) => {
                    if let DefKind::Type(t) = &mut self.def_mut(d).kind
                        && let TypeBody::Alias {
                            refinement: Some(r),
                            ..
                        } = &mut t.body
                    {
                        r.facts = facts;
                    }
                }
            }
        }
    }

    /// The `rule`s inside a record type, with its fields in scope.
    fn record_rules(&mut self, d: DefId, t: &'p ast::TypeDecl) {
        let Some(ast::TypeBody::Record(members)) = &t.body else {
            return;
        };
        let (fields, tps) = match &self.program.def(d).kind {
            DefKind::Type(td) => match &td.body {
                TypeBody::Record { fields, .. } => (
                    fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect::<Vec<_>>(),
                    td.params.clone(),
                ),
                _ => return,
            },
            _ => return,
        };
        self.cur_tparams = tps;
        let mut rules: Vec<hir::NamedFact> = Vec::new();
        for mem in members {
            if let ast::Member::Rule { name, expr, span } = mem {
                if rules.iter().any(|r| r.name == name.text)
                    || fields.iter().any(|(f, _)| *f == name.text)
                {
                    self.report(
                        Diagnostic::error(
                            DUPLICATE_NAME,
                            format!("`{}` is already a name in this type", name.text),
                        )
                        .primary(name.span, "rename this rule"),
                    );
                }
                let mut cx = Cx::new(d, Place::TypeFact);
                cx.vars = fields.clone();
                let e = self.fact(&mut cx, expr);
                rules.push(hir::NamedFact {
                    name: name.text.clone(),
                    expr: e,
                    span: *span,
                });
            }
        }
        if let DefKind::Type(td) = &mut self.def_mut(d).kind
            && let TypeBody::Record { rules: r, .. } = &mut td.body
        {
            *r = rules;
        }
    }

    fn lemma_body(&mut self, d: DefId, l: &'p ast::LemmaDecl) {
        let (tps, params) = match &self.program.def(d).kind {
            DefKind::Lemma(x) => (
                x.type_params.clone(),
                x.params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.clone()))
                    .collect::<Vec<_>>(),
            ),
            _ => return,
        };
        self.cur_tparams = tps;
        let mut cx = Cx::new(d, Place::Lemma);
        cx.vars = params;
        let e = self.fact(&mut cx, &l.body);
        if let DefKind::Lemma(x) = &mut self.def_mut(d).kind {
            x.body = e;
        }
    }
}
