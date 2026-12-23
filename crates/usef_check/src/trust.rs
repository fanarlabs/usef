//! Trust: which declarations may be assumed, and which modules the
//! project accepts assumptions from.

use std::collections::HashSet;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefKind, ModuleId, TypeBody};
use usef_span::Span;
use usef_syntax::ast::DeclKind;

use crate::Checker;
use crate::codes::*;

impl<'p> Checker<'p> {
    pub(crate) fn trust(&mut self) {
        for d in self.def_ids() {
            self.enter(d.module);
            let decl = self.decl(d);
            let def = self.program.def(d);
            let external = self.program.module(d.module).kind == hir::ModuleKind::External;
            let assumed = match &def.kind {
                DefKind::Lemma(_) => Allowed::Yes,
                DefKind::Fn(_) => match &decl.kind {
                    DeclKind::Fn(f) if f.body.is_none() => Allowed::Required,
                    _ => Allowed::No("a function with a body is proven from it, never trusted"),
                },
                DefKind::Type(t) if matches!(t.body, TypeBody::Opaque) => Allowed::Required,
                DefKind::Type(_) => Allowed::No("a type with a body describes its values exactly"),
                DefKind::State(_) | DefKind::Action(_) if external => Allowed::Required,
                DefKind::State(_) => Allowed::No(
                    "only an external module's state is assumed; this module's state is implemented and proven",
                ),
                DefKind::Action(_) => Allowed::No(
                    "only an external module's actions are assumed; this action is implemented and proven",
                ),
                DefKind::Error(_) => Allowed::No("an error is plain data"),
                DefKind::Rule(_) => Allowed::No(
                    "a rule is proven before and after every action; to assume a fact, write a trusted lemma",
                ),
                DefKind::Migration(_) => Allowed::No("a migration is proven"),
                DefKind::Store(_) => Allowed::No(
                    "a store is checked; the storage module's trust lines carry its assumptions",
                ),
            };
            let assumed = match assumed {
                Allowed::Yes if external => Allowed::Required,
                a => a,
            };
            let name = def.name.clone();
            let what = def.kind.describe();
            let name_span = def.span;
            match (&decl.trust, assumed) {
                (Some(t), Allowed::No(why)) => {
                    self.report(
                        Diagnostic::error(TRUST_NOT_ALLOWED, format!("a {what} can't be trusted"))
                            .primary(t.span, "remove this trust line")
                            .note(why),
                    );
                }
                (Some(t), _) if crate::collect::unquote(&t.text).trim().is_empty() => {
                    self.report(
                        Diagnostic::error(TRUST_MISSING, "a trust line needs a reason")
                            .primary(t.span, "say why this is safe to assume"),
                    );
                }
                (None, Allowed::Required) => {
                    let why = if external {
                        "an external module is assumed, never proven, so each assumption says why it is safe"
                    } else {
                        "nothing proves a declaration without a body, so it says why it is safe to assume"
                    };
                    self.report(
                        Diagnostic::error(
                            TRUST_MISSING,
                            format!("the {what} `{name}` needs a trust line"),
                        )
                        .primary(name_span, "assumed, not proven")
                        .note(why)
                        .note("write `trust \"reason\"` on the line above it"),
                    );
                }
                _ => {}
            }
        }
        self.trust_list();
    }

    fn trust_list(&mut self) {
        let config = &self.project.config;
        let config_file = config.file;
        let listed: Vec<String> = config.trust.clone();
        // every entry names a module
        if let Some(file) = config_file {
            let text = self.project.files.get(file).text().to_string();
            for entry in &listed {
                if self.program.find_module(entry).is_none() {
                    let quoted = format!("\"{entry}\"");
                    let span = text
                        .find(&quoted)
                        .map(|s| Span::new(s, s + quoted.len()))
                        .unwrap_or(Span::at(0));
                    let mut d = Diagnostic::error(
                        UNKNOWN_TRUSTED,
                        format!("usef.toml trusts `{entry}`, but there is no such module"),
                    )
                    .primary(span, "not a module of this project")
                    .in_file(file);
                    if let Some(hint) = self.use_hint(entry) {
                        d = d.note(hint.replace("add `use", "did you mean `"));
                    }
                    self.report(d);
                }
            }
        }
        let untrusted = |c: &Self, m: ModuleId| {
            let module = c.program.module(m);
            module.trust_count() > 0 && !listed.contains(&module.path)
        };
        let how = |path: &str| match config_file {
            Some(_) => format!("add \"{path}\" to `trust` in usef.toml"),
            None => format!("create usef.toml with `trust = [\"{path}\"]`"),
        };
        // a project module with trust lines is listed
        for m in self.module_ids().collect::<Vec<_>>() {
            if self.program.module(m).is_std || !untrusted(self, m) {
                continue;
            }
            let module = self.program.module(m);
            let path = module.path.clone();
            let count = module.trust_count();
            let first = module
                .defs
                .iter()
                .find(|d| d.trust.is_some())
                .map(|d| d.span)
                .unwrap_or(Span::at(0));
            self.enter(m);
            self.report(
                Diagnostic::error(
                    NOT_TRUSTED,
                    format!(
                        "`{path}` has {count} trust line{}, but the project doesn't trust it",
                        s(count)
                    ),
                )
                .primary(first, "assumed here")
                .note(how(&path)),
            );
        }
        // every Std module a project file uses, directly or through other
        // Std modules, is listed if it has trust lines
        type UseLines = Vec<(Span, Option<ModuleId>)>;
        let mut files: Vec<(usef_span::FileId, UseLines)> = Vec::new();
        for info in &self.mods {
            if !info.unit.is_std {
                files.push((
                    info.unit.file,
                    info.uses.iter().map(|u| (u.span, u.module)).collect(),
                ));
            }
        }
        for info in &self.sys {
            files.push((
                info.unit.file,
                info.uses.iter().map(|u| (u.span, u.module)).collect(),
            ));
        }
        for (file, uses) in files {
            self.file = file;
            for (span, target) in uses {
                let Some(t) = target else { continue };
                if !self.program.module(t).is_std {
                    continue; // reported at the module itself
                }
                let mut stack = vec![t];
                let mut seen = HashSet::new();
                while let Some(m) = stack.pop() {
                    if !seen.insert(m) || !self.program.module(m).is_std {
                        continue;
                    }
                    stack.extend(self.program.module(m).uses.iter().copied());
                    if untrusted(self, m) {
                        let module = self.program.module(m);
                        let (path, count) = (module.path.clone(), module.trust_count());
                        let through = if m == t {
                            String::new()
                        } else {
                            format!(" (through `{}`)", self.program.module(t).path)
                        };
                        self.report(
                            Diagnostic::error(
                                NOT_TRUSTED,
                                format!("`{path}` has {count} trust line{}, but the project doesn't trust it{through}", s(count)),
                            )
                            .primary(span, "used here")
                            .note(how(&path)),
                        );
                    }
                }
            }
        }
    }
}

enum Allowed {
    Yes,
    Required,
    No(&'static str),
}

fn s(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}
