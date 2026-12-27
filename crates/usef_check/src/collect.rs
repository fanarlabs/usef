//! Phase 1: modules, systems, the names they declare, and `use` lines.

use std::collections::HashMap;

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, Def, DefKind, ModuleId, Ty};
use usef_span::Span;
use usef_syntax::ast::{self, DeclKind};

use crate::codes::*;
use crate::{Checker, ModInfo, SysInfo, UseInfo};

/// Type names the core defines. A module can't declare its own.
pub(crate) const BUILTIN_TYPES: &[&str] = &[
    "Int", "Decimal", "String", "Bool", "Id", "Time", "Duration", "List", "Set", "Map",
];

impl<'p> Checker<'p> {
    pub(crate) fn collect(&mut self) {
        let project = self.project;
        for unit in &project.units {
            self.file = unit.file;
            let Some(head) = unit.ast.header.as_ref().and_then(|h| h.module.as_ref()) else {
                self.report(
                    Diagnostic::error(MISSING_HEADER, "this file doesn't say what it is")
                        .primary(Span::at(0), "expected `module`, `external module` or `system` here")
                        .note("every file starts with `module Name`, `external module Name` or `system Name`"),
                );
                continue;
            };
            let name = head.name.text.clone();
            match head.kind {
                ast::ModuleKind::System => self.collect_system(unit, name),
                kind => self.collect_module(unit, head, kind, name),
            }
        }
        for m in self.module_ids().collect::<Vec<_>>() {
            let unit = self.info(m).unit;
            self.file = unit.file;
            let uses = self.collect_uses(unit, Some(m));
            for u in &uses {
                if u.module == Some(m) {
                    self.report(
                        Diagnostic::error(UNKNOWN_MODULE, "a module can't use itself")
                            .primary(u.span, "remove this line"),
                    );
                }
                if let Some(&i) = self.info(m).types.get(&u.alias) {
                    let span = self.info(m).decls[i as usize].span;
                    self.report(
                        Diagnostic::error(
                            ALIAS_CLASH,
                            format!("`{}` is both a module in the use list and a type here", u.alias),
                        )
                        .primary(u.span, "the module")
                        .secondary(span, "the type")
                        .note("rename the type, or give the module another name with `use ... as Name`"),
                    );
                }
            }
            let ids: Vec<ModuleId> = uses
                .iter()
                .filter_map(|u| u.module)
                .filter(|&x| x != m)
                .collect();
            self.program.modules[m.0 as usize].uses = ids;
            self.mods[m.0 as usize].uses = uses;
        }
        for s in 0..self.sys.len() {
            let unit = self.sys[s].unit;
            self.file = unit.file;
            let uses = self.collect_uses(unit, None);
            self.program.systems[s].uses = uses.iter().filter_map(|u| u.module).collect();
            self.sys[s].uses = uses;
        }
    }

    fn collect_system(&mut self, unit: &'p usef_project::Unit, name: String) {
        for decl in &unit.ast.decls {
            if !matches!(decl.kind, DeclKind::Expose(_) | DeclKind::Perform(_)) {
                self.report(
                    Diagnostic::error(WRONG_FILE_KIND, "a system only has `expose` and `perform` lines")
                        .primary(decl.span, "move this declaration into a module")
                        .note("a system lists which actions the outside world can reach; modules declare them"),
                );
            }
        }
        self.program.systems.push(hir::System {
            name,
            file: unit.file,
            uses: Vec::new(),
            exposes: Vec::new(),
            performs: Vec::new(),
        });
        self.sys.push(SysInfo {
            unit,
            uses: Vec::new(),
        });
    }

    fn collect_module(
        &mut self,
        unit: &'p usef_project::Unit,
        head: &ast::ModuleHead,
        kind: ast::ModuleKind,
        name: String,
    ) {
        let path = if unit.folder.is_empty() {
            name.clone()
        } else {
            format!("{}/{}", unit.folder, name)
        };
        if let Some(other) = self.program.find_module(&path) {
            let other_file = self
                .project
                .files
                .get(self.program.module(other).file)
                .name()
                .to_string();
            self.report(
                Diagnostic::error(
                    DUPLICATE_MODULE,
                    format!("two files declare the module `{path}`"),
                )
                .primary(head.name.span, "declared here")
                .note(format!(
                    "{other_file} declares it too; a module's path is its folder and its name"
                )),
            );
            return;
        }
        let m = ModuleId(self.program.modules.len() as u32);
        let mut info = ModInfo {
            unit,
            uses: Vec::new(),
            types: HashMap::new(),
            values: HashMap::new(),
            decls: Vec::new(),
        };
        let mut defs = Vec::new();
        for decl in &unit.ast.decls {
            let (ident, def_kind) = match &decl.kind {
                DeclKind::Expose(q) | DeclKind::Perform(q) => {
                    let what = if matches!(decl.kind, DeclKind::Expose(_)) {
                        "expose"
                    } else {
                        "perform"
                    };
                    self.report(
                        Diagnostic::error(WRONG_FILE_KIND, format!("`{what}` belongs in a system"))
                            .primary(q.span, "not allowed in a module")
                            .note("a system file starts with `system Name` and lists what it exposes and performs"),
                    );
                    continue;
                }
                DeclKind::Type(t) => (&t.name, placeholder_type()),
                DeclKind::Error(e) => (
                    &e.name,
                    DefKind::Error(hir::ErrorDef { fields: Vec::new() }),
                ),
                DeclKind::State(s) => (
                    &s.name,
                    DefKind::State(hir::StateDef {
                        ty: Ty::Error,
                        stores: Vec::new(),
                    }),
                ),
                DeclKind::Rule(r) => (
                    &r.name,
                    DefKind::Rule(hir::RuleDef {
                        expr: error_expr(r.name.span),
                    }),
                ),
                DeclKind::Fn(f) => (&f.name, placeholder_fn()),
                DeclKind::Lemma(l) => (
                    &l.name,
                    DefKind::Lemma(hir::LemmaDef {
                        type_params: Vec::new(),
                        params: Vec::new(),
                        body: error_expr(l.name.span),
                    }),
                ),
                DeclKind::Action(a) => (&a.name, placeholder_action(false)),
                DeclKind::Auto(a) => (&a.name, placeholder_action(true)),
                DeclKind::Migration(mg) => (
                    &mg.name,
                    DefKind::Migration(hir::MigrationDef {
                        changes: Vec::new(),
                        then: Vec::new(),
                    }),
                ),
                DeclKind::Store(s) => (
                    &s.place.name,
                    DefKind::Store(hir::StoreDef {
                        state: hir::DefId {
                            module: m,
                            index: 0,
                        },
                        provider: m,
                        place_fn: hir::DefId {
                            module: m,
                            index: 0,
                        },
                        place: hir::Expr {
                            kind: hir::ExprKind::Error,
                            ty: hir::Ty::Error,
                            span: s.place.span,
                        },
                        value: hir::Expr {
                            kind: hir::ExprKind::Error,
                            ty: hir::Ty::Error,
                            span: s.value.span,
                        },
                    }),
                ),
            };
            let index = defs.len() as u32;
            let is_type = matches!(decl.kind, DeclKind::Type(_) | DeclKind::Error(_));
            if matches!(decl.kind, DeclKind::Type(_))
                && BUILTIN_TYPES.contains(&ident.text.as_str())
            {
                self.report(
                    Diagnostic::error(BUILTIN_NAME, format!("`{}` is a built-in type", ident.text))
                        .primary(ident.span, "choose another name"),
                );
            }
            if matches!(decl.kind, DeclKind::Error(_)) && ident.text == "Invalid" {
                self.report(
                    Diagnostic::error(BUILTIN_NAME, "`Invalid` is built in")
                        .primary(ident.span, "choose another name")
                        .note("every exposed action can fail with `Invalid` when its input doesn't fit; no contract declares it"),
                );
            }
            if !matches!(decl.kind, DeclKind::Store(_)) {
                let table = if is_type {
                    &mut info.types
                } else {
                    &mut info.values
                };
                if let Some(&first) = table.get(&ident.text) {
                    let first_span: Span = defs
                        .get(first as usize)
                        .map(|d: &Def| d.span)
                        .unwrap_or(ident.span);
                    self.report(
                        Diagnostic::error(
                            DUPLICATE_NAME,
                            format!("`{}` is declared twice", ident.text),
                        )
                        .primary(ident.span, "declared again here")
                        .secondary(first_span, "first declared here"),
                    );
                } else {
                    table.insert(ident.text.clone(), index);
                }
            }
            defs.push(Def {
                name: ident.text.clone(),
                span: ident.span,
                is_pub: decl.is_pub,
                trust: decl.trust.as_ref().map(|t| unquote(&t.text)),
                kind: def_kind,
            });
            info.decls.push(decl);
        }
        self.program.modules.push(hir::Module {
            name,
            path,
            kind: if kind == ast::ModuleKind::External {
                hir::ModuleKind::External
            } else {
                hir::ModuleKind::Module
            },
            is_std: unit.is_std,
            file: unit.file,
            uses: Vec::new(),
            defs,
            refinements: Vec::new(),
            obligations: Vec::new(),
        });
        self.mods.push(info);
    }

    /// Resolve a file's `use` lines.
    fn collect_uses(
        &mut self,
        unit: &usef_project::Unit,
        _module: Option<ModuleId>,
    ) -> Vec<UseInfo> {
        let mut out: Vec<UseInfo> = Vec::new();
        let Some(header) = &unit.ast.header else {
            return out;
        };
        for u in &header.uses {
            let path: Vec<&str> = u.path.segments.iter().map(|s| s.text.as_str()).collect();
            let path = path.join("/");
            let alias = u
                .alias
                .as_ref()
                .or(u.path.segments.last())
                .map(|i| i.text.clone())
                .unwrap_or_default();
            let module = self.program.find_module(&path);
            if module.is_none() {
                if self.program.systems.iter().any(|s| s.name == path) {
                    self.report(
                        Diagnostic::error(
                            USE_OF_SYSTEM,
                            format!("`{path}` is a system, which nothing can use"),
                        )
                        .primary(u.path.span, "a system")
                        .note("a system is a deployable app; share code through modules"),
                    );
                } else {
                    let last = u
                        .path
                        .segments
                        .last()
                        .map(|s| s.text.as_str())
                        .unwrap_or("");
                    let similar: Vec<&str> = self
                        .program
                        .modules
                        .iter()
                        .filter(|m| m.name == last)
                        .map(|m| m.path.as_str())
                        .collect();
                    let mut d =
                        Diagnostic::error(UNKNOWN_MODULE, format!("there is no module `{path}`"))
                            .primary(u.path.span, "not found");
                    if let [one] = similar.as_slice() {
                        d = d.note(format!("did you mean `use {one}`?"));
                    } else {
                        d = d.note("a module's path is its folder and the name after `module`, such as `Std/Text`");
                    }
                    self.report(d);
                }
            }
            if let Some(first) = out.iter().find(|x| x.alias == alias) {
                let first = first.span;
                self.report(
                    Diagnostic::error(
                        DUPLICATE_USE,
                        format!("two `use` lines are both called `{alias}`"),
                    )
                    .primary(u.span, "this one")
                    .secondary(first, "and this one")
                    .note("give one of them another name with `use ... as Name`"),
                );
                continue;
            }
            out.push(UseInfo {
                alias,
                module,
                span: u.span,
                used: module.is_none(),
            });
        }
        out
    }

    /// An unused `use` is an error in every kind of file.
    pub(crate) fn unused_uses(&mut self) {
        let mut found = Vec::new();
        for info in &self.mods {
            for u in info.uses.iter().filter(|u| !u.used) {
                found.push((info.unit.file, u.span, u.alias.clone()));
            }
        }
        for info in &self.sys {
            for u in info.uses.iter().filter(|u| !u.used) {
                found.push((info.unit.file, u.span, u.alias.clone()));
            }
        }
        for (file, span, alias) in found {
            self.report(
                Diagnostic::error(UNUSED_USE, format!("`{alias}` is never used"))
                    .primary(span, "remove this line")
                    .in_file(file),
            );
        }
    }
}

/// The text of a string literal without its quotes.
pub(crate) fn unquote(s: &str) -> String {
    s.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(s)
        .to_string()
}

pub(crate) fn error_expr(span: Span) -> hir::Expr {
    hir::Expr {
        kind: hir::ExprKind::Error,
        ty: Ty::Error,
        span,
    }
}

fn placeholder_type() -> DefKind {
    DefKind::Type(hir::TypeDef {
        params: Vec::new(),
        body: hir::TypeBody::Opaque,
    })
}

fn placeholder_fn() -> DefKind {
    DefKind::Fn(hir::FnDef {
        type_params: Vec::new(),
        params: Vec::new(),
        ret: Ty::Error,
        body: None,
        reads_state: false,
    })
}

fn placeholder_action(auto: bool) -> DefKind {
    DefKind::Action(hir::ActionDef {
        params: Vec::new(),
        result: None,
        errors: Vec::new(),
        locals: Vec::new(),
        needs: None,
        fails: None,
        changes: None,
        then: None,
        auto: auto.then(|| hir::AutoTrigger {
            on: Vec::new(),
            within: error_expr(Span::at(0)),
        }),
    })
}
