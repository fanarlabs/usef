//! Systems: what each deployable app exposes and performs.

use std::collections::{HashMap, HashSet};

use usef_diagnostics::Diagnostic;
use usef_hir::{self as hir, DefId, DefKind, ModuleId};
use usef_syntax::ast::DeclKind;

use crate::codes::*;
use crate::{Checker, UsesOf};

impl<'p> Checker<'p> {
    pub(crate) fn systems(&mut self) {
        let mut performed: HashMap<DefId, Vec<String>> = HashMap::new();
        for s in 0..self.sys.len() {
            let unit = self.sys[s].unit;
            self.file = unit.file;
            self.cur_module = None;
            let sys_name = self.program.systems[s].name.clone();
            for decl in &unit.ast.decls {
                let (q, expose) = match &decl.kind {
                    DeclKind::Expose(q) => (q, true),
                    DeclKind::Perform(q) => (q, false),
                    _ => continue,
                };
                let Some(m) = self.module_alias(UsesOf::System(s), &q.module) else {
                    continue;
                };
                let Some(&i) = self.info(m).values.get(&q.name.text) else {
                    let p = self.program.module(m).path.clone();
                    self.report(
                        Diagnostic::error(UNKNOWN_NAME, format!("`{p}` has no `{}`", q.name.text))
                            .primary(q.name.span, "not found"),
                    );
                    continue;
                };
                let def = DefId {
                    module: m,
                    index: i,
                };
                let qn = self.program.qualified_name(def);
                let d = self.program.def(def);
                let list = if expose {
                    &self.program.systems[s].exposes
                } else {
                    &self.program.systems[s].performs
                };
                if list.contains(&def) {
                    self.report(
                        Diagnostic::error(DUPLICATE_ENTRY, format!("`{qn}` is listed twice"))
                            .primary(q.span, "remove this line"),
                    );
                    continue;
                }
                if expose {
                    let ok = match &d.kind {
                        DefKind::Action(a) => a.auto.is_none() && d.is_pub,
                        DefKind::Fn(_) => d.is_pub,
                        _ => false,
                    };
                    if !ok {
                        let what = d.kind.describe();
                        let note = match &d.kind {
                            DefKind::Action(a) if a.auto.is_some() => {
                                format!(
                                    "an automatic action is performed, not exposed: `perform {qn}`"
                                )
                            }
                            DefKind::Action(_) | DefKind::Fn(_) => {
                                format!("mark `{}` as `pub` in its module", d.name)
                            }
                            _ => "only a `pub action` or a `pub fn` can be exposed".to_string(),
                        };
                        self.report(
                            Diagnostic::error(
                                NOT_EXPOSABLE,
                                format!("the {what} `{qn}` can't be exposed"),
                            )
                            .primary(q.span, "not exposable")
                            .note(note),
                        );
                        continue;
                    }
                    if let DefKind::Action(a) = &d.kind
                        && a.needs.is_some()
                    {
                        self.report(
                            Diagnostic::error(EXPOSED_NEEDS, format!("`{qn}` has `needs`, so it can't be exposed"))
                                .primary(q.span, "exposed here")
                                .note("the outside world promises nothing: turn each need into a fails line with a declared error"),
                        );
                    }
                    self.program.systems[s].exposes.push(def);
                } else {
                    if !matches!(&d.kind, DefKind::Action(a) if a.auto.is_some()) {
                        let what = d.kind.describe();
                        self.report(
                            Diagnostic::error(
                                NOT_AUTO,
                                format!("the {what} `{qn}` isn't an automatic action"),
                            )
                            .primary(q.span, "only an `auto action` is performed")
                            .note(format!(
                                "to let the outside world call it, write `expose {qn}`"
                            )),
                        );
                        continue;
                    }
                    performed.entry(def).or_default().push(sys_name.clone());
                    self.program.systems[s].performs.push(def);
                }
            }
        }
        // every automatic action is performed by exactly one system
        for d in self.def_ids() {
            let is_auto =
                matches!(&self.program.def(d).kind, DefKind::Action(a) if a.auto.is_some());
            if !is_auto {
                continue;
            }
            let by = performed.get(&d).cloned().unwrap_or_default();
            if by.len() == 1 {
                continue;
            }
            self.enter(d.module);
            let qn = self.program.qualified_name(d);
            let span = self.program.def(d).span;
            let dg = if by.is_empty() {
                Diagnostic::error(PERFORM_COUNT, format!("no system performs `{qn}`"))
                    .primary(span, "never runs")
                    .note(format!("add `perform {qn}` to exactly one system"))
            } else {
                Diagnostic::error(
                    PERFORM_COUNT,
                    format!("`{qn}` is performed by {} systems", by.len()),
                )
                .primary(span, "would run more than once")
                .note(format!("performed by {}; keep exactly one", by.join(", ")))
            };
            self.report(dg);
        }
        self.deployed_state_has_store();
    }

    /// A system deploys the modules it exposes or performs from, and the
    /// modules they use; each of their states needs a store.
    fn deployed_state_has_store(&mut self) {
        let mut reported: HashSet<DefId> = HashSet::new();
        for s in 0..self.program.systems.len() {
            let sys = &self.program.systems[s];
            let mut stack: Vec<ModuleId> = sys
                .exposes
                .iter()
                .chain(&sys.performs)
                .map(|d| d.module)
                .collect();
            let mut seen: HashSet<ModuleId> = HashSet::new();
            while let Some(m) = stack.pop() {
                let module = self.program.module(m);
                if module.kind != hir::ModuleKind::Module || module.is_std || !seen.insert(m) {
                    continue;
                }
                stack.extend(module.uses.iter().copied());
            }
            let sys_name = self.program.systems[s].name.clone();
            let mut found = Vec::new();
            for m in seen {
                for (i, def) in self.program.module(m).defs.iter().enumerate() {
                    if let DefKind::State(st) = &def.kind
                        && st.stores.is_empty()
                    {
                        found.push(DefId {
                            module: m,
                            index: i as u32,
                        });
                    }
                }
            }
            found.sort();
            for d in found {
                if !reported.insert(d) {
                    continue;
                }
                self.enter(d.module);
                let n = self.program.def(d).name.clone();
                let span = self.program.def(d).span;
                let mp = self.program.module(d.module).name.clone();
                self.report(
                    Diagnostic::error(NO_STORE, format!("`{n}` has no store, but the system `{sys_name}` deploys `{mp}`"))
                        .primary(span, "where does this state live?")
                        .note(format!("add a store line that says where it is kept: `store Module.place(\"...\") = {n}...`")),
                );
            }
        }
    }
}
