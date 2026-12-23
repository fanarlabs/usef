//! The type checker: build step 3.
//!
//! [`check`] takes a loaded [`Project`] and returns the checked
//! [`Program`] with every problem found. It runs in phases, each in its
//! own module:
//!
//! 1. [`collect`]: one entry per module and system, the names each
//!    declares, and the `use` lists.
//! 2. [`decls`]: the signature of every declaration, with every type
//!    resolved ([`types`]).
//! 3. [`decls`] and [`actions`]: every expression typed ([`expr`],
//!    [`builtins`]). Where a value fits only if the verifier proves it
//!    (narrowing by proof), the checker records a proof obligation
//!    instead of an error.
//! 4. [`stores`], [`systems`] and [`trust`]: the rules that span
//!    declarations and files.
//!
//! The checker never stops at the first problem: a part that fails gets
//! the type [`Ty::Error`], which fits everything, so each mistake is
//! reported once.

use std::collections::{HashMap, HashSet};

use usef_diagnostics::Diagnostic;
use usef_hir::{DefId, ModuleId, Program, Ty};
use usef_project::Project;
use usef_span::{FileId, Span};
use usef_syntax::ast;

mod actions;
mod bounds;
mod builtins;
pub mod codes;
mod collect;
mod decls;
mod expr;
mod stores;
mod systems;
mod trust;
mod types;

pub use types::show_ty;

/// The result of checking a project.
#[derive(Debug)]
pub struct Checked {
    pub program: Program,
    pub diagnostics: Vec<Diagnostic>,
}

impl Checked {
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(|d| d.is_error())
    }
}

/// Check a whole project.
pub fn check(project: &Project) -> Checked {
    let mut c = Checker::new(project);
    c.collect();
    c.signatures();
    c.bodies();
    c.stores();
    c.systems();
    c.bounds();
    c.trust();
    c.unused_uses();
    let mut diagnostics = c.diags;
    diagnostics.sort_by_key(|d| (d.file.map(|f| f.0), d.primary_span().map(|s| s.start)));
    Checked {
        program: c.program,
        diagnostics,
    }
}

/// What the checker knows about one module besides the [`Program`].
pub(crate) struct ModInfo<'p> {
    pub unit: &'p usef_project::Unit,
    pub uses: Vec<UseInfo>,
    /// Types and errors, by name: the capitalised namespace.
    pub types: HashMap<String, u32>,
    /// State, rules, functions, lemmas, actions and migrations.
    pub values: HashMap<String, u32>,
    /// For each definition, its declaration in the syntax tree.
    pub decls: Vec<&'p ast::Decl>,
}

/// One `use` line.
pub(crate) struct UseInfo {
    /// The name the file refers to the module by.
    pub alias: String,
    pub module: Option<ModuleId>,
    pub span: Span,
    pub used: bool,
}

/// A system file.
pub(crate) struct SysInfo<'p> {
    pub unit: &'p usef_project::Unit,
    pub uses: Vec<UseInfo>,
}

/// A refinement written in place, waiting for its facts to be checked
/// once every signature is known.
pub(crate) struct PendingRefinement<'p> {
    pub target: RefinementOf,
    pub base: Ty,
    pub facts: &'p [ast::Expr],
    /// The declaration it is written in, for obligations.
    pub def: DefId,
    /// The generic parameters in scope where it is written.
    pub tparams: Vec<usef_hir::TypeParam>,
}

/// Where a refinement's checked facts go.
#[derive(Clone, Copy)]
pub(crate) enum RefinementOf {
    /// `module.refinements[index]`, for one written in place.
    Inline(ModuleId, u32),
    /// The alias `type A = B { ... }`.
    Alias(DefId),
}

pub(crate) struct Checker<'p> {
    pub project: &'p Project,
    pub program: Program,
    pub mods: Vec<ModInfo<'p>>,
    pub sys: Vec<SysInfo<'p>>,
    pub diags: Vec<Diagnostic>,
    /// The file diagnostics are reported in while a module is checked.
    pub file: FileId,
    pub pending: Vec<PendingRefinement<'p>>,
    /// The declaration whose signature is being resolved, for the
    /// refinements written in it.
    pub sig_def: DefId,
    /// Functions that read state, directly or through what they call, in
    /// any module. A refinement may call only functions outside this set.
    pub impure: HashSet<DefId>,
    /// The generic parameters of the declaration being checked.
    pub cur_tparams: Vec<usef_hir::TypeParam>,
    /// The module being checked, for writing its own names unqualified.
    pub cur_module: Option<ModuleId>,
    /// For each function: whether its body reads its own module's state
    /// directly, and the functions it calls.
    pub fn_reads: HashMap<DefId, (bool, Vec<DefId>)>,
}

impl<'p> Checker<'p> {
    fn new(project: &'p Project) -> Self {
        Checker {
            project,
            program: Program::default(),
            mods: Vec::new(),
            sys: Vec::new(),
            diags: Vec::new(),
            file: FileId(0),
            pending: Vec::new(),
            sig_def: DefId {
                module: ModuleId(0),
                index: 0,
            },
            impure: HashSet::new(),
            cur_tparams: Vec::new(),
            cur_module: None,
            fn_reads: HashMap::new(),
        }
    }

    /// Report a problem in the current file.
    pub fn report(&mut self, d: Diagnostic) {
        let d = if d.file.is_none() {
            d.in_file(self.file)
        } else {
            d
        };
        self.diags.push(d);
    }

    pub fn module_ids(&self) -> impl Iterator<Item = ModuleId> + use<> {
        (0..self.program.modules.len() as u32).map(ModuleId)
    }

    pub fn info(&self, m: ModuleId) -> &ModInfo<'p> {
        &self.mods[m.0 as usize]
    }

    /// The syntax tree of a definition.
    pub fn decl(&self, d: DefId) -> &'p ast::Decl {
        self.mods[d.module.0 as usize].decls[d.index as usize]
    }

    /// Switch diagnostics to a module's file.
    pub fn enter(&mut self, m: ModuleId) {
        self.file = self.program.module(m).file;
        self.cur_module = Some(m);
    }

    /// Find a module by the name a file uses for it, and mark the `use`
    /// line as used. `None` means it is not in the file's use list.
    pub fn alias(&mut self, uses: UsesOf, name: &str) -> Option<Option<ModuleId>> {
        let list = match uses {
            UsesOf::Module(m) => &mut self.mods[m.0 as usize].uses,
            UsesOf::System(s) => &mut self.sys[s].uses,
        };
        let u = list.iter_mut().find(|u| u.alias == name)?;
        u.used = true;
        Some(u.module)
    }

    /// The note for a name that is not in the use list: which `use` line
    /// to add, when some module has that name.
    pub fn use_hint(&self, name: &str) -> Option<String> {
        let found: Vec<&str> = self
            .program
            .modules
            .iter()
            .filter(|m| m.name == name)
            .map(|m| m.path.as_str())
            .collect();
        match found.as_slice() {
            [] => None,
            [path] => Some(format!("add `use {path}` at the top of the file")),
            paths => Some(format!("add `use` for one of: {}", paths.join(", "))),
        }
    }
}

/// Whose use list a name is looked up in.
#[derive(Clone, Copy)]
pub(crate) enum UsesOf {
    Module(ModuleId),
    System(usize),
}

#[cfg(test)]
mod tests;
