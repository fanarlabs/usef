//! Code generation, first stage: the checked program as a target-neutral
//! description ([`ir`]). Each target is a separate crate that renders it:
//! `usef_codegen_ts` for TypeScript.
//!
//! What is generated: types (records, unions, refined types with their
//! checks), errors, pure functions, store interfaces, the signatures of
//! the operations an implementation provides, and door parsers for
//! systems. What is not: the bodies of actions, which the AI writes and
//! the verifier checks.

mod facts;
pub mod ir;
mod lower;
mod store;

pub use lower::CANT_GENERATE;
use usef_diagnostics::Diagnostic;
use usef_hir::Program;
use usef_span::{FileId, Span};

/// Describe what to generate for a checked program. `source` gives the
/// text of a span, for messages in generated checks. Parts that can't be
/// generated are reported, and the description is unusable if any are.
pub fn lower(
    p: &Program,
    source: &dyn Fn(FileId, Span) -> String,
) -> (ir::Package, Vec<Diagnostic>) {
    let mut l = lower::Lower::new(p, source);
    let pkg = l.package();
    (pkg, l.diagnostics)
}
