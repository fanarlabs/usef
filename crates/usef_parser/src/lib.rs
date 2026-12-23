//! The Usef parser: reads the tokens from `usef_syntax` and builds the
//! syntax tree.
//!
//! It is a hand-written recursive-descent parser that follows the v0.3
//! grammar (`tests/reference/usef.ebnf`) rule for rule. It accepts exactly
//! the files the reference parser accepts and builds the same tree.
//!
//! When something is wrong it reports a diagnostic, skips to the end of
//! the line (or of the enclosing block) and carries on, so one mistake does
//! not hide the rest. Common mistakes get their own codes and a hint; see
//! [`codes`].

mod parser;

pub mod codes;

use usef_diagnostics::Diagnostic;
use usef_syntax::ast::File;

/// The result of parsing one file. `file` is always present; parts that
/// failed to parse are left out or replaced by error nodes.
#[derive(Debug, Clone)]
pub struct Parsed {
    pub file: File,
    pub diagnostics: Vec<Diagnostic>,
}

impl Parsed {
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }
}

/// Lex and parse one file.
pub fn parse(src: &str) -> Parsed {
    let lexed = usef_syntax::tokenize(src);
    let mut diagnostics = lexed.diagnostics;
    let (file, parse_diags) = parser::Parser::new(src, lexed.tokens).parse_file();
    diagnostics.extend(parse_diags);
    Parsed { file, diagnostics }
}
