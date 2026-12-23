//! Usef tokens and lexing.
//!
//! [`tokenize`] is the entry point: it runs the raw [`lexer`] and then the
//! [`layout`] pass, and returns the tokens the parser reads. The syntax
//! tree will live here too, so later stages depend on this crate and not
//! on the parser.

pub mod ast;
pub mod layout;
pub mod lexer;
pub mod sexpr;
pub mod token;

pub use token::{Token, TokenKind};

use usef_diagnostics::Diagnostic;
use usef_span::SourceFile;

/// The tokens of one file, after layout, and any lexing problems.
#[derive(Debug, Clone)]
pub struct Lexed {
    pub tokens: Vec<Token>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Lex `src` and apply the layout rules.
pub fn tokenize(src: &str) -> Lexed {
    let (raw, diagnostics) = lexer::lex_raw(src);
    Lexed {
        tokens: layout::layout(&raw),
        diagnostics,
    }
}

/// Write tokens one per line as `line:col KIND [text]`, the same format as
/// the reference dump in `tests/reference/dump_tokens.py`.
pub fn dump_tokens(file: &SourceFile, tokens: &[Token]) -> String {
    let mut out = String::new();
    for t in tokens {
        let pos = file.line_col(t.span.start);
        let (kind, text) = match t.kind {
            TokenKind::Newline => ("NL", None),
            TokenKind::LAngle => ("LANGLE", None),
            TokenKind::RAngle => ("RANGLE", None),
            TokenKind::Name => ("NAME", Some(file.slice(t.span))),
            TokenKind::UName => ("UNAME", Some(file.slice(t.span))),
            TokenKind::Number => ("NUMBER", Some(file.slice(t.span))),
            TokenKind::String => ("STRING", Some(file.slice(t.span))),
            TokenKind::Error => ("ERROR", Some(file.slice(t.span))),
            k => (k.fixed_spelling().expect("fixed token"), None),
        };
        out.push_str(&format!("{pos} {kind}"));
        if let Some(text) = text {
            out.push(' ');
            out.push_str(text);
        }
        out.push('\n');
    }
    out
}
