//! The layout pass: decides which `<` and `>` are type-argument brackets
//! and which line breaks are significant.
//!
//! This mirrors the post-lexer of the reference parser
//! (`tests/reference/usefparse.py`) step for step, so both read every file
//! the same way.
//!
//! **Type arguments.** A `<` opens a type argument list when it touches an
//! upper-case name with no space in between (`Map<K, V>`), or when it
//! follows the name of a `fn` or `lemma` (`fn first<T>(...)`). Any other
//! `<` is "less than". Inside such a list a `>` closes it, and `>=` closes
//! it followed by `=`.
//!
//! **Line breaks.** Comment lines count as blank lines. A line break
//! separates items, except when
//! - it is inside `( )`, `[ ]` or `< >`,
//! - it follows another kept line break or starts the file,
//! - the line before ends with an operator, a comma or an open bracket
//!   ([`continues_after`]),
//! - the next line starts with `.`, `?.`, a closing bracket or a clause
//!   word ([`continues_before`]),
//! - or nothing follows it.

use crate::token::{Token, TokenKind};
use usef_span::Span;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Open {
    Paren,
    Bracket,
    Brace,
    Angle,
}

/// Apply the layout rules to raw tokens from [`crate::lexer::lex_raw`].
pub fn layout(raw: &[Token]) -> Vec<Token> {
    use TokenKind as T;

    // Pass 1: brackets and type arguments. For each line break, remember
    // the innermost open bracket.
    let mut res: Vec<(Token, Option<Open>)> = Vec::with_capacity(raw.len());
    let mut stack: Vec<Open> = Vec::new();
    for &tok in raw {
        if tok.kind == T::Lt && opens_type_args(&res, tok) {
            stack.push(Open::Angle);
            res.push((Token::new(T::LAngle, tok.span), None));
            continue;
        }
        if matches!(tok.kind, T::Gt | T::GtEq) && stack.last() == Some(&Open::Angle) {
            stack.pop();
            let s = tok.span.start as usize;
            res.push((Token::new(T::RAngle, Span::new(s, s + 1)), None));
            if tok.kind == T::GtEq {
                res.push((Token::new(T::Eq, Span::new(s + 1, s + 2)), None));
            }
            continue;
        }
        match tok.kind {
            T::LParen => stack.push(Open::Paren),
            T::LBracket => stack.push(Open::Bracket),
            T::LBrace => stack.push(Open::Brace),
            // Like the reference, a closer pops whatever is open.
            T::RParen | T::RBracket | T::RBrace => {
                stack.pop();
            }
            _ => {}
        }
        if tok.kind == T::Newline && res.last().is_some_and(|(t, _)| t.kind == T::Newline) {
            // Only a comment separates the two: a comment line counts as a
            // blank line.
            continue;
        }
        let top = if tok.kind == T::Newline {
            stack.last().copied()
        } else {
            None
        };
        res.push((tok, top));
    }

    // Pass 2: drop line breaks that do not end an item.
    let mut out: Vec<Token> = Vec::with_capacity(res.len());
    for (i, &(tok, top)) in res.iter().enumerate() {
        if tok.kind == T::Newline {
            if matches!(top, Some(Open::Paren | Open::Bracket | Open::Angle)) {
                continue;
            }
            match out.last() {
                None => continue,
                Some(prev) if prev.kind == T::Newline || continues_after(prev.kind) => continue,
                _ => {}
            }
            match res.get(i + 1) {
                None => continue,
                Some((next, _)) if continues_before(next.kind) => continue,
                _ => {}
            }
        }
        out.push(tok);
    }
    while out.last().is_some_and(|t| t.kind == T::Newline) {
        out.pop();
    }
    out
}

fn opens_type_args(before: &[(Token, Option<Open>)], lt: Token) -> bool {
    let n = before.len();
    let Some((prev, _)) = before.last() else {
        return false;
    };
    match prev.kind {
        TokenKind::UName => prev.span.end == lt.span.start,
        TokenKind::Name => {
            n >= 2 && matches!(before[n - 2].0.kind, TokenKind::KwFn | TokenKind::KwLemma)
        }
        _ => false,
    }
}

/// A line ending with one of these tokens continues on the next line.
pub fn continues_after(kind: TokenKind) -> bool {
    use TokenKind as T;
    matches!(
        kind,
        T::AndAnd
            | T::OrOr
            | T::FatArrow
            | T::EqEq
            | T::NotEq
            | T::Lt
            | T::LtEq
            | T::Gt
            | T::GtEq
            | T::Plus
            | T::Minus
            | T::Star
            | T::Slash
            | T::Elvis
            | T::Eq
            | T::Comma
            | T::Arrow
            | T::KwIn
            | T::NotIn
            | T::KwIs
            | T::KwWhen
            | T::LParen
            | T::LBracket
            | T::LBrace
            | T::LAngle
            | T::Dot
            | T::QuestionDot
            | T::Pipe
            | T::KwElse
    )
}

/// A line starting with one of these tokens continues the line before.
/// Binary operators are not here: a line that continues must end with its
/// operator, so a line never depends on the one after it.
pub fn continues_before(kind: TokenKind) -> bool {
    use TokenKind as T;
    matches!(
        kind,
        T::Dot
            | T::QuestionDot
            | T::RParen
            | T::RBracket
            | T::RBrace
            | T::RAngle
            | T::Arrow
            | T::KwElse
            | T::KwErrors
            | T::KwOn
            | T::KwWithin
    )
}
