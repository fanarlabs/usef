//! The raw lexer: turns text into tokens, one line break token per run of
//! line breaks. It does not decide which line breaks matter or which `<`
//! opens type arguments; [`crate::layout`] does that afterwards.

use usef_diagnostics::{Code, Diagnostic};
use usef_span::Span;

use crate::token::{Token, TokenKind};

pub const UNEXPECTED_CHAR: Code = Code("L0001");
pub const UNTERMINATED_STRING: Code = Code("L0002");
pub const NUL_IN_STRING: Code = Code("L0003");

/// Lex `src` into raw tokens. Never fails: text it cannot read becomes an
/// [`TokenKind::Error`] token with a diagnostic, and lexing carries on.
pub fn lex_raw(src: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lx = Lexer {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        tokens: Vec::new(),
        diags: Vec::new(),
    };
    lx.run();
    (lx.tokens, lx.diags)
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    diags: Vec<Diagnostic>,
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

impl Lexer<'_> {
    fn peek(&self, ahead: usize) -> Option<u8> {
        self.bytes.get(self.pos + ahead).copied()
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos)));
    }

    fn run(&mut self) {
        while let Some(b) = self.peek(0) {
            let start = self.pos;
            match b {
                b' ' | b'\t' => self.pos += 1,
                b'\n' => self.newlines(),
                b'\r' if self.peek(1) == Some(b'\n') => self.newlines(),
                b'/' if self.peek(1) == Some(b'/') => {
                    while self.peek(0).is_some_and(|c| c != b'\n') {
                        self.pos += 1;
                    }
                }
                b'a'..=b'z' | b'_' => {
                    self.word();
                    let kind =
                        TokenKind::keyword(&self.src[start..self.pos]).unwrap_or(TokenKind::Name);
                    self.push(kind, start);
                }
                b'A'..=b'Z' => {
                    self.word();
                    self.push(TokenKind::UName, start);
                }
                b'0'..=b'9' => self.number(),
                b'"' => self.string(),
                _ => match self.punct() {
                    Some((kind, len)) => {
                        self.pos += len;
                        self.push(kind, start);
                    }
                    None => self.unexpected(),
                },
            }
        }
    }

    fn word(&mut self) {
        while self.peek(0).is_some_and(is_word) {
            self.pos += 1;
        }
    }

    /// A run of line breaks and the indentation after each, like the
    /// reference grammar's `(\r?\n[\t ]*)+`. A comment ends the run.
    fn newlines(&mut self) {
        let start = self.pos;
        loop {
            match (self.peek(0), self.peek(1)) {
                (Some(b'\n'), _) => self.pos += 1,
                (Some(b'\r'), Some(b'\n')) => self.pos += 2,
                _ => break,
            }
            while matches!(self.peek(0), Some(b' ' | b'\t')) {
                self.pos += 1;
            }
        }
        self.push(TokenKind::Newline, start);
    }

    fn number(&mut self) {
        let start = self.pos;
        let digits = |lx: &mut Self| {
            while lx.peek(0).is_some_and(|c| c.is_ascii_digit() || c == b'_') {
                lx.pos += 1;
            }
        };
        digits(self);
        // A fraction needs a digit right after the dot: `1.minute` is the
        // number 1 followed by `.minute`.
        if self.peek(0) == Some(b'.') && self.peek(1).is_some_and(|c| c.is_ascii_digit()) {
            self.pos += 1;
            digits(self);
        }
        self.push(TokenKind::Number, start);
    }

    fn string(&mut self) {
        let start = self.pos;
        self.pos += 1; // opening quote
        loop {
            match self.peek(0) {
                Some(b'"') => {
                    self.pos += 1;
                    break;
                }
                None | Some(b'\n') => {
                    self.diags.push(
                        Diagnostic::error(UNTERMINATED_STRING, "this string has no closing quote")
                            .primary(Span::new(start, self.pos), "the string starts here")
                            .note("a string must end with `\"` on the same line"),
                    );
                    break;
                }
                Some(b'\r') if self.peek(1) == Some(b'\n') => {
                    self.diags.push(
                        Diagnostic::error(UNTERMINATED_STRING, "this string has no closing quote")
                            .primary(Span::new(start, self.pos), "the string starts here")
                            .note("a string must end with `\"` on the same line"),
                    );
                    break;
                }
                Some(0) => {
                    self.diags.push(
                        Diagnostic::error(
                            NUL_IN_STRING,
                            "a string cannot contain the NUL character",
                        )
                        .primary(Span::new(self.pos, self.pos + 1), "U+0000 here"),
                    );
                    self.pos += 1;
                }
                Some(b'\\') => {
                    // A backslash pair is kept as written. It may not
                    // escape a line break or NUL.
                    match self.peek(1) {
                        Some(b'\n' | 0) | None => self.pos += 1,
                        Some(_) => {
                            self.pos += 1;
                            self.skip_char();
                        }
                    }
                }
                Some(_) => self.skip_char(),
            }
        }
        self.push(TokenKind::String, start);
    }

    /// Step over one whole UTF-8 character.
    fn skip_char(&mut self) {
        let ch = self.src[self.pos..].chars().next().expect("not at end");
        self.pos += ch.len_utf8();
    }

    fn punct(&self) -> Option<(TokenKind, usize)> {
        use TokenKind as T;
        let two = match (self.peek(0)?, self.peek(1)) {
            (b'?', Some(b'.')) => Some(T::QuestionDot),
            (b'?', Some(b':')) => Some(T::Elvis),
            (b'-', Some(b'>')) => Some(T::Arrow),
            (b'=', Some(b'>')) => Some(T::FatArrow),
            (b'=', Some(b'=')) => Some(T::EqEq),
            (b'!', Some(b'=')) => Some(T::NotEq),
            (b'<', Some(b'=')) => Some(T::LtEq),
            (b'>', Some(b'=')) => Some(T::GtEq),
            (b'&', Some(b'&')) => Some(T::AndAnd),
            (b'|', Some(b'|')) => Some(T::OrOr),
            _ => None,
        };
        if let Some(k) = two {
            return Some((k, 2));
        }
        if self.bytes[self.pos..].starts_with(b"!in") && !self.peek(3).is_some_and(is_word) {
            return Some((T::NotIn, 3));
        }
        let one = match self.peek(0)? {
            b'(' => T::LParen,
            b')' => T::RParen,
            b'[' => T::LBracket,
            b']' => T::RBracket,
            b'{' => T::LBrace,
            b'}' => T::RBrace,
            b',' => T::Comma,
            b':' => T::Colon,
            b'.' => T::Dot,
            b'?' => T::Question,
            b'=' => T::Eq,
            b'!' => T::Bang,
            b'<' => T::Lt,
            b'>' => T::Gt,
            b'+' => T::Plus,
            b'-' => T::Minus,
            b'*' => T::Star,
            b'/' => T::Slash,
            b'|' => T::Pipe,
            _ => return None,
        };
        Some((one, 1))
    }

    fn unexpected(&mut self) {
        let start = self.pos;
        let ch = self.src[start..].chars().next().expect("not at end");
        self.skip_char();
        let shown = match ch {
            '\0' => "U+0000".to_string(),
            '\r' => "a carriage return".to_string(),
            c if c.is_control() => format!("U+{:04X}", c as u32),
            c => format!("`{c}`"),
        };
        let mut d = Diagnostic::error(UNEXPECTED_CHAR, format!("unexpected character {shown}"))
            .primary(Span::new(start, self.pos), "not part of any Usef token");
        if let Some(hint) = hint_for(ch) {
            d = d.note(hint);
        }
        self.diags.push(d);
        self.push(TokenKind::Error, start);
    }
}

fn hint_for(ch: char) -> Option<&'static str> {
    Some(match ch {
        '&' => "Usef writes logical and as `&&`",
        '\'' => "strings use double quotes: \"like this\"",
        ';' => "Usef separates items with line breaks, not `;`",
        '\r' => "line breaks must be `\\n` or `\\r\\n`",
        '%' => "there is no `%` operator",
        _ => return None,
    })
}
