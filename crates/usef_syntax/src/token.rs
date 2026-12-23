//! Token kinds.

use usef_span::Span;

macro_rules! token_kinds {
    (
        fixed { $( $fixed:ident => $spelling:literal, )* }
        keywords { $( $kw:ident => $kw_spelling:literal, )* }
    ) => {
        /// What a token is. Names, numbers and strings carry no text: read
        /// it from the source with the token's span.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum TokenKind {
            /// A value name: starts with a lower-case letter or `_`.
            Name,
            /// A type or module name: starts with an upper-case letter.
            UName,
            Number,
            String,
            /// A significant line break (see [`crate::layout`]).
            Newline,
            /// `<` opening a type argument or type parameter list.
            LAngle,
            /// `>` closing a type argument or type parameter list.
            RAngle,
            /// Text the lexer could not read. A diagnostic was reported.
            Error,
            $( $fixed, )*
            $( $kw, )*
        }

        impl TokenKind {
            /// How the token is written, for keywords and punctuation.
            pub fn fixed_spelling(self) -> Option<&'static str> {
                match self {
                    $( TokenKind::$fixed => Some($spelling), )*
                    $( TokenKind::$kw => Some($kw_spelling), )*
                    TokenKind::LAngle => Some("<"),
                    TokenKind::RAngle => Some(">"),
                    _ => None,
                }
            }

            /// The keyword spelled `word`, if it is one.
            pub fn keyword(word: &str) -> Option<TokenKind> {
                match word {
                    $( $kw_spelling => Some(TokenKind::$kw), )*
                    _ => None,
                }
            }

            pub fn is_keyword(self) -> bool {
                matches!(self, $( TokenKind::$kw )|*)
            }
        }
    };
}

token_kinds! {
    fixed {
        LParen => "(",
        RParen => ")",
        LBracket => "[",
        RBracket => "]",
        LBrace => "{",
        RBrace => "}",
        Comma => ",",
        Colon => ":",
        Dot => ".",
        QuestionDot => "?.",
        Question => "?",
        Elvis => "?:",
        Arrow => "->",
        FatArrow => "=>",
        Eq => "=",
        EqEq => "==",
        NotEq => "!=",
        Bang => "!",
        NotIn => "!in",
        Lt => "<",
        LtEq => "<=",
        Gt => ">",
        GtEq => ">=",
        Plus => "+",
        Minus => "-",
        Star => "*",
        Slash => "/",
        AndAnd => "&&",
        OrOr => "||",
        Pipe => "|",
    }
    keywords {
        KwAction => "action",
        KwAfter => "after",
        KwAs => "as",
        KwAuto => "auto",
        KwBefore => "before",
        KwChanges => "changes",
        KwElse => "else",
        KwError => "error",
        KwErrors => "errors",
        KwExpose => "expose",
        KwExternal => "external",
        KwFails => "fails",
        KwFalse => "false",
        KwFn => "fn",
        KwIf => "if",
        KwIn => "in",
        KwIs => "is",
        KwIt => "it",
        KwLemma => "lemma",
        KwMigration => "migration",
        KwModule => "module",
        KwNeeds => "needs",
        KwNull => "null",
        KwOn => "on",
        KwPerform => "perform",
        KwPub => "pub",
        KwRule => "rule",
        KwState => "state",
        KwStore => "store",
        KwSystem => "system",
        KwThen => "then",
        KwTrue => "true",
        KwTrust => "trust",
        KwType => "type",
        KwUse => "use",
        KwWhen => "when",
        KwWithin => "within",
    }
}

/// One token and where it is in the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl Token {
    pub fn new(kind: TokenKind, span: Span) -> Self {
        Token { kind, span }
    }
}
