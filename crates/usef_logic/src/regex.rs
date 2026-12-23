//! Usef patterns as SMT-LIB regular expressions.
//!
//! A pattern matches the whole string and uses only regular features:
//! classes, `.`, `*` `+` `?`, `{n}`, `{m,n}`, `|` and groups. Escapes are
//! `\n` `\r` `\t`, `\xHH`, `\uHHHH`, `\u{H...}`, `\s` and a backslash
//! before punctuation. The checker already rejected anything else.

use crate::sx::{Sx, a, app, string};

/// The 25 Unicode White_Space code points, as the spec spells out `\s`.
const WHITE_SPACE: &[u32] = &[
    0x9, 0xA, 0xB, 0xC, 0xD, 0x20, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004,
    0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000,
];

pub fn translate(pattern: &str) -> Option<Sx> {
    let chars: Vec<char> = pattern.chars().collect();
    let mut p = Parser { chars, pos: 0 };
    let re = p.alternation()?;
    (p.pos == p.chars.len()).then_some(re)
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

fn union(mut xs: Vec<Sx>) -> Sx {
    if xs.len() == 1 {
        xs.pop().unwrap()
    } else {
        app("re.union", xs)
    }
}

fn concat(mut xs: Vec<Sx>) -> Sx {
    match xs.len() {
        0 => app("str.to_re", vec![string("")]),
        1 => xs.pop().unwrap(),
        _ => app("re.++", xs),
    }
}

fn lit(c: char) -> Sx {
    app("str.to_re", vec![string(&c.to_string())])
}

fn range(lo: char, hi: char) -> Sx {
    app(
        "re.range",
        vec![string(&lo.to_string()), string(&hi.to_string())],
    )
}

fn white_space() -> Sx {
    union(
        WHITE_SPACE
            .iter()
            .filter_map(|c| char::from_u32(*c))
            .map(lit)
            .collect(),
    )
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(c) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn alternation(&mut self) -> Option<Sx> {
        let mut alts = vec![self.sequence()?];
        while self.eat('|') {
            alts.push(self.sequence()?);
        }
        Some(union(alts))
    }

    fn sequence(&mut self) -> Option<Sx> {
        let mut items = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let atom = self.atom()?;
            items.push(self.quantified(atom)?);
        }
        Some(concat(items))
    }

    fn quantified(&mut self, atom: Sx) -> Option<Sx> {
        let mut re = atom;
        loop {
            match self.peek() {
                Some('*') => {
                    self.pos += 1;
                    re = app("re.*", vec![re]);
                }
                Some('+') => {
                    self.pos += 1;
                    re = app("re.+", vec![re]);
                }
                Some('?') => {
                    self.pos += 1;
                    re = app("re.opt", vec![re]);
                }
                Some('{') => {
                    let save = self.pos;
                    self.pos += 1;
                    let lo = self.number();
                    let (lo, hi) = match (lo, self.peek()) {
                        (Some(n), Some('}')) => (n, n),
                        (Some(n), Some(',')) => {
                            self.pos += 1;
                            (n, self.number()?)
                        }
                        _ => {
                            // a brace that isn't a count is a literal brace
                            self.pos = save;
                            return Some(re);
                        }
                    };
                    if !self.eat('}') {
                        return None;
                    }
                    re = Sx::L(vec![
                        Sx::L(vec![
                            a("_"),
                            a("re.loop"),
                            a(lo.to_string()),
                            a(hi.to_string()),
                        ]),
                        re,
                    ]);
                }
                _ => return Some(re),
            }
        }
    }

    fn number(&mut self) -> Option<u32> {
        let start = self.pos;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.pos += 1;
        }
        self.chars[start..self.pos]
            .iter()
            .collect::<String>()
            .parse()
            .ok()
    }

    fn atom(&mut self) -> Option<Sx> {
        let c = self.peek()?;
        self.pos += 1;
        match c {
            '.' => Some(a("re.allchar")),
            '(' => {
                let inner = self.alternation()?;
                self.eat(')').then_some(inner)
            }
            '[' => self.class(),
            '\\' => match self.escape()? {
                Esc::Char(c) => Some(lit(c)),
                Esc::Space => Some(white_space()),
            },
            c => Some(lit(c)),
        }
    }

    fn escape(&mut self) -> Option<Esc> {
        let c = self.peek()?;
        self.pos += 1;
        let hex = |s: String| u32::from_str_radix(&s, 16).ok().and_then(char::from_u32);
        Some(match c {
            'n' => Esc::Char('\n'),
            'r' => Esc::Char('\r'),
            't' => Esc::Char('\t'),
            's' => Esc::Space,
            'x' => {
                let s: String = self.chars.get(self.pos..self.pos + 2)?.iter().collect();
                self.pos += 2;
                Esc::Char(hex(s)?)
            }
            'u' if self.peek() == Some('{') => {
                self.pos += 1;
                let start = self.pos;
                while self.peek().is_some_and(|c| c != '}') {
                    self.pos += 1;
                }
                let s: String = self.chars[start..self.pos].iter().collect();
                self.eat('}');
                Esc::Char(hex(s)?)
            }
            'u' => {
                let s: String = self.chars.get(self.pos..self.pos + 4)?.iter().collect();
                self.pos += 4;
                Esc::Char(hex(s)?)
            }
            c if c.is_ascii_punctuation() => Esc::Char(c),
            _ => return None,
        })
    }

    fn class(&mut self) -> Option<Sx> {
        let negated = self.eat('^');
        let mut parts = Vec::new();
        let mut first = true;
        loop {
            let c = self.peek()?;
            if c == ']' && !first {
                self.pos += 1;
                break;
            }
            first = false;
            self.pos += 1;
            let lo = match c {
                '\\' => match self.escape()? {
                    Esc::Char(c) => c,
                    Esc::Space => {
                        parts.push(white_space());
                        continue;
                    }
                },
                c => c,
            };
            if self.peek() == Some('-') && self.chars.get(self.pos + 1).is_some_and(|c| *c != ']') {
                self.pos += 1;
                let h = self.peek()?;
                self.pos += 1;
                let hi = if h == '\\' {
                    match self.escape()? {
                        Esc::Char(c) => c,
                        Esc::Space => return None,
                    }
                } else {
                    h
                };
                parts.push(range(lo, hi));
            } else {
                parts.push(lit(lo));
            }
        }
        let set = union(parts);
        Some(if negated {
            app("re.inter", vec![a("re.allchar"), app("re.comp", vec![set])])
        } else {
            set
        })
    }
}

enum Esc {
    Char(char),
    Space,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn translates() {
        assert_eq!(
            translate("[A-Z]{3}-[0-9]{4}").unwrap().to_string(),
            "(re.++ ((_ re.loop 3 3) (re.range \"A\" \"Z\")) (str.to_re \"-\") ((_ re.loop 4 4) (re.range \"0\" \"9\")))"
        );
        assert!(translate("[a-z_][a-z0-9_]{0,62}").is_some());
        assert!(translate("[\\x00-\\x7F]*").is_some());
        assert!(translate("\\s*").is_some());
        assert!(translate(".*[\\n\\r\\x85\\u2028\\u2029].*").is_some());
        assert!(translate("(ab|c)+").is_some());
        assert!(translate("(ab").is_none());
    }
}
