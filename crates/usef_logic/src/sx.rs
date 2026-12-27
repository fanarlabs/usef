//! SMT-LIB terms as S-expressions.

use std::fmt;

/// An S-expression: an atom or a list.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Sx {
    A(String),
    L(Vec<Sx>),
}

impl fmt::Display for Sx {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sx::A(s) => f.write_str(s),
            Sx::L(xs) => {
                f.write_str("(")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{x}")?;
                }
                f.write_str(")")
            }
        }
    }
}

pub fn a(s: impl Into<String>) -> Sx {
    Sx::A(s.into())
}

/// A quoted symbol: `|Todos.todos@before|`. Pipes and backslashes can't
/// appear inside, so they are dropped.
pub fn sym(s: &str) -> Sx {
    Sx::A(format!("|{}|", s.replace(['|', '\\'], "")))
}

pub fn app(f: impl Into<String>, args: Vec<Sx>) -> Sx {
    let mut v = vec![a(f)];
    v.extend(args);
    Sx::L(v)
}

/// Apply a quoted symbol.
pub fn call(f: &Sx, args: Vec<Sx>) -> Sx {
    if args.is_empty() {
        return f.clone();
    }
    let mut v = vec![f.clone()];
    v.extend(args);
    Sx::L(v)
}

pub fn tru() -> Sx {
    a("true")
}

pub fn fls() -> Sx {
    a("false")
}

pub fn int(n: i64) -> Sx {
    if n < 0 {
        app("-", vec![a(n.unsigned_abs().to_string())])
    } else {
        a(n.to_string())
    }
}

pub fn and(xs: Vec<Sx>) -> Sx {
    let mut out = Vec::new();
    for x in xs {
        if x == tru() {
            continue;
        }
        if x == fls() {
            return fls();
        }
        match x {
            Sx::L(ref v) if v.first() == Some(&a("and")) => out.extend(v[1..].iter().cloned()),
            x => out.push(x),
        }
    }
    match out.len() {
        0 => tru(),
        1 => out.pop().unwrap(),
        _ => app("and", out),
    }
}

/// The facts an `and` joins, or the one fact itself.
pub fn conjuncts(x: &Sx) -> Vec<Sx> {
    match x {
        Sx::L(v) if v.first() == Some(&a("and")) => v[1..].to_vec(),
        x if *x == tru() => Vec::new(),
        x => vec![x.clone()],
    }
}

/// The elements of a list that is written out (`List.of(a, b)`, or
/// lists like it joined): every element is known by position.
pub fn written_list(x: &Sx) -> Option<Vec<Sx>> {
    let Sx::L(v) = x else { return None };
    match v.first() {
        Some(h) if *h == a("seq.unit") && v.len() == 2 => Some(vec![v[1].clone()]),
        Some(h) if *h == a("seq.++") => {
            let mut out = Vec::new();
            for part in &v[1..] {
                out.extend(written_list(part)?);
            }
            Some(out)
        }
        Some(h) if *h == a("as") && v.get(1) == Some(&a("seq.empty")) => Some(Vec::new()),
        _ => None,
    }
}

pub fn or(xs: Vec<Sx>) -> Sx {
    let mut out = Vec::new();
    for x in xs {
        if x == fls() {
            continue;
        }
        if x == tru() {
            return tru();
        }
        out.push(x);
    }
    match out.len() {
        0 => fls(),
        1 => out.pop().unwrap(),
        _ => app("or", out),
    }
}

pub fn not(x: Sx) -> Sx {
    if x == tru() {
        return fls();
    }
    if x == fls() {
        return tru();
    }
    if let Sx::L(v) = &x
        && v.len() == 2
        && v[0] == a("not")
    {
        return v[1].clone();
    }
    app("not", vec![x])
}

pub fn implies(p: Sx, q: Sx) -> Sx {
    if p == tru() {
        return q;
    }
    if p == fls() || q == tru() {
        return tru();
    }
    app("=>", vec![p, q])
}

pub fn eq(x: Sx, y: Sx) -> Sx {
    if x == y {
        return tru();
    }
    // a value equal to a written-out list: its length and each of its
    // positions are said outright too. They follow from the equality, so
    // the meaning is the same, and the solver no longer has to take the
    // list apart itself (which it often fails to do in time).
    let spelled = match (written_list(&x), written_list(&y)) {
        (Some(items), None) if !items.is_empty() => Some((y.clone(), items)),
        (None, Some(items)) if !items.is_empty() => Some((x.clone(), items)),
        _ => None,
    };
    let whole = app("=", vec![x, y]);
    let Some((list, items)) = spelled else {
        return whole;
    };
    let mut all = vec![
        whole,
        app(
            "=",
            vec![app("seq.len", vec![list.clone()]), int(items.len() as i64)],
        ),
    ];
    for (i, item) in items.into_iter().enumerate() {
        all.push(app(
            "=",
            vec![app("seq.nth", vec![list.clone(), int(i as i64)]), item],
        ));
    }
    and(all)
}

pub fn ite(c: Sx, t: Sx, e: Sx) -> Sx {
    if c == tru() || t == e {
        return t;
    }
    if c == fls() {
        return e;
    }
    app("ite", vec![c, t, e])
}

pub fn plus(xs: Vec<Sx>, zero: Sx) -> Sx {
    let xs: Vec<Sx> = xs
        .into_iter()
        .filter(|x| *x != a("0") && *x != a("0.0"))
        .collect();
    match xs.len() {
        0 => zero,
        1 => xs.into_iter().next().unwrap(),
        _ => app("+", xs),
    }
}

/// A string literal. Everything outside printable ASCII, and the
/// backslash, is written as `\u{...}`; a quote is doubled.
pub fn string(s: &str) -> Sx {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\"\""),
            ' '..='~' if c != '\\' => out.push(c),
            c => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
        }
    }
    out.push('"');
    Sx::A(out)
}

/// Read one s-expression, as a solver prints it. String literals stay
/// atoms with their quotes; see [`unquote`].
pub fn parse(text: &str) -> Option<Sx> {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    let x = parse_at(&chars, &mut i)?;
    Some(x)
}

fn parse_at(c: &[char], i: &mut usize) -> Option<Sx> {
    while *i < c.len() && c[*i].is_whitespace() {
        *i += 1;
    }
    match c.get(*i)? {
        '(' => {
            *i += 1;
            let mut xs = Vec::new();
            loop {
                while *i < c.len() && c[*i].is_whitespace() {
                    *i += 1;
                }
                match c.get(*i)? {
                    ')' => {
                        *i += 1;
                        return Some(Sx::L(xs));
                    }
                    _ => xs.push(parse_at(c, i)?),
                }
            }
        }
        ')' => None,
        '"' => {
            let start = *i;
            *i += 1;
            loop {
                match c.get(*i)? {
                    '"' if c.get(*i + 1) == Some(&'"') => *i += 2,
                    '"' => {
                        *i += 1;
                        break;
                    }
                    _ => *i += 1,
                }
            }
            Some(Sx::A(c[start..*i].iter().collect()))
        }
        '|' => {
            let start = *i;
            *i += 1;
            while *c.get(*i)? != '|' {
                *i += 1;
            }
            *i += 1;
            Some(Sx::A(c[start..*i].iter().collect()))
        }
        _ => {
            let start = *i;
            while *i < c.len() && !c[*i].is_whitespace() && c[*i] != '(' && c[*i] != ')' {
                *i += 1;
            }
            Some(Sx::A(c[start..*i].iter().collect()))
        }
    }
}

/// The text of a string literal the solver printed: `""` is a quote, and
/// `\u{..}` a code point.
pub fn unquote(lit: &str) -> Option<String> {
    let body = lit.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::new();
    let mut it = body.chars().peekable();
    while let Some(ch) = it.next() {
        match ch {
            '"' => {
                it.next();
                out.push('"');
            }
            '\\' if it.peek() == Some(&'u') => {
                it.next();
                let mut hex = String::new();
                if it.peek() == Some(&'{') {
                    it.next();
                    for h in it.by_ref() {
                        if h == '}' {
                            break;
                        }
                        hex.push(h);
                    }
                } else {
                    for _ in 0..4 {
                        hex.push(it.next()?);
                    }
                }
                out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
            }
            c => out.push(c),
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads() {
        let x = parse("((|a b| true) (x \"q\"\"\\u{41}\"))").unwrap();
        let Sx::L(pairs) = &x else { panic!() };
        assert_eq!(pairs.len(), 2);
        let Sx::L(p) = &pairs[1] else { panic!() };
        let Sx::A(lit) = &p[1] else { panic!() };
        assert_eq!(unquote(lit).as_deref(), Some("q\"A"));
    }

    #[test]
    fn prints() {
        assert_eq!(
            and(vec![tru(), a("x"), and(vec![a("y"), a("z")])]).to_string(),
            "(and x y z)"
        );
        assert_eq!(
            string("a\"b\\c é").to_string(),
            "\"a\"\"b\\u{5c}c \\u{e9}\""
        );
        assert_eq!(
            sym("Todos.todos@before").to_string(),
            "|Todos.todos@before|"
        );
        assert_eq!(int(-3).to_string(), "(- 3)");
    }
}
