//! Real results as examples.
//!
//! When a question about text can't be settled, the cause is usually a
//! trusted lemma that Z3 must instantiate "for every" string. Instead of
//! the lemmas, the solver can be given the real results of Std's text
//! functions on a set of candidate strings, and asked for an example that
//! only calls them on those strings. Every call in such an example is a
//! call the build really made, so the example is real. Finding none says
//! nothing: the answer stays unknown. This never proves anything.
//!
//! The candidates are known troublemakers, the contract's own string
//! literals, and a few strings that fit each of the program's string
//! types (asked of Z3), in upper and lower case, plus the results of the
//! functions on all of those.

use std::collections::{BTreeSet, HashMap};
use std::time::Duration;

use usef_hir::{DefKind, Program, Ty, TypeBody};

use crate::enc::{Enc, Env, Mode};
use crate::sx::{self, Sx, and, app, eq, int, or, string};

/// A query with the text functions left to a table (see the module doc).
#[derive(Clone, Debug)]
pub struct Witness {
    pub(crate) declarations: String,
    /// The assertions, without lemmas about the tabled functions.
    pub(crate) asserts: Vec<Sx>,
    /// Every Id one of a few plain names.
    pub(crate) pool: String,
    /// Each call of a function in the table: its name and arguments.
    pub calls: Vec<(String, Vec<Sx>)>,
    /// What is still encoded loosely, as `Query::approx`.
    pub(crate) approx: Vec<String>,
    /// The string and whole-number literals the query uses.
    pub texts: Vec<String>,
    pub ints: Vec<i64>,
}

/// A value passed to or returned by a real function.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    Text(String),
    Int(i64),
    Bool(bool),
}

impl Value {
    fn sx(&self) -> Sx {
        match self {
            Value::Text(s) => string(s),
            Value::Int(n) => int(*n),
            Value::Bool(b) => sx::a(if *b { "true" } else { "false" }),
        }
    }
}

/// The kinds of value a real function takes and gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Text,
    Int,
    Bool,
}

/// A Std function without a body whose real results can be tabled: its
/// parameters are text or whole numbers, and so is its result (or a Bool).
#[derive(Clone, Debug)]
pub struct RealFn {
    /// Qualified, as `Text.fold`.
    pub name: String,
    pub params: Vec<Kind>,
    pub result: Kind,
}

/// One real call: the function, its arguments and what it returned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub fun: String,
    pub args: Vec<Value>,
    pub result: Value,
}

fn kind(e: &Enc, ty: &Ty) -> Option<Kind> {
    match e.base(ty) {
        Ty::String => Some(Kind::Text),
        Ty::Int => Some(Kind::Int),
        Ty::Bool => Some(Kind::Bool),
        _ => None,
    }
}

/// Std's functions without a body that can be tabled.
pub fn real_functions(p: &Program) -> Vec<RealFn> {
    let e = Enc::new(p, 1);
    let mut out = Vec::new();
    for (mi, m) in p.modules.iter().enumerate() {
        if !m.is_std {
            continue;
        }
        for (i, d) in m.defs.iter().enumerate() {
            let DefKind::Fn(f) = &d.kind else { continue };
            if f.body.is_some() || !f.type_params.is_empty() || f.reads_state {
                continue;
            }
            let params: Option<Vec<Kind>> = f.params.iter().map(|x| kind(&e, &x.ty)).collect();
            let (Some(params), Some(result)) = (params, kind(&e, &f.ret)) else {
                continue;
            };
            out.push(RealFn {
                name: p.qualified_name(usef_hir::DefId {
                    module: usef_hir::ModuleId(mi as u32),
                    index: i as u32,
                }),
                params,
                result,
            });
        }
    }
    out
}

/// The names the solver knows the real functions by.
pub(crate) fn solver_names(p: &Program) -> BTreeSet<String> {
    real_functions(p)
        .into_iter()
        .map(|f| format!("|{}|", f.name))
        .collect()
}

/// Strings known to break text functions.
const TROUBLEMAKERS: &[&str] = &[
    "",
    " ",
    "a",
    "A",
    "abc",
    "ABC",
    " a ",
    "a b",
    "\t",
    "\n",
    "\u{a0}",
    "ß",
    "ẞ",
    "İ",
    "ı",
    "ς",
    "σ",
    "Σ",
    "ΌΣΟΣ",
    "e\u{301}",
    "é",
    "É",
    "ǅ",
    "ﬃ",
    "Å",
    "K",
    "😀",
    "𐐀",
    "x\u{200d}",
];

/// Whole numbers to try: small ones and the contract's own.
const INTS: &[i64] = &[0, 1, 2, 3, 5, 10, 80, 100];

/// The candidate strings and whole numbers for a program whose queries
/// have these witnesses.
pub fn candidates<'w>(
    p: &Program,
    witnesses: impl IntoIterator<Item = &'w Witness>,
    timeout: Duration,
) -> (Vec<String>, Vec<i64>) {
    // the contract's own strings first: the first few rows are tried alone
    let mut texts: Vec<String> = Vec::new();
    let mut ints: BTreeSet<i64> = INTS.iter().copied().collect();
    for w in witnesses {
        texts.extend(w.texts.iter().cloned());
        ints.extend(w.ints.iter().copied().filter(|n| (0..=1000).contains(n)));
    }
    // a few strings that fit each of the program's string types
    let solver = usef_solver::Solver::z3(timeout);
    for (mi, m) in p.modules.iter().enumerate() {
        for (i, d) in m.defs.iter().enumerate() {
            let DefKind::Type(t) = &d.kind else { continue };
            if !matches!(t.body, TypeBody::Alias { .. }) || !t.params.is_empty() {
                continue;
            }
            let ty = Ty::Named {
                def: usef_hir::DefId {
                    module: usef_hir::ModuleId(mi as u32),
                    index: i as u32,
                },
                args: Vec::new(),
            };
            texts.extend(fitting(p, &solver, &ty, 3));
        }
    }
    texts.extend(TROUBLEMAKERS.iter().map(|s| s.to_string()));
    // in upper and lower case too
    let cased: Vec<String> = texts
        .iter()
        .flat_map(|s| [s.to_lowercase(), s.to_uppercase()])
        .collect();
    texts.extend(cased);
    // only what the door lets in: no request holds anything else
    let mut seen = BTreeSet::new();
    texts.retain(|s| door_text(s) && seen.insert(s.clone()));
    (texts, ints.into_iter().collect())
}

/// Up to `n` different strings of a type, if it is a string type.
fn fitting(p: &Program, solver: &usef_solver::Solver, ty: &Ty, n: usize) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for _ in 0..n {
        let mut e = Enc::new(p, 1);
        if e.base(ty) != Ty::String {
            return out;
        }
        let x = e.declare_value("sample", ty);
        let env = Env::new(usef_hir::ModuleId(0), usef_hir::StateView::Before);
        let inv = e.inv(ty, x.clone(), &env);
        e.assume(None, inv);
        for s in &out {
            e.assume(None, sx::not(eq(x.clone(), string(s))));
        }
        e.close();
        let script = format!("{}(get-value ({x}))\n", e.script(Mode::Pooled).0);
        let Ok(text) = solver.run(&script) else {
            return out;
        };
        if !text.lines().any(|l| l.trim() == "sat") {
            return out;
        }
        let Some(start) = text.find("((") else {
            return out;
        };
        let Some(Sx::L(pairs)) = sx::parse(&text[start..]) else {
            return out;
        };
        let Some(Sx::L(pair)) = pairs.first() else {
            return out;
        };
        let Some(Sx::A(lit)) = pair.get(1) else {
            return out;
        };
        match sx::unquote(lit) {
            Some(s) if !out.contains(&s) => out.push(s),
            _ => return out,
        }
    }
    out
}

/// The calls to make: every function on every candidate (only small
/// whole numbers when a function takes more than one argument).
pub fn jobs(fns: &[RealFn], texts: &[String], ints: &[i64]) -> Vec<(String, Vec<Value>)> {
    let mut out = Vec::new();
    for f in fns {
        let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
        for k in &f.params {
            let values: Vec<Value> = match k {
                Kind::Text => texts.iter().cloned().map(Value::Text).collect(),
                Kind::Int => ints.iter().copied().map(Value::Int).collect(),
                Kind::Bool => vec![Value::Bool(false), Value::Bool(true)],
            };
            tuples = tuples
                .into_iter()
                .flat_map(|t| {
                    values.iter().map(move |v| {
                        let mut t = t.clone();
                        t.push(v.clone());
                        t
                    })
                })
                .collect();
        }
        out.extend(tuples.into_iter().map(|t| (f.name.clone(), t)));
    }
    out
}

impl Witness {
    /// The question asked with only the tabled calls allowed (at most
    /// `rows` rows a call, the first ones, when given). Each call
    /// becomes a constant held to one row of the table, so the solver
    /// sees no function at all, only strings. `None` when some call has
    /// no row the table could give it.
    pub fn script(&self, table: &[Call], rows: Option<usize>) -> Option<String> {
        // inner calls first, so an outer call's arguments are rewritten
        let mut order: Vec<usize> = (0..self.calls.len()).collect();
        order.sort_by_key(|&i| {
            self.calls[i]
                .1
                .iter()
                .map(|x| x.to_string().len())
                .sum::<usize>()
        });
        let mut names: HashMap<Sx, Sx> = HashMap::new();
        let mut decls = String::new();
        let mut facts: Vec<Sx> = Vec::new();
        for i in order {
            let (f, args) = &self.calls[i];
            let rows: Vec<&Call> = table
                .iter()
                .filter(|c| &c.fun == f && c.args.len() == args.len())
                .take(rows.unwrap_or(usize::MAX))
                .collect();
            let first = rows.first()?;
            let args: Vec<Sx> = args.iter().map(|x| rewrite(x, &names)).collect();
            let r = sx::a(format!("|real!{i}|"));
            let sort = match first.result {
                Value::Text(_) => "String",
                Value::Int(_) => "Int",
                Value::Bool(_) => "Bool",
            };
            decls.push_str(&format!("(declare-const {r} {sort})\n"));
            facts.push(or(rows
                .iter()
                .map(|c| {
                    let mut all: Vec<Sx> = args
                        .iter()
                        .zip(&c.args)
                        .map(|(x, v)| eq(x.clone(), v.sx()))
                        .collect();
                    all.push(eq(r.clone(), c.result.sx()));
                    and(all)
                })
                .collect()));
            names.insert(app(format!("|{f}|"), args), r);
        }
        let mut out = format!("{}{decls}", self.declarations);
        for x in self.asserts.iter().map(|x| rewrite(x, &names)).chain(facts) {
            out.push_str(&format!("(assert {x})\n"));
        }
        out.push_str(&self.pool);
        out.push_str("(check-sat)\n");
        Some(out)
    }
}

/// `x` with each tabled call replaced by its constant.
fn rewrite(x: &Sx, names: &HashMap<Sx, Sx>) -> Sx {
    let y = match x {
        Sx::L(xs) => Sx::L(xs.iter().map(|y| rewrite(y, names)).collect()),
        _ => x.clone(),
    };
    names.get(&y).cloned().unwrap_or(y)
}

/// Text the door lets in: no U+0000 and nothing above U+2FFFF.
pub fn door_text(s: &str) -> bool {
    s.chars().all(|c| c != '\0' && (c as u32) <= 0x2FFFF)
}
