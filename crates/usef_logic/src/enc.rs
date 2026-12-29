//! The encoder: types become sorts and invariants, expressions become
//! terms.
//!
//! Every collection is **bounded**: a map, set or list in state or in an
//! input holds at most `bound` entries, each a separate constant. That
//! makes every collection operation exact and quantifier-free: `.all` is
//! a conjunction over the entries, `.count` a sum, `.sortedBy` a sorted
//! permutation. A satisfying model is therefore a real example, and an
//! unsatisfiable query means no example exists up to that size.
//!
//! The few things that are not encoded exactly are recorded in
//! [`Enc::approx`]; a "yes" from a query that used one is reported as
//! unknown, never as a pass.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use usef_hir::{
    self as hir, Builtin, DefId, DefKind, ExprKind, ModuleId, Program, StateView, Ty, TypeBody,
};
use usef_span::Span;

use crate::regex;
use crate::sx::*;

/// The characters an `Id` may hold, as a regular expression.
pub fn id_chars() -> Sx {
    app(
        "re.+",
        vec![app(
            "re.union",
            vec![
                app("re.range", vec![string("A"), string("Z")]),
                app("re.range", vec![string("a"), string("z")]),
                app("re.range", vec![string("0"), string("9")]),
                app("str.to_re", vec![string("_")]),
                app("str.to_re", vec![string(".")]),
                app("str.to_re", vec![string(":")]),
                app("str.to_re", vec![string("-")]),
            ],
        )],
    )
}

/// How a script treats the `Id` character checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// Free flags: a relaxation, so "no example" is final.
    Relaxed,
    /// Each Id one of a few plain names: any example is a real one.
    Pooled,
    /// The checks spelled out as regular expressions.
    Full,
}

/// Whether a string is a valid `Id`: 1 to 128 characters from
/// `[A-Za-z0-9_.:-]`.
pub fn is_id_chars(s: &str) -> bool {
    (1..=128).contains(&s.chars().count())
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '-'))
}

/// The line that marks the next line of a script as a hint from this
/// lemma.
pub fn hint_mark(d: DefId) -> String {
    format!("; hint {}.{}\n", d.module.0, d.index)
}

/// Where an assertion comes from, for explaining an unsat core.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub text: String,
    pub module: ModuleId,
    pub span: Span,
    /// Whether it counts the entries of a bounded collection, so that it
    /// may clash only because collections are small.
    pub counts: bool,
}

mod lemmas;
mod unbounded;
use unbounded::{Binder, CountFn, KnownStore, Q};

/// One entry of a bounded map or set: present or not, its key, its value.
#[derive(Clone, Debug)]
struct Entry {
    present: Sx,
    key: Sx,
    val: Option<Sx>,
}

/// A collection's elements as [`Enc::unfold`] gives them: (guard, key,
/// element) each, and the bound variable (and its sort) without a bound.
#[derive(Clone, Debug)]
pub struct Unfolded {
    pub items: Vec<(Sx, Option<Sx>, Sx)>,
    pub binder: Option<(Sx, Sx)>,
    /// Whether the elements come in an order of their own (a list).
    pub ordered: bool,
    pub is_set: bool,
    coll: Coll,
}

/// A collection, unfolded into its possible elements.
#[derive(Clone, Debug)]
pub(crate) struct Coll {
    items: Vec<Item>,
    /// The list itself, when this is a list in its own order.
    ordered: Option<Sx>,
    /// Whether equal elements count once (a set).
    is_set: bool,
    /// With no bound: the one item stands for every element, through
    /// this variable.
    binder: Option<Binder>,
    /// More bound variables the items range over (`.flatMap`: one for
    /// the outer collection, one for each inner one), outermost first.
    more: Vec<Binder>,
}

impl Coll {
    /// With no bound: one item over one bound variable, which is what
    /// counts, sums, finds and sorts are stated for.
    pub(crate) fn single(&self) -> bool {
        self.more.is_empty() && self.items.len() == 1
    }
}

#[derive(Clone, Debug)]
struct Item {
    guard: Sx,
    key: Option<Sx>,
    elem: Sx,
}

/// The scope of an expression.
#[derive(Clone, Debug)]
pub struct Env {
    pub vars: Vec<(String, Sx, Ty)>,
    pub it: Option<(Sx, Ty)>,
    /// What `x` (the current state) means here.
    pub view: StateView,
    /// Generic arguments of the function being inlined.
    pub targs: Vec<Ty>,
}

impl Env {
    pub fn new(module: ModuleId, view: StateView) -> Env {
        let _ = module;
        Env {
            vars: Vec::new(),
            it: None,
            view,
            targs: Vec::new(),
        }
    }

    pub fn bind(&mut self, name: &str, term: Sx, ty: Ty) {
        self.vars.push((name.to_string(), term, ty));
    }
}

/// A constructor's name and its fields.
type Ctor = (String, Vec<(String, Ty)>);

struct Datatype {
    name: Sx,
    ctors: Vec<(Sx, Vec<(Sx, Sx)>)>,
}

pub const SCALE_LOOSE: &str = "`.scale` beyond 12 decimal places";

/// The note left when a value sits too deep for its type's facts to be
/// written out as something known.
pub const DEPTH_LOOSE: &str = "the facts of a type nested more than 12 deep";

#[allow(missing_debug_implementations)]
pub struct Enc<'a> {
    pub p: &'a Program,
    pub bound: usize,
    sorts: Vec<Sx>,
    sort_keys: HashSet<String>,
    dts: Vec<Datatype>,
    dt_keys: HashMap<String, usize>,
    funs: Vec<Sx>,
    fun_keys: HashSet<String>,
    /// The name of each text pattern (`matches!n`), by pattern.
    match_names: BTreeMap<String, (Sx, Sx)>,
    /// The name of each type's facts (`fits!n`), by type.
    inv_names: HashMap<String, Sx>,
    /// Type facts are being written out to prove (see [`Enc::inv_goal`]).
    open_facts: bool,
    consts: Vec<Sx>,
    const_keys: HashSet<String>,
    /// Assertions, with a label when they come from the contract.
    pub asserts: Vec<(Option<Label>, Sx)>,
    enums: HashMap<Sx, Vec<Entry>>,
    states: HashMap<(DefId, StateView), Sx>,
    /// Modules whose rules hold, and whether in the after state.
    /// The most elements a list holds in the bounded encoding: the bound,
    /// or the longest list the contracts write out (`List.of(a, b, ..)`),
    /// so that a written list is never cut short.
    pub list_bound: usize,
    pub rules_for: BTreeSet<(ModuleId, bool)>,
    /// Modules whose opaque functions are used, so their trusted lemmas
    /// are needed.
    lemmas_for: BTreeSet<ModuleId>,
    lemmas_done: HashSet<ModuleId>,
    /// The module whose state `after.` refers to.
    pub acting: Option<ModuleId>,
    fresh: usize,
    /// What could not be encoded exactly.
    pub approx: BTreeSet<String>,
    /// Flags that stand for "this string is made of Id characters".
    pub lazy: Vec<(Sx, Sx)>,
    /// String literals of the contract that are valid Ids.
    literals: BTreeSet<String>,
    /// The numbers whose `.scale` is asked outside a quantifier, and
    /// whether it is asked inside one.
    scales: (Vec<Sx>, bool),
    /// The type arguments generic opaque functions were called with.
    targs_seen: Vec<Vec<Ty>>,
    in_quant: bool,
    /// Whether a count, sum or size of a bounded collection was used,
    /// so that "no example" may only mean "no small example".
    pub counts: bool,
    counting: bool,
    /// For the next `coll` only: keep the keys of a map's values.
    keep_keys: bool,
    /// Datatypes in the order they can be declared.
    dt_order: Vec<usize>,
    depth: u32,
    /// The Id flag of each string term, so a string checked once is
    /// never checked again.
    id_flags: HashMap<Sx, Sx>,
    /// Collections have no bound: see `unbounded.rs`.
    pub unbounded: bool,
    /// Bound variables in scope, innermost last.
    scopes: Vec<(Sx, Sx)>,
    /// The variables of the lemma being stated, with their sorts.
    lemma_vars: Vec<(Sx, Sx)>,
    count_fns: Vec<CountFn>,
    count_keys: HashMap<String, usize>,
    /// List sum functions made, by sort and term shape.
    sum_keys: HashMap<String, Sx>,
    /// Lists sorted without a bound, by source and key, so that one sort
    /// written twice is one list.
    sorted_keys: HashMap<String, Sx>,
    /// Sets built without a bound, by what builds them (`built_set`), and
    /// what is known of each, stated with the script.
    set_keys: HashMap<String, Sx>,
    set_facts: Vec<Sx>,
    /// How each built set with one source is made (see `inj_lemmas`).
    set_recs: Vec<unbounded::SetRec>,
    known_stores: Vec<KnownStore>,
    /// Replaying on states of this size (see `new_pinned`).
    pub pinned: Option<usize>,
    /// Whether an example from this encoding is reported as a fact about
    /// the program (the verifier's bounded and replayed questions): type
    /// facts are then written out deeper, and a note says when one was
    /// left out.
    pub sure_examples: bool,
    ground_counts: Vec<Sx>,
    /// Each `.find` over a list made without a bound (see `find_lemmas`).
    finds: Vec<unbounded::FindRec>,
    /// Empty maps the count facts know.
    empties: Vec<(Sx, Sx)>,
    /// Trusted lemmas, stated when the script is written (`lemmas.rs`).
    lemma_facts: Vec<lemmas::LemmaFact>,
    /// The lemma being proven, if any: Std's plain lemmas before it (each
    /// proven in turn, see `tests::std_lemmas_are_proven`) are assumed,
    /// and it and the ones after it are not.
    pub proving: Option<DefId>,
    /// Trusted lemmas that can't be stated exactly.
    loose_lemmas: Vec<lemmas::LooseLemma>,
    /// Terms a caller adds to the script after [`Enc::script`] (the
    /// verifier's goals), which decide which lemmas are needed too.
    pub extra_terms: Vec<Sx>,
}

impl<'a> Enc<'a> {
    pub fn new(p: &'a Program, bound: usize) -> Enc<'a> {
        Enc {
            p,
            bound,
            sorts: Vec::new(),
            sort_keys: HashSet::new(),
            dts: Vec::new(),
            dt_keys: HashMap::new(),
            funs: Vec::new(),
            fun_keys: HashSet::new(),
            inv_names: HashMap::new(),
            open_facts: false,
            match_names: BTreeMap::new(),
            consts: Vec::new(),
            const_keys: HashSet::new(),
            asserts: Vec::new(),
            enums: HashMap::new(),
            states: HashMap::new(),
            list_bound: bound.max(longest_list(p)),
            rules_for: BTreeSet::new(),
            lemmas_for: BTreeSet::new(),
            lemmas_done: HashSet::new(),
            acting: None,
            fresh: 0,
            approx: BTreeSet::new(),
            lazy: Vec::new(),
            literals: BTreeSet::new(),
            scales: Default::default(),
            targs_seen: Vec::new(),
            in_quant: false,
            counts: false,
            keep_keys: false,
            counting: false,
            dt_order: Vec::new(),
            depth: 0,
            id_flags: HashMap::new(),
            unbounded: false,
            scopes: Vec::new(),
            lemma_vars: Vec::new(),
            count_fns: Vec::new(),
            count_keys: HashMap::new(),
            sum_keys: HashMap::new(),
            sorted_keys: HashMap::new(),
            set_keys: HashMap::new(),
            set_facts: Vec::new(),
            set_recs: Vec::new(),
            known_stores: Vec::new(),
            pinned: None,
            sure_examples: false,
            ground_counts: Vec::new(),
            finds: Vec::new(),
            empties: Vec::new(),
            lemma_facts: Vec::new(),
            proving: None,
            loose_lemmas: Vec::new(),
            extra_terms: Vec::new(),
        }
    }

    // ---- output

    /// The script: declarations, then labelled assertions, then the
    /// check. Labels are `a0`, `a1`, ... in the order returned.
    pub fn script(&self, mode: Mode) -> (String, Vec<Label>) {
        // cores explain a clash; a replay never reads them, and asking
        // for them makes its big queries far slower
        let mut out = if self.pinned.is_some() {
            String::new()
        } else {
            String::from("(set-option :produce-unsat-cores true)\n")
        };
        out.push_str(&self.declarations());
        let mut labels = Vec::new();
        for (label, x, hint) in self
            .asserts
            .iter()
            .map(|(l, x)| (l.clone(), x.clone(), None))
            .chain(
                self.stated_lemmas()
                    .0
                    .into_iter()
                    .map(|(l, x, h)| (Some(l), x, h)),
            )
        {
            // a hint is marked, so that the question can be asked again
            // without it when its lemma turns out not to be proven
            if let Some(d) = hint {
                out.push_str(&hint_mark(d));
            }
            match &label {
                Some(l) => {
                    out.push_str(&format!("(assert (! {x} :named a{}))\n", labels.len()));
                    labels.push(l.clone());
                }
                None => out.push_str(&format!("(assert {x})\n")),
            }
        }
        for x in &self.set_facts {
            out.push_str(&format!("(assert {x})\n"));
        }
        if !self.match_names.is_empty() {
            // what each named pattern says of each text written out
            let mut texts = BTreeSet::new();
            for (_, x) in &self.asserts {
                written_texts(x, &mut texts);
            }
            for x in &self.set_facts {
                written_texts(x, &mut texts);
            }
            for (name, re) in self.match_names.values() {
                for t in &texts {
                    let said = eq(
                        call(name, vec![a(t.clone())]),
                        app("str.in_re", vec![a(t.clone()), re.clone()]),
                    );
                    out.push_str(&format!("(assert {said})\n"));
                }
            }
        }
        match mode {
            Mode::Relaxed => {}
            Mode::Pooled => out.push_str(&self.pool()),
            Mode::Full => {
                for (ok, x) in &self.lazy {
                    let len = app("str.len", vec![x.clone()]);
                    let full = and(vec![
                        app(">=", vec![len.clone(), int(1)]),
                        app("<=", vec![len, int(128)]),
                        app("str.in_re", vec![x.clone(), id_chars()]),
                    ]);
                    out.push_str(&format!("(assert (= {ok} {full}))\n"));
                }
            }
        }
        out.push_str(if self.pinned.is_some() {
            "(check-sat)\n"
        } else {
            "(check-sat)\n(get-unsat-core)\n"
        });
        if mode == Mode::Relaxed && !self.lazy.is_empty() {
            let terms: Vec<String> = self
                .lazy
                .iter()
                .flat_map(|(ok, x)| [ok.to_string(), x.to_string()])
                .collect();
            out.push_str(&format!("(get-value ({}))\n", terms.join(" ")));
        }
        (out, labels)
    }

    /// Every Id is one of a few plain names, or a literal the contract
    /// itself writes, so an example's Ids are real.
    fn pool(&self) -> String {
        let mut out = String::new();
        let mut pool: Vec<Sx> = (0..self.lazy.len())
            .map(|i| string(&format!("id{i}")))
            .collect();
        pool.extend(self.literals.iter().map(|l| string(l)));
        for (ok, x) in &self.lazy {
            let one: Vec<Sx> = pool.iter().map(|p| eq(x.clone(), p.clone())).collect();
            out.push_str(&format!("(assert (= {ok} {}))\n", or(one)));
            // any other text is "!", which is plainly no Id: so the flags
            // stay true to the example (an Id the code relies on is
            // checked, so it comes from the pool), and an equality keeps
            // this as easy as the pool
            out.push_str(&format!(
                "(assert (or {ok} {}))\n",
                eq(x.clone(), string("!"))
            ));
        }
        out
    }

    /// When `.scale` is loose only because of how many places a number
    /// may have: the facts that keep every such number to 12 places, under
    /// which `.scale` is exact. An example that meets them is real.
    pub fn exact_scales(&self) -> Option<Vec<Sx>> {
        if self.scales.1 || !self.approx.contains(SCALE_LOOSE) {
            return None;
        }
        Some(
            self.scales
                .0
                .iter()
                .map(|x| {
                    let scaled = app("*", vec![x.clone(), a(format!("{}.0", 10_i64.pow(12)))]);
                    app("is_int", vec![scaled])
                })
                .collect(),
        )
    }

    /// The sorts, datatypes, functions and constants.
    fn declarations(&self) -> String {
        let mut out = String::new();
        for s in &self.sorts {
            out.push_str(&format!("{s}\n"));
        }
        // one at a time, inner types first: a datatype that holds an
        // array of another can't share a declaration block with it
        for &i in &self.dt_order {
            let d = &self.dts[i];
            let cs: Vec<String> = d
                .ctors
                .iter()
                .map(|(c, fs)| {
                    if fs.is_empty() {
                        format!("({c})")
                    } else {
                        let fs: Vec<String> =
                            fs.iter().map(|(s, t)| format!("({s} {t})")).collect();
                        format!("({c} {})", fs.join(" "))
                    }
                })
                .collect();
            out.push_str(&format!(
                "(declare-datatype {} ({}))\n",
                d.name,
                cs.join(" ")
            ));
        }
        for f in &self.funs {
            out.push_str(&format!("{f}\n"));
        }
        for c in &self.consts {
            out.push_str(&format!("{c}\n"));
        }
        out
    }

    /// The trusted lemmas this query states (see `lemmas.rs`), and the
    /// lemmas it would need that can't be stated exactly.
    #[allow(clippy::type_complexity)]
    fn stated_lemmas(&self) -> (Vec<(Label, Sx, Option<DefId>)>, Vec<String>, Vec<DefId>) {
        let declared: BTreeSet<String> = self
            .funs
            .iter()
            .filter_map(|f| match f {
                Sx::L(xs) if xs.first() == Some(&a("declare-fun")) => match xs.get(1) {
                    Some(Sx::A(n)) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        let mut query: Vec<&Sx> = self
            .asserts
            .iter()
            .map(|(_, x)| x)
            .chain(&self.extra_terms)
            .collect();
        // and what the functions the query names mean (a built set, a
        // type's facts), which can name further ones
        let mut named: BTreeSet<String> = BTreeSet::new();
        for x in &query {
            lemmas::names(x, &declared, &mut named);
        }
        let mut taken = vec![false; self.set_facts.len()];
        loop {
            let mut grew = false;
            for (i, f) in self.set_facts.iter().enumerate() {
                if taken[i] {
                    continue;
                }
                let mut own = BTreeSet::new();
                lemmas::names(f, &declared, &mut own);
                if !own.is_disjoint(&named) {
                    taken[i] = true;
                    named.extend(own);
                    query.push(f);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        lemmas::state(&self.lemma_facts, &self.loose_lemmas, &query, &declared)
    }

    /// The plain lemmas this query uses as hints. Its "no example" holds
    /// only if each of them is proven.
    pub fn hints(&self) -> Vec<DefId> {
        self.stated_lemmas().2
    }

    /// What this query encodes loosely: a "yes" that leans on any of it
    /// is not a real example. Call it once the query is complete.
    pub fn loose(&self) -> Vec<String> {
        let mut all = self.approx.clone();
        all.extend(self.stated_lemmas().1);
        all.into_iter().collect()
    }

    /// How many facts have been assumed so far. They are written to a
    /// script in this order, one to a line, before anything else that is
    /// asserted.
    pub fn assert_count(&self) -> usize {
        self.asserts.len()
    }

    pub fn assume(&mut self, label: Option<Label>, x: Sx) {
        // counting since the last labelled fact belongs to this one
        let label = label.map(|mut l| {
            l.counts = std::mem::take(&mut self.counting);
            l
        });
        if x != tru() {
            self.asserts.push((label, x));
        }
    }

    fn side(&mut self, x: Sx) {
        self.assume(None, x);
    }

    pub fn fresh_const(&mut self, hint: &str, sort: Sx) -> Sx {
        self.fresh += 1;
        let name = sym(&format!("{hint}!{}", self.fresh));
        if !self.scopes.is_empty() {
            // made up for each value of the variables in scope
            let (vars, sorts): (Vec<Sx>, Vec<Sx>) = self.scopes.iter().cloned().unzip();
            self.funs
                .push(app("declare-fun", vec![name.clone(), Sx::L(sorts), sort]));
            return call(&name, vars);
        }
        self.consts
            .push(app("declare-const", vec![name.clone(), sort]));
        name
    }

    fn named_const(&mut self, name: &str, sort: Sx) -> Sx {
        let s = sym(name);
        if self.const_keys.insert(name.to_string()) {
            self.consts
                .push(app("declare-const", vec![s.clone(), sort]));
        }
        s
    }

    // ---- types

    fn unwrap_once(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Refined { base, .. } => Some((**base).clone()),
            Ty::Named { def, args } => match &self.p.def(*def).kind {
                DefKind::Type(t) => match &t.body {
                    TypeBody::Alias { ty, .. } => Some(ty.subst(args)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// The type with outer aliases and refinements taken off.
    pub fn base(&self, ty: &Ty) -> Ty {
        let mut t = ty.clone();
        for _ in 0..64 {
            match t {
                Ty::Optional(inner) => return Ty::Optional(Box::new(self.base(&inner))),
                _ => match self.unwrap_once(&t) {
                    Some(n) => t = n,
                    None => return t,
                },
            }
        }
        t
    }

    fn is_opt(&self, ty: &Ty) -> bool {
        matches!(self.base(ty), Ty::Optional(_) | Ty::Null)
    }

    pub fn sort(&mut self, ty: &Ty) -> Sx {
        match self.base(ty) {
            Ty::Int | Ty::Time | Ty::Duration => a("Int"),
            Ty::Decimal => a("Real"),
            Ty::String | Ty::Id => a("String"),
            Ty::Bool => a("Bool"),
            Ty::List(t) => app("Seq", vec![self.sort(&t)]),
            Ty::Set(t) => app("Array", vec![self.sort(&t), a("Bool")]),
            Ty::Map(k, v) => {
                let k = self.sort(&k);
                let v = self.opt_sort(&v);
                app("Array", vec![k, v])
            }
            Ty::Optional(t) => self.opt_sort(&t),
            Ty::Named { def, args } => self.named_sort(def, &args),
            Ty::Record(fs) => self.record_sort(&fs),
            Ty::Param { name, .. } => self.opaque_sort(&format!("param {name}")),
            Ty::Null | Ty::Any | Ty::Error | Ty::Refined { .. } => {
                self.approx
                    .insert("a value whose type the checker couldn't settle".into());
                self.opaque_sort("Any")
            }
        }
    }

    fn opaque_sort(&mut self, name: &str) -> Sx {
        let s = sym(name);
        if self.sort_keys.insert(name.to_string()) {
            self.sorts
                .push(app("declare-sort", vec![s.clone(), a("0")]));
        }
        s
    }

    /// `T?`: one option datatype per sort.
    pub fn opt_sort(&mut self, inner: &Ty) -> Sx {
        let s = self.sort(inner);
        let key = format!("Opt {s}");
        if let Some(&i) = self.dt_keys.get(&key) {
            return self.dts[i].name.clone();
        }
        let name = sym(&key);
        self.dt_keys.insert(key, self.dts.len());
        self.dt_order.push(self.dts.len());
        self.dts.push(Datatype {
            name: name.clone(),
            ctors: vec![
                (sym(&format!("none {s}")), Vec::new()),
                (
                    sym(&format!("some {s}")),
                    vec![(sym(&format!("val {s}")), s.clone())],
                ),
            ],
        });
        name
    }

    fn inner_sort_text(&mut self, opt_ty: &Ty) -> String {
        let inner = match self.base(opt_ty) {
            Ty::Optional(t) => *t,
            t => t,
        };
        self.sort(&inner).to_string()
    }

    pub fn none(&mut self, opt_ty: &Ty) -> Sx {
        let s = self.inner_sort_text(opt_ty);
        let _ = self.sort(opt_ty);
        sym(&format!("none {s}"))
    }

    pub fn some(&mut self, opt_ty: &Ty, x: Sx) -> Sx {
        let s = self.inner_sort_text(opt_ty);
        let _ = self.sort(opt_ty);
        app(sym(&format!("some {s}")).to_string(), vec![x])
    }

    pub fn is_some(&mut self, opt_ty: &Ty, x: Sx) -> Sx {
        let s = self.inner_sort_text(opt_ty);
        let _ = self.sort(opt_ty);
        let some = sym(&format!("some {s}"));
        let none = sym(&format!("none {s}"));
        // `E when c` is `ite(c, some(E), none)`: whether it is there is
        // `c` itself, which the solver finds far easier
        fn there(x: &Sx, some: &Sx, none: &Sx) -> Option<Sx> {
            match x {
                _ if x == none => Some(fls()),
                Sx::L(xs) if xs.len() == 2 && xs[0] == *some => Some(tru()),
                Sx::L(xs) if xs.len() == 4 && xs[0] == a("ite") => {
                    let t = there(&xs[2], some, none)?;
                    let e = there(&xs[3], some, none)?;
                    Some(if t == tru() && e == fls() {
                        xs[1].clone()
                    } else if t == fls() && e == tru() {
                        not(xs[1].clone())
                    } else if t == e {
                        t
                    } else {
                        ite(xs[1].clone(), t, e)
                    })
                }
                _ => None,
            }
        }
        // only where the condition tests a variant: elsewhere the solver
        // does as well or better with the plain form
        let tests_variant = |c: &Sx| {
            matches!(c, Sx::L(xs) if xs.len() == 2
                && matches!(&xs[0], Sx::L(t) if t.len() == 3
                    && t[0] == a("_") && t[1] == a("is")
                    && matches!(&t[2], Sx::A(n) if !n.starts_with("|some ") && !n.starts_with("|none "))))
        };
        if let Sx::L(xs) = &x
            && xs.len() == 4
            && xs[0] == a("ite")
            && tests_variant(&xs[1])
            && let Some(b) = there(&x, &some, &none)
        {
            return b;
        }
        Sx::L(vec![Sx::L(vec![a("_"), a("is"), some]), x])
    }

    pub fn val(&mut self, opt_ty: &Ty, x: Sx) -> Sx {
        let s = self.inner_sort_text(opt_ty);
        let _ = self.sort(opt_ty);
        app(sym(&format!("val {s}")).to_string(), vec![x])
    }

    fn type_key(&mut self, def: DefId, args: &[Ty]) -> String {
        let name = self.p.qualified_name(def);
        if args.is_empty() {
            name
        } else {
            let a: Vec<String> = args.iter().map(|t| self.sort(t).to_string()).collect();
            format!("{name}<{}>", a.join(","))
        }
    }

    fn named_sort(&mut self, def: DefId, args: &[Ty]) -> Sx {
        let key = self.type_key(def, args);
        if let Some(&i) = self.dt_keys.get(&key) {
            return self.dts[i].name.clone();
        }
        let ctors: Option<Vec<Ctor>> = match &self.p.def(def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Record { fields, .. } => Some(vec![(
                    "mk".into(),
                    fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.subst(args)))
                        .collect(),
                )]),
                TypeBody::Variants(vs) => Some(
                    vs.iter()
                        .map(|v| {
                            let fs = v
                                .fields
                                .iter()
                                .flatten()
                                .map(|f| (f.name.clone(), f.ty.subst(args)))
                                .collect();
                            (v.name.clone(), fs)
                        })
                        .collect(),
                ),
                TypeBody::Opaque | TypeBody::Alias { .. } => None,
            },
            DefKind::Error(e) => Some(vec![(
                "mk".into(),
                e.fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect(),
            )]),
            _ => None,
        };
        let Some(ctors) = ctors else {
            return self.opaque_sort(&key);
        };
        let name = sym(&key);
        let i = self.dts.len();
        self.dt_keys.insert(key.clone(), i);
        self.dts.push(Datatype {
            name: name.clone(),
            ctors: Vec::new(),
        });
        let mut out = Vec::new();
        for (c, fs) in ctors {
            let fields: Vec<(Sx, Sx)> = fs
                .iter()
                .map(|(f, t)| (sym(&format!("{key}.{c}.{f}")), self.sort(t)))
                .collect();
            out.push((sym(&format!("{key}.{c}")), fields));
        }
        self.dts[i].ctors = out;
        self.dt_order.push(i);
        name
    }

    fn record_key(&mut self, fs: &[(String, Ty)]) -> String {
        let parts: Vec<String> = fs
            .iter()
            .map(|(n, t)| format!("{n}:{}", self.sort(t)))
            .collect();
        format!("{{{}}}", parts.join(","))
    }

    fn record_sort(&mut self, fs: &[(String, Ty)]) -> Sx {
        let key = self.record_key(fs);
        if let Some(&i) = self.dt_keys.get(&key) {
            return self.dts[i].name.clone();
        }
        let name = sym(&key);
        let i = self.dts.len();
        self.dt_keys.insert(key.clone(), i);
        self.dts.push(Datatype {
            name: name.clone(),
            ctors: Vec::new(),
        });
        let fields: Vec<(Sx, Sx)> = fs
            .iter()
            .map(|(f, t)| (sym(&format!("{key}.mk.{f}")), self.sort(t)))
            .collect();
        self.dts[i].ctors = vec![(sym(&format!("{key}.mk")), fields)];
        self.dt_order.push(i);
        name
    }

    /// The constructor and field names of a record value's type:
    /// `(key, ctor)` for selectors `key.ctor.field`.
    fn record_ctor(&mut self, ty: &Ty) -> Option<(String, Vec<(String, Ty)>)> {
        match self.base(ty) {
            Ty::Named { def, args } => {
                let _ = self.named_sort(def, &args);
                let key = self.type_key(def, &args);
                let fields = match &self.p.def(def).kind {
                    DefKind::Type(t) => match &t.body {
                        TypeBody::Record { fields, .. } => fields
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.subst(&args)))
                            .collect(),
                        _ => return None,
                    },
                    DefKind::Error(e) => e
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect(),
                    _ => return None,
                };
                Some((format!("{key}.mk"), fields))
            }
            Ty::Record(fs) => {
                let _ = self.record_sort(&fs);
                let key = self.record_key(&fs);
                Some((format!("{key}.mk"), fs))
            }
            _ => None,
        }
    }

    pub fn field_of(&mut self, ty: &Ty, x: Sx, field: &str) -> Option<Sx> {
        self.select_field(ty, x, field).map(|(s, _)| s)
    }

    pub fn select_field(&mut self, recv_ty: &Ty, recv: Sx, field: &str) -> Option<(Sx, Ty)> {
        if let Some((ctor, fields)) = self.record_ctor(recv_ty) {
            let i = fields.iter().position(|(f, _)| f == field)?;
            let t = fields[i].1.clone();
            // a field of a record that is written out: the value written
            if let Sx::L(v) = &recv
                && v.len() == fields.len() + 1
                && v[0] == sym(&ctor)
            {
                return Some((v[i + 1].clone(), t));
            }
            return Some((
                app(sym(&format!("{ctor}.{field}")).to_string(), vec![recv]),
                t,
            ));
        }
        // a field of a variant
        if let Ty::Named { def, args } = self.base(recv_ty)
            && let DefKind::Type(t) = &self.p.def(def).kind
            && let TypeBody::Variants(vs) = &t.body
        {
            let v = vs
                .iter()
                .find(|v| v.fields.iter().flatten().any(|f| f.name == field))?;
            let fty = v
                .fields
                .iter()
                .flatten()
                .find(|f| f.name == field)?
                .ty
                .subst(&args);
            let vname = v.name.clone();
            let _ = self.named_sort(def, &args);
            let key = self.type_key(def, &args);
            return Some((
                app(
                    sym(&format!("{key}.{vname}.{field}")).to_string(),
                    vec![recv],
                ),
                fty,
            ));
        }
        None
    }

    /// Whether a value of a variant type is the variant named.
    pub fn is_variant(&mut self, ty: &Ty, x: Sx, variant: &str) -> Sx {
        let Ty::Named { def, args } = self.base(ty) else {
            return fls();
        };
        let _ = self.named_sort(def, &args);
        let key = self.type_key(def, &args);
        Sx::L(vec![
            Sx::L(vec![a("_"), a("is"), sym(&format!("{key}.{variant}"))]),
            x,
        ])
    }

    // ---- values with a bounded shape

    /// Declare a constant of a type. Collections get `bound` entries.
    pub fn declare_value(&mut self, name: &str, ty: &Ty) -> Sx {
        let sort = self.sort(ty);
        let c = self.named_const(name, sort);
        self.shape(name, &c, ty);
        c
    }

    /// A fresh value of a type, with a bounded shape.
    pub fn fresh_value(&mut self, hint: &str, ty: &Ty) -> Sx {
        self.fresh += 1;
        let name = format!("{hint}!{}", self.fresh);
        self.declare_value(&name, ty)
    }

    fn shape(&mut self, name: &str, c: &Sx, ty: &Ty) {
        if self.unbounded {
            return;
        }
        match self.base(ty) {
            Ty::Map(..) | Ty::Set(_) => {
                self.enumerate(name, c, ty);
            }
            Ty::List(_) => self.side(app(
                "<=",
                vec![app("seq.len", vec![c.clone()]), int(self.list_bound as i64)],
            )),
            _ => {}
        }
    }

    /// The entries of a map or set term, made up on first use: `bound`
    /// symbolic entries, with the term equal to exactly those.
    fn entries(&mut self, ty: &Ty, x: &Sx) -> Vec<Entry> {
        if let Some(es) = self.enums.get(x) {
            return es.clone();
        }
        self.fresh += 1;
        let name = format!("coll!{}", self.fresh);
        self.enumerate(&name, x, ty)
    }

    fn enumerate(&mut self, name: &str, c: &Sx, ty: &Ty) -> Vec<Entry> {
        let (k, v) = match self.base(ty) {
            Ty::Map(k, v) => (*k, Some(*v)),
            Ty::Set(k) => (*k, None),
            _ => return Vec::new(),
        };
        let ks = self.sort(&k);
        let sort = self.sort(ty);
        let empty_val = match &v {
            Some(v) => self.none(&Ty::Optional(Box::new(v.clone()))),
            None => fls(),
        };
        let mut term = Sx::L(vec![Sx::L(vec![a("as"), a("const"), sort]), empty_val]);
        let mut entries = Vec::new();
        for i in 0..self.bound {
            let p = self.named_const(&format!("{name}.has{i}"), a("Bool"));
            let key = self.named_const(&format!("{name}.key{i}"), ks.clone());
            let (stored, val) = match &v {
                Some(v) => {
                    let vs = self.sort(v);
                    let val = self.named_const(&format!("{name}.val{i}"), vs);
                    let opt = Ty::Optional(Box::new(v.clone()));
                    (self.some(&opt, val.clone()), Some(val))
                }
                None => (tru(), None),
            };
            term = ite(
                p.clone(),
                app("store", vec![term.clone(), key.clone(), stored]),
                term,
            );
            entries.push(Entry {
                present: p,
                key,
                val,
            });
        }
        self.distinct_keys(&entries);
        // nested collections get their own entries through the type
        // invariant, which walks the values
        self.side(eq(c.clone(), term));
        self.enums.insert(c.clone(), entries.clone());
        entries
    }

    fn distinct_keys(&mut self, entries: &[Entry]) {
        for i in 0..entries.len() {
            for j in i + 1..entries.len() {
                let both = and(vec![entries[i].present.clone(), entries[j].present.clone()]);
                self.side(implies(
                    both,
                    not(eq(entries[i].key.clone(), entries[j].key.clone())),
                ));
            }
        }
    }

    // ---- state

    /// The term for a state in a view. Declared on first use, together
    /// with its type and, in the before state, its module's rules.
    pub fn state(&mut self, def: DefId, view: StateView) -> Sx {
        let view = match view {
            StateView::After if self.acting == Some(def.module) => StateView::After,
            _ => StateView::Before,
        };
        if let Some(t) = self.states.get(&(def, view)) {
            return t.clone();
        }
        let ty = match &self.p.def(def).kind {
            DefKind::State(s) => s.ty.clone(),
            _ => Ty::Error,
        };
        let which = if view == StateView::After {
            "after"
        } else {
            "before"
        };
        let name = format!("{}@{which}", self.p.qualified_name(def));
        let term = self.declare_value(&name, &ty);
        if let (Some(n), StateView::Before) = (self.pinned, view) {
            self.pin_map(&name, &term, &ty, n);
        }
        self.states.insert((def, view), term.clone());
        let env = Env::new(def.module, view);
        let inv = self.inv(&ty, term.clone(), &env);
        let label = self.label(
            def,
            format!("the type of `{}` ({which})", self.p.def(def).name),
        );
        self.assume(Some(label), inv);
        self.rules_for
            .insert((def.module, view == StateView::After));
        term
    }

    /// A state as it is at one step of a request: other requests may have
    /// changed it in any way that keeps its type and its module's rules
    /// (see [`Enc::assume_rules`]). In a replay it is pinned like the state
    /// before.
    pub fn fresh_state(&mut self, def: DefId, hint: &str) -> Sx {
        let ty = match &self.p.def(def).kind {
            DefKind::State(s) => s.ty.clone(),
            _ => Ty::Error,
        };
        self.fresh += 1;
        let name = format!("{}@{hint}!{}", self.p.qualified_name(def), self.fresh);
        let term = self.declare_value(&name, &ty);
        if let Some(n) = self.pinned {
            self.pin_map(&name, &term, &ty, n);
        }
        let env = Env::new(def.module, StateView::Before);
        let inv = self.inv(&ty, term.clone(), &env);
        let label = self.label(
            def,
            format!("the type of `{}` ({hint})", self.p.def(def).name),
        );
        self.assume(Some(label), inv);
        term
    }

    /// Assume a module's rules about its states as they are now in the
    /// before view (each set with [`Enc::set_state`]).
    pub fn assume_rules(&mut self, m: ModuleId, which: &str) {
        for (i, d) in self.p.module(m).defs.iter().enumerate() {
            if let DefKind::Rule(r) = &d.kind {
                let def = DefId {
                    module: m,
                    index: i as u32,
                };
                let env = Env::new(m, StateView::Before);
                let x = self.ex(&r.expr, &env);
                let label = self.label(def, format!("rule `{}` ({which})", d.name));
                self.assume(Some(label), x);
            }
        }
    }

    /// Set the after state of a state the action computes itself.
    pub fn set_state(&mut self, def: DefId, view: StateView, term: Sx) {
        self.states.insert((def, view), term);
    }

    /// Put a state's term for a view in place (or take it away), and
    /// give back what was there: for a part of a query that reads the
    /// state as it is at another moment.
    pub fn swap_state(&mut self, def: DefId, view: StateView, term: Option<Sx>) -> Option<Sx> {
        match term {
            Some(t) => self.states.insert((def, view), t),
            None => self.states.remove(&(def, view)),
        }
    }

    pub fn register_entries(&mut self, map: Sx, entries: Vec<(Sx, Sx, Option<Sx>)>) {
        self.enums.insert(
            map,
            entries
                .into_iter()
                .map(|(present, key, val)| Entry { present, key, val })
                .collect(),
        );
    }

    pub fn entries_of(&self, map: &Sx) -> Option<Vec<(Sx, Sx, Option<Sx>)>> {
        self.enums.get(map).map(|es| {
            es.iter()
                .map(|e| (e.present.clone(), e.key.clone(), e.val.clone()))
                .collect()
        })
    }

    pub fn label(&self, def: DefId, text: String) -> Label {
        Label {
            text,
            module: def.module,
            span: self.p.def(def).span,
            counts: false,
        }
    }

    /// Assert the rules of every module whose state was used, and the
    /// trusted lemmas of every module whose opaque functions were used.
    pub fn close(&mut self) {
        let mut done: HashSet<(ModuleId, bool)> = HashSet::new();
        // what a module has proven may help with its own questions
        if let Some(x) = self.proving {
            self.lemmas_for.insert(x.module);
        }
        loop {
            let own: Vec<ModuleId> = self.rules_for.iter().map(|(m, _)| *m).collect();
            self.lemmas_for.extend(own);
            let pending: Vec<(ModuleId, bool)> = self
                .rules_for
                .iter()
                .copied()
                .filter(|m| !done.contains(m))
                .collect();
            let lemmas: Vec<ModuleId> = self
                .lemmas_for
                .iter()
                .copied()
                .filter(|m| !self.lemmas_done.contains(m))
                .collect();
            if pending.is_empty() && lemmas.is_empty() {
                break;
            }
            for (m, after) in pending {
                done.insert((m, after));
                let view = if after {
                    StateView::After
                } else {
                    StateView::Before
                };
                let which = if after { " (after)" } else { "" };
                for (i, d) in self.p.module(m).defs.iter().enumerate() {
                    if let DefKind::Rule(r) = &d.kind {
                        let def = DefId {
                            module: m,
                            index: i as u32,
                        };
                        let env = Env::new(m, view);
                        let x = self.ex(&r.expr, &env);
                        let label = self.label(def, format!("rule `{}`{which}", d.name));
                        self.assume(Some(label), x);
                    }
                }
            }
            for m in lemmas {
                self.lemmas_done.insert(m);
                self.trusted_lemmas(m);
            }
        }
        if self.unbounded {
            self.count_lemmas();
            if self.pinned.is_none() {
                self.subset_lemmas();
                self.inj_lemmas();
                self.find_lemmas();
            }
        }
    }

    /// Whether module `a` uses module `b`, directly or through others.
    fn leans_on(&self, a: ModuleId, b: ModuleId) -> bool {
        let mut seen = BTreeSet::new();
        let mut todo = vec![a];
        while let Some(m) = todo.pop() {
            if m == b {
                return true;
            }
            if seen.insert(m) {
                todo.extend(self.p.module(m).uses.iter().copied());
            }
        }
        false
    }

    /// Trusted lemmas are facts about opaque functions: "for every" their
    /// parameters. Generic ones are left out, which only drops facts.
    fn trusted_lemmas(&mut self, m: ModuleId) {
        let seen = self.targs_seen.clone();
        for (i, d) in self.p.module(m).defs.iter().enumerate() {
            let DefKind::Lemma(l) = &d.kind else { continue };
            // a plain lemma of any module is proven in the same run, each
            // from the ones before it: earlier in its own module, and in
            // the modules that don't lean back on the one being proven
            let proven = d.trust.is_none()
                && self.proving.is_none_or(|x| {
                    if x.module == m {
                        (i as u32) < x.index
                    } else {
                        !self.leans_on(m, x.module)
                    }
                });
            if d.trust.is_none() && !proven {
                continue;
            }
            // what a lemma left out would have said only matters when the
            // query uses one of the functions it speaks of
            let mut funs = BTreeSet::new();
            lemmas::opaque_calls(self.p, &l.body, &mut BTreeSet::new(), &mut funs);
            // A proven lemma that names no function without a body says
            // nothing new: every function in it is inlined, so it is plain
            // arithmetic the solver has already. Stated, it is a "for
            // every" with nothing to match on, and the solver's search
            // through it has cost proofs that take no time without it.
            if d.trust.is_none() && funs.is_empty() {
                continue;
            }
            // a generic lemma is stated for the types the query uses its
            // kind of function with
            let instances: Vec<Vec<Ty>> = if l.type_params.is_empty() {
                vec![Vec::new()]
            } else {
                seen.iter()
                    .filter(|t| t.len() == l.type_params.len())
                    .cloned()
                    .collect()
            };
            let def = DefId {
                module: m,
                index: i as u32,
            };
            let mut left_out = instances.is_empty();
            for targs in instances {
                if self.state_lemma(def, l, &targs, proven).is_err() {
                    left_out = true;
                }
            }
            if left_out && d.trust.is_some() {
                self.loose_lemmas.push(lemmas::LooseLemma {
                    reason: format!("trusted lemma `{}`", d.name),
                    funs,
                });
            }
        }
    }

    /// State one lemma, for one choice of its type parameters. A
    /// parameter that is a collection can't always be bound by a
    /// quantifier (its type's facts name entries); the lemma is then
    /// stated for each collection the query passes to the lemma's opaque
    /// functions in that parameter's place.
    fn state_lemma(
        &mut self,
        def: DefId,
        l: &hir::LemmaDef,
        targs: &[Ty],
        proven: bool,
    ) -> Result<(), &'static str> {
        // a count or a find over a lemma's own variables is none of the
        // query's
        let counts = self.ground_counts.len();
        let finds = self.finds.len();
        let r = self.state_lemma_inner(def, l, targs, proven);
        self.lemma_vars.clear();
        self.ground_counts.truncate(counts);
        self.finds.truncate(finds);
        r
    }

    fn state_lemma_inner(
        &mut self,
        def: DefId,
        l: &hir::LemmaDef,
        targs: &[Ty],
        proven: bool,
    ) -> Result<(), &'static str> {
        let d = self.p.def(def);
        // a lemma about a state speaks of one moment, which a hint for
        // every moment can't name
        if lemmas::reads_state(self.p, &l.body, &mut BTreeSet::new()) {
            return Err("it reads a state");
        }
        let tys: Vec<Ty> = l.params.iter().map(|p| p.ty.subst(targs)).collect();
        let is_coll: Vec<bool> = tys
            .iter()
            .map(|t| matches!(self.base(t), Ty::List(_) | Ty::Set(_) | Ty::Map(..)))
            .collect();
        let what = if proven { "proven" } else { "trusted" };
        let named = if targs.is_empty() {
            format!("{what} lemma `{}`", d.name)
        } else {
            format!("{what} lemma `{}` for the types in use", d.name)
        };
        // every parameter bound by the quantifier
        if self.unbounded || !is_coll.contains(&true) {
            let mut env = Env::new(def.module, StateView::Before);
            env.targs = targs.to_vec();
            let mut binders = Vec::new();
            let mut guards = Vec::new();
            let mark = self.asserts.len();
            let states = self.rules_for.clone();
            self.in_quant = true;
            // a record parameter is bound field by field, so that a term
            // built from some of its fields still names them
            let mut sels: HashMap<String, (String, usize)> = HashMap::new();
            for (p, ty) in l.params.iter().zip(&tys) {
                let s = self.sort(ty);
                let v = if let Some((ctor, fields)) = self.record_ctor(ty) {
                    let mut parts = Vec::new();
                    for (i, (f, t)) in fields.iter().enumerate() {
                        let fs = self.sort(t);
                        self.fresh += 1;
                        let v = a(format!("x!{}", self.fresh));
                        self.lemma_vars.push((v.clone(), fs.clone()));
                        binders.push(Sx::L(vec![v.clone(), fs]));
                        parts.push(v);
                        if let (Sx::A(sel), Sx::A(mk)) = (sym(&format!("{ctor}.{f}")), sym(&ctor)) {
                            sels.insert(sel, (mk, i));
                        }
                    }
                    call(&sym(&ctor), parts)
                } else {
                    self.fresh += 1;
                    let v = a(format!("x!{}", self.fresh));
                    self.lemma_vars.push((v.clone(), s.clone()));
                    binders.push(Sx::L(vec![v.clone(), s]));
                    v
                };
                let g = self.inv(ty, v.clone(), &env);
                guards.push(g);
                env.bind(&p.name, v, ty.clone());
            }
            let body = self.ex(&l.body, &env);
            self.in_quant = false;
            if self.rules_for != states {
                // a lemma about a state speaks of one moment, which a
                // hint for every moment can't name
                self.rules_for = states;
                self.asserts.truncate(mark);
                return Err("it reads a state");
            }
            if self.asserts.len() == mark {
                let fact = lemmas::read_fields(&implies(and(guards), body), &sels);
                let (binders, fact) = lemmas::pin_binders(binders, fact);
                let mut label = self.label(def, named);
                label.counts = std::mem::take(&mut self.counting);
                if fact != tru() {
                    self.lemma_facts.push(lemmas::LemmaFact {
                        label,
                        binders,
                        fact,
                        hint: proven.then_some(def),
                    });
                }
                return Ok(());
            }
            // it needed side facts about its bound variables, which can't
            // leave the quantifier
            self.asserts.truncate(mark);
            if !is_coll.contains(&true) {
                return Err("its facts need more than a quantifier can say");
            }
        }
        // collection parameters as the collections the query uses
        let mut env = Env::new(def.module, StateView::Before);
        env.targs = targs.to_vec();
        let mut binders = Vec::new();
        let mut guards = Vec::new();
        let mut holes: Vec<(Sx, Ty)> = Vec::new();
        let mark = self.asserts.len();
        let states = self.rules_for.clone();
        self.in_quant = true;
        for ((p, ty), coll) in l.params.iter().zip(&tys).zip(&is_coll) {
            let s = self.sort(ty);
            self.fresh += 1;
            let v = a(format!("x!{}", self.fresh));
            self.lemma_vars.push((v.clone(), s.clone()));
            if *coll {
                holes.push((v.clone(), ty.clone()));
            } else {
                binders.push(Sx::L(vec![v.clone(), s]));
                let g = self.inv(ty, v.clone(), &env);
                guards.push(g);
            }
            env.bind(&p.name, v, ty.clone());
        }
        let body = self.ex(&l.body, &env);
        self.in_quant = false;
        self.lemma_vars.clear();
        if self.rules_for != states || self.asserts.len() != mark {
            self.rules_for = states;
            self.asserts.truncate(mark);
            return Err("its facts need more than a quantifier can say");
        }
        let template = implies(and(guards), body);
        // where each hole is an argument of an opaque function
        let mut places: Vec<Vec<(String, usize)>> = vec![Vec::new(); holes.len()];
        lemmas::argument_places(&template, &holes, &mut places);
        if places.iter().any(|p| p.is_empty()) {
            return Err("a collection parameter is no argument of an opaque function");
        }
        let query: Vec<Sx> = self
            .asserts
            .iter()
            .map(|(_, x)| x.clone())
            .chain(self.extra_terms.iter().cloned())
            .chain(self.set_facts.iter().cloned())
            .collect();
        let mut choices: Vec<Vec<Sx>> = Vec::new();
        for ps in &places {
            let mut found: Vec<Sx> = Vec::new();
            for x in &query {
                lemmas::ground_arguments(x, ps, &mut Vec::new(), &mut found);
            }
            choices.push(found);
        }
        let mut picks: Vec<Vec<Sx>> = vec![Vec::new()];
        for c in &choices {
            let mut next = Vec::new();
            for p in &picks {
                for x in c {
                    let mut q = p.clone();
                    q.push(x.clone());
                    next.push(q);
                }
            }
            picks = next;
            if picks.len() > 64 {
                return Err("too many collections to state it for");
            }
        }
        for pick in picks {
            let mut map: HashMap<String, Sx> = HashMap::new();
            let mut typed = Vec::new();
            for ((hole, ty), x) in holes.iter().zip(&pick) {
                map.insert(hole.to_string(), x.clone());
                typed.push(self.inv(ty, x.clone(), &env));
            }
            let fact = implies(and(typed), unbounded::subst(&template, &map));
            let mut label = self.label(def, named.clone());
            label.counts = std::mem::take(&mut self.counting);
            if fact != tru() {
                self.lemma_facts.push(lemmas::LemmaFact {
                    label,
                    binders: binders.clone(),
                    fact,
                    hint: proven.then_some(def),
                });
            }
        }
        Ok(())
    }

    // ---- type invariants

    /// What every value of a type satisfies: refinements, record rules,
    /// field types, and the core types' ranges.
    pub fn inv(&mut self, ty: &Ty, x: Sx, env: &Env) -> Sx {
        self.depth += 1;
        // a fact left out can't make a proof wrong, but it can make an
        // example one of a value that breaks its own type: where examples
        // must be sure ones, more is written out, and what isn't is noted
        let exact = self.sure_examples;
        let deep = self.depth > if exact { 12 } else { 6 };
        let r = if deep && !self.open_facts {
            // too deep to write out: as something known, leaving the rest
            // out only loses facts, and an example is then not a sure one
            if exact && !self.plain(ty) {
                self.approx.insert(DEPTH_LOOSE.into());
            }
            tru()
        } else if self.depth > 6 && self.open_facts && self.names_facts(ty) {
            // as something to prove nothing may be dropped: a
            // collection's facts are named instead
            self.named_inv(ty, x, env)
        } else if self.depth > 24 {
            // and a value this deep is left unproven
            fls()
        } else if self.names_facts(ty) && !self.open_facts {
            self.named_inv(ty, x, env)
        } else {
            self.inv_inner(ty, x, env)
        };
        self.depth -= 1;
        r
    }

    /// Whether a type says nothing of its values beyond their sort.
    fn plain(&self, ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::Int
                | Ty::Decimal
                | Ty::String
                | Ty::Bool
                | Ty::Null
                | Ty::Any
                | Ty::Error
                | Ty::Param { .. }
        )
    }

    /// The facts of a type about `x`, written out even where `inv` would
    /// name them, so that a caller can take them one at a time.
    pub fn inv_open(&mut self, ty: &Ty, x: Sx, env: &Env) -> Sx {
        self.depth += 1;
        let r = self.inv_inner(ty, x, env);
        self.depth -= 1;
        r
    }

    /// The facts of a type about `x` as something to prove: written out
    /// all the way down. A name stands for a "for every", which the
    /// solver uses easily and proves badly.
    pub fn inv_goal(&mut self, ty: &Ty, x: Sx, env: &Env) -> Sx {
        let was = std::mem::replace(&mut self.open_facts, true);
        let r = self.inv(ty, x, env);
        self.open_facts = was;
        r
    }

    /// Whether the facts of this type get a name of their own: for
    /// collections of any size they speak of every element, and the
    /// solver matches a name far more easily than two copies of a
    /// "for every".
    fn names_facts(&self, ty: &Ty) -> bool {
        self.unbounded
            && self.pinned.is_none()
            && matches!(self.base(ty), Ty::List(_) | Ty::Set(_) | Ty::Map(..))
    }

    /// `fits!n(x)`, with one fact that says what it means for every value:
    /// the type's facts about that value.
    fn named_inv(&mut self, ty: &Ty, x: Sx, env: &Env) -> Sx {
        // the type alone says which facts, unless it leaves a type open
        let mut key = format!("{ty:?}");
        if key.contains("Param") || key.contains("Refined") {
            key = format!("{key} {:?}", env.targs);
        }
        if let Some(f) = self.inv_names.get(&key) {
            return call(&f.clone(), vec![x]);
        }
        let sort = self.sort(ty);
        self.fresh += 1;
        let name = sym(&format!("fits!{}", self.fresh));
        let v = a(format!("v!{}", self.fresh));
        // the name is known before its meaning is built, so that a type
        // that holds itself ends
        self.inv_names.insert(key, name.clone());
        self.funs.push(app(
            "declare-fun",
            vec![name.clone(), Sx::L(vec![sort.clone()]), a("Bool")],
        ));
        let outer = std::mem::take(&mut self.scopes);
        let lemma_vars = std::mem::take(&mut self.lemma_vars);
        let mark = self.asserts.len();
        self.scopes.push((v.clone(), sort.clone()));
        // a name starts afresh: how deep the value that holds this one
        // sits says nothing about how much of this one is written out
        let depth = std::mem::replace(&mut self.depth, 0);
        let open = std::mem::replace(&mut self.open_facts, false);
        let body = self.inv_inner(ty, v.clone(), env);
        self.depth = depth;
        self.open_facts = open;
        self.scopes = outer;
        self.lemma_vars = lemma_vars;
        // what building it needed is true of every value as well
        let extra: Vec<Sx> = self.asserts.drain(mark..).map(|(_, x)| x).collect();
        self.set_facts.extend(extra);
        let held = call(&name, vec![v.clone()]);
        self.set_facts.push(app(
            "forall",
            vec![
                Sx::L(vec![Sx::L(vec![v, sort])]),
                app(
                    "!",
                    vec![eq(held.clone(), body), a(":pattern"), Sx::L(vec![held])],
                ),
            ],
        ));
        call(&name, vec![x])
    }

    /// A record type's rules alone, about the value `x`, without its
    /// fields' own facts.
    pub fn record_rules(&mut self, ty: &Ty, x: Sx) -> Sx {
        let Ty::Named { def, args } = self.base(ty) else {
            return tru();
        };
        let DefKind::Type(t) = &self.p.def(def).kind else {
            return tru();
        };
        let TypeBody::Record { fields, rules } = &t.body else {
            return tru();
        };
        let fields: Vec<(String, Ty)> = fields
            .iter()
            .map(|f| (f.name.clone(), f.ty.subst(&args)))
            .collect();
        let rules: Vec<hir::Expr> = rules.iter().map(|r| r.expr.clone()).collect();
        let mut renv = Env::new(def.module, StateView::Before);
        renv.targs = args.clone();
        for (f, t) in &fields {
            if let Some((sel, _)) = self.select_field(ty, x.clone(), f) {
                renv.bind(f, sel, t.clone());
            }
        }
        let out: Vec<Sx> = rules.iter().map(|r| self.ex(r, &renv)).collect();
        and(out)
    }

    fn inv_inner(&mut self, ty: &Ty, x: Sx, env: &Env) -> Sx {
        match ty {
            Ty::Id => {
                let len = app("str.len", vec![x.clone()]);
                let size = and(vec![
                    app(">=", vec![len.clone(), int(1)]),
                    app("<=", vec![len, int(128)]),
                ]);
                if self.unbounded {
                    // for proofs: a free predicate is enough, and keeps
                    // regular expressions out of quantifiers
                    if let Sx::A(lit) = &x
                        && let Some(text) = crate::sx::unquote(lit)
                    {
                        return if is_id_chars(&text) { tru() } else { fls() };
                    }
                    if self.fun_keys.insert("usef.isid".into()) {
                        let f = if self.pinned.is_some() {
                            // replaying: the check in full, so an example
                            // is a real one
                            app(
                                "define-fun",
                                vec![
                                    a("usef.isid"),
                                    Sx::L(vec![Sx::L(vec![a("s"), a("String")])]),
                                    a("Bool"),
                                    app("str.in_re", vec![a("s"), id_chars()]),
                                ],
                            )
                        } else {
                            app(
                                "declare-fun",
                                vec![a("usef.isid"), Sx::L(vec![a("String")]), a("Bool")],
                            )
                        };
                        self.funs.push(f);
                    }
                    return and(vec![size, app("usef.isid", vec![x])]);
                }
                if self.in_quant {
                    return and(vec![size, app("str.in_re", vec![x, id_chars()])]);
                }
                // The check is hard for the solver, so it is a free flag
                // at first, checked against the example after; see
                // `Query::solve`.
                let _ = size;
                if let Some(ok) = self.id_flags.get(&x) {
                    return ok.clone();
                }
                let ok = self.fresh_const("isid", a("Bool"));
                self.id_flags.insert(x.clone(), ok.clone());
                self.lazy.push((ok.clone(), x));
                ok
            }
            Ty::Time => and(vec![
                app(">=", vec![x.clone(), int(0)]),
                app("<=", vec![x, int(253_402_300_799_999)]),
            ]),
            Ty::Duration => {
                let lim = 315_576_000_000_000_i64;
                and(vec![
                    app(">=", vec![x.clone(), int(-lim)]),
                    app("<=", vec![x, int(lim)]),
                ])
            }
            Ty::Int
            | Ty::Decimal
            | Ty::String
            | Ty::Bool
            | Ty::Null
            | Ty::Any
            | Ty::Error
            | Ty::Param { .. } => tru(),
            Ty::Optional(t) => {
                let some = self.is_some(ty, x.clone());
                let v = self.val(ty, x);
                let inner = self.inv(t, v, env);
                implies(some, inner)
            }
            Ty::Refined {
                base,
                module,
                index,
            } => {
                let b = self.inv(base, x.clone(), env);
                let facts = self.p.module(*module).refinements[*index as usize]
                    .facts
                    .clone();
                let f = self.facts_about(&facts, x, base, *module, &env.targs);
                and(vec![b, f])
            }
            Ty::Named { def, args } => match &self.p.def(*def).kind {
                DefKind::Type(t) => match &t.body {
                    TypeBody::Alias {
                        ty: inner,
                        refinement,
                    } => {
                        let inner = inner.subst(args);
                        let b = self.inv(&inner, x.clone(), env);
                        let f = match refinement {
                            Some(r) => {
                                let facts = r.facts.clone();
                                self.facts_about(&facts, x, &inner, def.module, args)
                            }
                            None => tru(),
                        };
                        and(vec![b, f])
                    }
                    TypeBody::Record { fields, rules } => {
                        let fields: Vec<(String, Ty)> = fields
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.subst(args)))
                            .collect();
                        let rules: Vec<hir::Expr> = rules.iter().map(|r| r.expr.clone()).collect();
                        let mut out = Vec::new();
                        let mut renv = Env::new(def.module, env.view);
                        renv.targs = args.clone();
                        for (f, t) in &fields {
                            if let Some((sel, _)) = self.select_field(ty, x.clone(), f) {
                                out.push(self.inv(t, sel.clone(), env));
                                renv.bind(f, sel, t.clone());
                            }
                        }
                        for r in &rules {
                            out.push(self.ex(r, &renv));
                        }
                        and(out)
                    }
                    TypeBody::Variants(vs) => {
                        let key = self.type_key(*def, args);
                        let _ = self.named_sort(*def, args);
                        let mut out = Vec::new();
                        for v in vs {
                            let Some(fields) = &v.fields else { continue };
                            let tester = Sx::L(vec![
                                Sx::L(vec![a("_"), a("is"), sym(&format!("{key}.{}", v.name))]),
                                x.clone(),
                            ]);
                            let mut inner = Vec::new();
                            for f in fields {
                                let sel = app(
                                    sym(&format!("{key}.{}.{}", v.name, f.name)).to_string(),
                                    vec![x.clone()],
                                );
                                inner.push(self.inv(&f.ty.subst(args), sel, env));
                            }
                            out.push(implies(tester, and(inner)));
                        }
                        and(out)
                    }
                    TypeBody::Opaque => tru(),
                },
                DefKind::Error(e) => {
                    let fields: Vec<(String, Ty)> = e
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.clone()))
                        .collect();
                    let mut out = Vec::new();
                    for (f, t) in fields {
                        if let Some((sel, _)) = self.select_field(ty, x.clone(), &f) {
                            out.push(self.inv(&t, sel, env));
                        }
                    }
                    and(out)
                }
                _ => tru(),
            },
            Ty::Record(fs) => {
                let mut out = Vec::new();
                for (f, t) in fs.clone() {
                    if let Some((sel, _)) = self.select_field(ty, x.clone(), &f) {
                        out.push(self.inv(&t, sel, env));
                    }
                }
                and(out)
            }
            Ty::List(t) | Ty::Set(t) => {
                let c = self.coll_of_term(ty, x);
                let mut out = Vec::new();
                for it in c.items.clone() {
                    let i = self.inv(t, it.elem, env);
                    out.push(implies(it.guard, i));
                }
                self.wrap(&c, Q::All, and(out))
            }
            Ty::Map(k, v) => {
                let c = self.coll_of_term(ty, x);
                let mut out = Vec::new();
                for it in c.items.clone() {
                    let ki = self.inv(k, it.key.clone().unwrap_or(tru()), env);
                    let vi = self.inv(v, it.elem, env);
                    out.push(implies(it.guard, and(vec![ki, vi])));
                }
                self.wrap(&c, Q::All, and(out))
            }
        }
    }

    fn facts_about(
        &mut self,
        facts: &[hir::Expr],
        x: Sx,
        base: &Ty,
        module: ModuleId,
        targs: &[Ty],
    ) -> Sx {
        let mut env = Env::new(module, StateView::Before);
        env.it = Some((x, base.clone()));
        env.targs = targs.to_vec();
        let mut out = Vec::new();
        for f in facts {
            out.push(self.ex(f, &env));
        }
        and(out)
    }

    // ---- expressions

    fn ty_of(&self, e: &hir::Expr, env: &Env) -> Ty {
        if env.targs.is_empty() {
            e.ty.clone()
        } else {
            e.ty.subst(&env.targs)
        }
    }

    /// An expression as a term of the sort of its own type.
    pub fn ex(&mut self, e: &hir::Expr, env: &Env) -> Sx {
        let ty = self.ty_of(e, env);
        match &e.kind {
            ExprKind::Int(s) => a(s.clone()),
            ExprKind::Decimal(s) => a(if s.starts_with('.') {
                format!("0{s}")
            } else {
                s.clone()
            }),
            ExprKind::String(s) => {
                if is_id_chars(s) && s.chars().count() <= 128 {
                    self.literals.insert(s.clone());
                }
                string(s)
            }
            ExprKind::Bool(b) => a(if *b { "true" } else { "false" }),
            ExprKind::Null => {
                self.approx
                    .insert("`null` where its type isn't known".into());
                let s = self.opaque_sort("Any");
                self.fresh_const("null", s)
            }
            ExprKind::Duration { count, unit } => {
                let c = self.ex(count, env);
                app("*", vec![c, a(unit.millis().to_string())])
            }
            ExprKind::Var(n) => match env.vars.iter().rev().find(|(v, _, _)| v == n) {
                Some((_, t, _)) => t.clone(),
                None => self.unknown(&ty, &format!("the name `{n}`")),
            },
            ExprKind::It => match &env.it {
                Some((t, _)) => t.clone(),
                None => self.unknown(&ty, "`it`"),
            },
            ExprKind::State { def, view } => {
                let v = if *view == StateView::Current {
                    env.view
                } else {
                    *view
                };
                self.state(*def, v)
            }
            ExprKind::Variant { ty: def, variant } => {
                let args = match self.base(&ty) {
                    Ty::Named { args, .. } => args,
                    _ => Vec::new(),
                };
                let _ = self.named_sort(*def, &args);
                let key = self.type_key(*def, &args);
                sym(&format!("{key}.{variant}"))
            }
            ExprKind::Unary { op, expr } => {
                let x = self.ex(expr, env);
                match op {
                    hir::UnaryOp::Not => not(x),
                    hir::UnaryOp::Neg => {
                        let xt = self.ty_of(expr, env);
                        let x = self.unwrap_opt(&xt, x);
                        app("-", vec![x])
                    }
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, &ty, env),
            ExprKind::Is {
                expr,
                ty: def,
                variant,
            } => {
                let xt = self.ty_of(expr, env);
                let x = self.ex(expr, env);
                let (guard, x, inner_ty) = if self.is_opt(&xt) {
                    let g = self.is_some(&xt, x.clone());
                    let v = self.val(&xt, x);
                    (g, v, xt.non_null().clone())
                } else {
                    (tru(), x, xt)
                };
                let args = match self.base(&inner_ty) {
                    Ty::Named { args, .. } => args,
                    _ => Vec::new(),
                };
                let _ = self.named_sort(*def, &args);
                let key = self.type_key(*def, &args);
                let tester = Sx::L(vec![
                    Sx::L(vec![a("_"), a("is"), sym(&format!("{key}.{variant}"))]),
                    x,
                ]);
                and(vec![guard, tester])
            }
            ExprKind::If { cond, then, els } => {
                let c = self.ex(cond, env);
                let t = self.ex_as(then, &ty, env);
                let f = self.ex_as(els, &ty, env);
                ite(c, t, f)
            }
            ExprKind::When { error, cond } => {
                let c = self.ex(cond, env);
                let inner = self.ex_as(error, ty.non_null(), env);
                let s = self.some(&ty, inner);
                let n = self.none(&ty);
                ite(c, s, n)
            }
            ExprKind::Field { expr, name, safe } => {
                let rt = self.ty_of(expr, env);
                let r = self.ex(expr, env);
                if self.is_opt(&rt) {
                    let inner_ty = match self.base(&rt) {
                        Ty::Optional(t) => *t,
                        t => t,
                    };
                    let v = self.val(&rt, r.clone());
                    let Some((sel, fty)) = self.select_field(&inner_ty, v, name) else {
                        return self.unknown(&ty, &format!("the field `{name}`"));
                    };
                    if *safe {
                        let g = self.is_some(&rt, r);
                        let inner = self.coerce(sel, &fty, &ty);
                        let n = self.none(&ty);
                        ite(g, inner, n)
                    } else {
                        sel
                    }
                } else {
                    match self.select_field(&rt, r, name) {
                        Some((sel, fty)) => self.coerce(sel, &fty, &ty),
                        None => self.unknown(&ty, &format!("the field `{name}`")),
                    }
                }
            }
            ExprKind::Index { expr, key } => {
                let mt = self.ty_of(expr, env);
                let m = self.ex(expr, env);
                let m = self.unwrap_opt(&mt, m);
                let kty = match self.base(mt.non_null()) {
                    Ty::Map(k, _) => *k,
                    _ => Ty::Error,
                };
                let k = self.ex_as(key, &kty, env);
                app("select", vec![m, k])
            }
            ExprKind::Call {
                def,
                view,
                type_args,
                args,
            } => self.call(*def, *view, type_args, args, &ty, env),
            ExprKind::Construct { def, variant, args } => {
                self.construct(*def, variant.as_deref(), args, &ty, env)
            }
            ExprKind::Builtin { op, receiver, args } => {
                self.builtin(*op, receiver.as_deref(), args, &ty, env)
            }
            ExprKind::Lambda { .. } => self.unknown(&ty, "a lambda outside a collection operation"),
            // About later states: any state now can still meet it, so for
            // consistency it is a free choice.
            ExprKind::Eventually { .. } => self.fresh_const("eventually", a("Bool")),
            ExprKind::Error => self.unknown(&ty, "a part that failed to check"),
        }
    }

    fn unknown(&mut self, ty: &Ty, what: &str) -> Sx {
        self.approx.insert(what.to_string());
        let s = self.sort(ty);
        self.fresh_const("unknown", s)
    }

    /// The value inside an optional that was proven not null.
    fn unwrap_opt(&mut self, ty: &Ty, x: Sx) -> Sx {
        if self.is_opt(ty) { self.val(ty, x) } else { x }
    }

    /// An expression as a term of the sort of `want`.
    pub fn ex_as(&mut self, e: &hir::Expr, want: &Ty, env: &Env) -> Sx {
        if matches!(e.kind, ExprKind::Null) {
            if self.is_opt(want) {
                return self.none(want);
            }
            return self.unknown(want, "`null` where a value is needed");
        }
        let from = self.ty_of(e, env);
        let x = self.ex(e, env);
        self.coerce(x, &from, want)
    }

    /// Convert between the sorts of two types that fit: into an option,
    /// out of one (proven not null), Int into Decimal, a record into a
    /// structural type.
    pub fn coerce(&mut self, x: Sx, from: &Ty, to: &Ty) -> Sx {
        if to.is_unknown() || from.is_unknown() {
            return x;
        }
        let fs = self.sort(from);
        let ts = self.sort(to);
        if fs == ts {
            return x;
        }
        let (fb, tb) = (self.base(from), self.base(to));
        match (&fb, &tb) {
            (Ty::Null, Ty::Optional(_)) => self.none(to),
            (Ty::Optional(f), Ty::Optional(t)) => {
                let g = self.is_some(from, x.clone());
                let v = self.val(from, x);
                let inner = self.coerce(v, f, t);
                let s = self.some(to, inner);
                let n = self.none(to);
                ite(g, s, n)
            }
            (_, Ty::Optional(t)) => {
                let inner = self.coerce(x, from, t);
                self.some(to, inner)
            }
            (Ty::Optional(f), _) => {
                let v = self.val(from, x);
                self.coerce(v, f, to)
            }
            (Ty::Int, Ty::Decimal) => app("to_real", vec![x]),
            (_, Ty::Record(want)) => {
                let mut args = Vec::new();
                for (f, t) in want.clone() {
                    match self.select_field(from, x.clone(), &f) {
                        Some((sel, ft)) => args.push(self.coerce(sel, &ft, &t)),
                        None => return self.unknown(to, "a record of another shape"),
                    }
                }
                let key = self.record_key(want);
                call(&sym(&format!("{key}.mk")), args)
            }
            _ => {
                self.approx.insert(format!("converting `{fs}` to `{ts}`"));
                self.fresh_const("conv", ts)
            }
        }
    }

    fn num_sort_real(&mut self, a_ty: &Ty, b_ty: &Ty) -> bool {
        matches!(self.base(a_ty.non_null()), Ty::Decimal)
            || matches!(self.base(b_ty.non_null()), Ty::Decimal)
    }

    fn binary(
        &mut self,
        op: hir::BinaryOp,
        lhs: &hir::Expr,
        rhs: &hir::Expr,
        ty: &Ty,
        env: &Env,
    ) -> Sx {
        use hir::BinaryOp as B;
        let lt = self.ty_of(lhs, env);
        let rt = self.ty_of(rhs, env);
        match op {
            B::And | B::Or | B::Implies => {
                let l = self.ex(lhs, env);
                let r = self.ex(rhs, env);
                match op {
                    B::And => and(vec![l, r]),
                    B::Or => or(vec![l, r]),
                    _ => implies(l, r),
                }
            }
            B::Eq | B::Ne => {
                let x = self.equal(lhs, rhs, env);
                if op == B::Eq { x } else { not(x) }
            }
            B::Lt | B::Le | B::Gt | B::Ge => {
                let real = self.num_sort_real(&lt, &rt);
                let l = self.operand(lhs, real, env);
                let r = self.operand(rhs, real, env);
                let is_string = matches!(self.base(lt.non_null()), Ty::String | Ty::Id);
                if is_string {
                    match op {
                        B::Lt => app("str.<", vec![l, r]),
                        B::Le => app("str.<=", vec![l, r]),
                        B::Gt => app("str.<", vec![r, l]),
                        _ => app("str.<=", vec![r, l]),
                    }
                } else {
                    let o = match op {
                        B::Lt => "<",
                        B::Le => "<=",
                        B::Gt => ">",
                        _ => ">=",
                    };
                    app(o, vec![l, r])
                }
            }
            B::In | B::NotIn => {
                let x = self.membership(lhs, rhs, env);
                if op == B::In { x } else { not(x) }
            }
            B::Elvis => {
                let l = self.ex(lhs, env);
                let g = self.is_some(&lt, l.clone());
                let v = self.val(&lt, l);
                let inner_ty = match self.base(&lt) {
                    Ty::Optional(t) => *t,
                    t => t,
                };
                let v = self.coerce(v, &inner_ty, ty);
                let r = self.ex_as(rhs, ty, env);
                ite(g, v, r)
            }
            B::Add | B::Sub | B::Mul | B::Div => {
                let lb = self.base(lt.non_null());
                if op == B::Add && lb == Ty::String {
                    let l = self.operand(lhs, false, env);
                    let r = self.operand(rhs, false, env);
                    return app("str.++", vec![l, r]);
                }
                let real = op == B::Div || matches!(self.base(ty), Ty::Decimal);
                let l = self.operand(lhs, real, env);
                let r = self.operand(rhs, real, env);
                let o = match op {
                    B::Add => "+",
                    B::Sub => "-",
                    B::Mul => "*",
                    _ => "/",
                };
                app(o, vec![l, r])
            }
        }
    }

    /// An operand of arithmetic or ordering: unwrapped from an option,
    /// and made real when the other side is.
    fn operand(&mut self, e: &hir::Expr, real: bool, env: &Env) -> Sx {
        let t = self.ty_of(e, env);
        let x = self.ex(e, env);
        let x = self.unwrap_opt(&t, x);
        if real && matches!(self.base(t.non_null()), Ty::Int) {
            app("to_real", vec![x])
        } else {
            x
        }
    }

    fn equal(&mut self, lhs: &hir::Expr, rhs: &hir::Expr, env: &Env) -> Sx {
        let lt = self.ty_of(lhs, env);
        let rt = self.ty_of(rhs, env);
        if matches!(rhs.kind, ExprKind::Null) {
            let l = self.ex(lhs, env);
            return not(self.is_some(&lt, l));
        }
        if matches!(lhs.kind, ExprKind::Null) {
            let r = self.ex(rhs, env);
            return not(self.is_some(&rt, r));
        }
        // compare at the wider type
        let (lo, ro) = (self.is_opt(&lt), self.is_opt(&rt));
        let real = self.num_sort_real(&lt, &rt);
        let mut target = if lo {
            lt.clone()
        } else if ro {
            rt.clone()
        } else {
            lt.clone()
        };
        if real {
            target = if lo || ro {
                Ty::Optional(Box::new(Ty::Decimal))
            } else {
                Ty::Decimal
            };
        }
        let l = self.ex_as(lhs, &target, env);
        let r = self.ex_as(rhs, &target, env);
        eq(l, r)
    }

    fn membership(&mut self, lhs: &hir::Expr, rhs: &hir::Expr, env: &Env) -> Sx {
        let rt = self.ty_of(rhs, env);
        let elem_ty = match self.base(rt.non_null()) {
            Ty::List(t) | Ty::Set(t) => *t,
            Ty::Map(k, _) => *k,
            _ => Ty::Error,
        };
        let x = self.ex_as(lhs, &elem_ty, env);
        match (self.base(rt.non_null()), self.is_derived(rhs)) {
            (Ty::Set(_), false) => {
                let s = self.ex(rhs, env);
                let s = self.unwrap_opt(&rt, s);
                app("select", vec![s, x])
            }
            (Ty::Map(_, v), false) => {
                let m = self.ex(rhs, env);
                let m = self.unwrap_opt(&rt, m);
                let opt = Ty::Optional(v);
                let sel = app("select", vec![m, x]);
                self.is_some(&opt, sel)
            }
            (Ty::List(_), false) => {
                let s = self.ex(rhs, env);
                let s = self.unwrap_opt(&rt, s);
                app("seq.contains", vec![s, app("seq.unit", vec![x])])
            }
            _ => {
                let c = self.coll(rhs, env);
                let items: Vec<Sx> = c
                    .items
                    .iter()
                    .map(|it| and(vec![it.guard.clone(), eq(it.elem.clone(), x.clone())]))
                    .collect();
                self.wrap(&c, Q::Any, or(items))
            }
        }
    }

    // ---- calls and construction

    fn call(
        &mut self,
        def: DefId,
        view: StateView,
        type_args: &[Ty],
        args: &[hir::Expr],
        ty: &Ty,
        env: &Env,
    ) -> Sx {
        let targs: Vec<Ty> = type_args.iter().map(|t| t.subst(&env.targs)).collect();
        let (params, body) = match &self.p.def(def).kind {
            DefKind::Fn(f) => (
                f.params
                    .iter()
                    .map(|p| (p.name.clone(), p.ty.subst(&targs)))
                    .collect::<Vec<_>>(),
                f.body.clone(),
            ),
            _ => return self.unknown(ty, "an action call outside a call local"),
        };
        let mut vals = Vec::new();
        for (a, (_, pt)) in args.iter().zip(&params) {
            vals.push(self.ex_as(a, pt, env));
        }
        match body {
            Some(body) => {
                if self.depth > 40 {
                    return self.unknown(ty, "a function nested too deeply");
                }
                self.depth += 1;
                let v = if view == StateView::Current {
                    env.view
                } else {
                    view
                };
                // what its module has proven about it may help
                self.lemmas_for.insert(def.module);
                let mut inner = Env::new(def.module, v);
                inner.targs = targs.clone();
                for ((n, t), x) in params.iter().zip(vals) {
                    inner.bind(n, x, t.clone());
                }
                let x = self.ex(&body, &inner);
                self.depth -= 1;
                let ret = body.ty.subst(&targs);
                self.coerce(x, &ret, ty)
            }
            None => {
                // an opaque function: only its trusted lemmas are known
                self.lemmas_for.insert(def.module);
                if !targs.is_empty() && !self.targs_seen.contains(&targs) {
                    self.targs_seen.push(targs.clone());
                }
                let sorts: Vec<Sx> = params.iter().map(|(_, t)| self.sort(t)).collect();
                let ret = match &self.p.def(def).kind {
                    DefKind::Fn(f) => f.ret.subst(&targs),
                    _ => Ty::Error,
                };
                let rs = self.sort(&ret);
                let key = if targs.is_empty() {
                    self.p.qualified_name(def)
                } else {
                    let ts: Vec<String> = targs.iter().map(|t| self.sort(t).to_string()).collect();
                    format!("{}<{}>", self.p.qualified_name(def), ts.join(","))
                };
                let f = sym(&key);
                if self.fun_keys.insert(key.clone()) {
                    self.funs
                        .push(app("declare-fun", vec![f.clone(), Sx::L(sorts), rs]));
                }
                let x = call(&f, vals);
                self.coerce(x, &ret, ty)
            }
        }
    }

    fn construct(
        &mut self,
        def: DefId,
        variant: Option<&str>,
        args: &[hir::Expr],
        ty: &Ty,
        env: &Env,
    ) -> Sx {
        let targs = match &ty {
            Ty::Named { args, .. } => args.clone(),
            _ => Vec::new(),
        };
        let (ctor, fields): (Sx, Vec<Ty>) = match variant {
            Some(v) => {
                let _ = self.named_sort(def, &targs);
                let key = self.type_key(def, &targs);
                let fields = match &self.p.def(def).kind {
                    DefKind::Type(t) => match &t.body {
                        TypeBody::Variants(vs) => vs
                            .iter()
                            .find(|x| x.name == v)
                            .map(|x| {
                                x.fields
                                    .iter()
                                    .flatten()
                                    .map(|f| f.ty.subst(&targs))
                                    .collect()
                            })
                            .unwrap_or_default(),
                        _ => Vec::new(),
                    },
                    _ => Vec::new(),
                };
                (sym(&format!("{key}.{v}")), fields)
            }
            None => match self.record_ctor(ty) {
                Some((ctor, fields)) => (sym(&ctor), fields.into_iter().map(|(_, t)| t).collect()),
                None => return self.unknown(ty, "constructing a value without fields"),
            },
        };
        let mut xs = Vec::new();
        for (a, t) in args.iter().zip(&fields) {
            xs.push(self.ex_as(a, t, env));
        }
        call(&ctor, xs)
    }

    // ---- collections

    /// Whether an expression is a collection built by an operation, which
    /// has no term of its own until it is materialised.
    fn is_derived(&self, e: &hir::Expr) -> bool {
        matches!(
            &e.kind,
            ExprKind::Builtin {
                op: Builtin::Filter
                    | Builtin::Map
                    | Builtin::Keys
                    | Builtin::Values
                    | Builtin::ToList
                    | Builtin::ToSet
                    | Builtin::Indexed
                    | Builtin::FlatMap
                    | Builtin::SortedBy
                    | Builtin::Take
                    | Builtin::TakeLast
                    | Builtin::ListOf
                    | Builtin::SetOf,
                ..
            }
        )
    }

    /// The elements of a collection term.
    fn coll_of_term(&mut self, ty: &Ty, x: Sx) -> Coll {
        // a list written out: its elements, one by one
        if matches!(self.base(ty), Ty::List(_))
            && let Some(es) = written_list(&x)
        {
            return Coll {
                items: es
                    .into_iter()
                    .map(|elem| Item {
                        guard: tru(),
                        key: None,
                        elem,
                    })
                    .collect(),
                ordered: Some(x),
                is_set: false,
                binder: None,
                more: Vec::new(),
            };
        }
        // a replay's pinned maps have known entries: those, exactly
        let pinned = self.pinned.is_some() && self.enums.contains_key(&x);
        if self.unbounded && !pinned {
            return self.coll_of_term_unbounded(ty, x);
        }
        match self.base(ty) {
            Ty::List(t) => {
                self.side(app(
                    "<=",
                    vec![app("seq.len", vec![x.clone()]), int(self.list_bound as i64)],
                ));
                let _ = t;
                let items = (0..self.list_bound)
                    .map(|i| Item {
                        guard: app("<", vec![int(i as i64), app("seq.len", vec![x.clone()])]),
                        key: None,
                        elem: app("seq.nth", vec![x.clone(), int(i as i64)]),
                    })
                    .collect();
                Coll {
                    items,
                    ordered: Some(x),
                    is_set: false,
                    binder: None,
                    more: Vec::new(),
                }
            }
            Ty::Set(_) => {
                let es = self.entries(ty, &x);
                Coll {
                    items: es
                        .into_iter()
                        .map(|e| Item {
                            guard: e.present,
                            key: None,
                            elem: e.key,
                        })
                        .collect(),
                    ordered: None,
                    is_set: true,
                    binder: None,
                    more: Vec::new(),
                }
            }
            Ty::Map(..) => {
                let es = self.entries(ty, &x);
                Coll {
                    items: es
                        .into_iter()
                        .map(|e| Item {
                            guard: e.present,
                            key: Some(e.key),
                            elem: e.val.unwrap_or(tru()),
                        })
                        .collect(),
                    ordered: None,
                    is_set: false,
                    binder: None,
                    more: Vec::new(),
                }
            }
            _ => Coll {
                items: Vec::new(),
                ordered: None,
                is_set: false,
                binder: None,
                more: Vec::new(),
            },
        }
    }

    /// A collection expression, unfolded.
    pub(crate) fn coll(&mut self, e: &hir::Expr, env: &Env) -> Coll {
        let keep = std::mem::replace(&mut self.keep_keys, false);
        let ty = self.ty_of(e, env);
        if let ExprKind::Builtin { op, receiver, args } = &e.kind {
            match op {
                Builtin::Values | Builtin::Keys => {
                    let r = receiver.as_deref().expect("a receiver");
                    let mut c = self.coll(r, env);
                    if *op == Builtin::Keys {
                        for it in &mut c.items {
                            it.elem = it.key.clone().unwrap_or(tru());
                        }
                        c.is_set = true;
                    }
                    for it in &mut c.items {
                        if *op == Builtin::Values && !keep {
                            it.key = None;
                        }
                    }
                    c.ordered = None;
                    return c;
                }
                Builtin::Filter => {
                    let r = receiver.as_deref().expect("a receiver");
                    let rt = self.ty_of(r, env);
                    self.keep_keys = keep;
                    let mut c = self.coll(r, env);
                    for it in &mut c.items {
                        let p = self.apply(&args[0], it, &rt, env);
                        it.guard = and(vec![it.guard.clone(), p]);
                    }
                    if !matches!(self.base(&ty), Ty::List(_)) || c.ordered.is_some() {
                        c.ordered = None;
                    }
                    return c;
                }
                Builtin::Map => {
                    let r = receiver.as_deref().expect("a receiver");
                    let rt = self.ty_of(r, env);
                    let mut c = self.coll(r, env);
                    for it in &mut c.items {
                        it.elem = self.apply(&args[0], it, &rt, env);
                        it.key = None;
                    }
                    c.ordered = None;
                    c.is_set = matches!(self.base(&ty), Ty::Set(_));
                    return c;
                }
                Builtin::ToSet => {
                    let r = receiver.as_deref().expect("a receiver");
                    let mut c = self.coll(r, env);
                    for it in &mut c.items {
                        it.key = None;
                    }
                    c.ordered = None;
                    c.is_set = true;
                    return c;
                }
                Builtin::ToList => {
                    let r = receiver.as_deref().expect("a receiver");
                    let mut c = self.coll(r, env);
                    match &c.binder {
                        // each element once
                        None => c.items = self.distinct_items(&c),
                        // a set built by `map` may hold one value under
                        // two bound values, and a list would count both
                        Some(b) if c.items.iter().any(|it| it.elem != b.var) => {
                            self.end(&c);
                            let x = self
                                .unknown(&ty, "a list of a set built by `map`, without a bound");
                            return self.coll_of_term(&ty, x);
                        }
                        Some(_) => {}
                    }
                    for it in &mut c.items {
                        it.key = None;
                    }
                    c.ordered = None;
                    c.is_set = false;
                    return c;
                }
                Builtin::Indexed => {
                    // the list as a term, then each position with its
                    // element
                    let r = receiver.as_deref().expect("a receiver");
                    let rt = self.ty_of(r, env);
                    let x = self.ex(r, env);
                    let x = self.unwrap_opt(&rt, x);
                    let mut c = self.coll_of_term(rt.non_null(), x);
                    let var = c.binder.as_ref().map(|b| b.var.clone());
                    for (i, it) in c.items.iter_mut().enumerate() {
                        it.key = Some(var.clone().unwrap_or(int(i as i64)));
                    }
                    c.ordered = None;
                    c.is_set = false;
                    return c;
                }
                Builtin::FlatMap => {
                    let r = receiver.as_deref().expect("a receiver");
                    let rt = self.ty_of(r, env);
                    let outer = self.coll(r, env);
                    let mut items = Vec::new();
                    let mut more = outer.more.clone();
                    for it in &outer.items {
                        let Some((inner_env, body)) = self.lambda_env(&args[0], it, &rt, env)
                        else {
                            continue;
                        };
                        let inner = self.coll(body, &inner_env);
                        more.extend(inner.binder.clone());
                        more.extend(inner.more.clone());
                        for x in inner.items {
                            items.push(Item {
                                guard: and(vec![it.guard.clone(), x.guard]),
                                key: None,
                                elem: x.elem,
                            });
                        }
                    }
                    return Coll {
                        items,
                        ordered: None,
                        is_set: matches!(self.base(&ty), Ty::Set(_)),
                        binder: outer.binder,
                        more,
                    };
                }
                Builtin::ListOf | Builtin::SetOf => {
                    let elem_ty = match self.base(&ty) {
                        Ty::List(t) | Ty::Set(t) => *t,
                        _ => Ty::Error,
                    };
                    let items = args
                        .iter()
                        .map(|a| {
                            let x = self.ex_as(a, &elem_ty, env);
                            Item {
                                guard: tru(),
                                key: None,
                                elem: x,
                            }
                        })
                        .collect();
                    return Coll {
                        items,
                        ordered: None,
                        is_set: *op == Builtin::SetOf,
                        binder: None,
                        more: Vec::new(),
                    };
                }
                Builtin::ListEmpty | Builtin::SetEmpty | Builtin::MapEmpty => {
                    return Coll {
                        items: Vec::new(),
                        ordered: None,
                        is_set: *op == Builtin::SetEmpty,
                        binder: None,
                        more: Vec::new(),
                    };
                }
                Builtin::SortedBy | Builtin::Take | Builtin::TakeLast => {
                    let x = self.ex(e, env);
                    return self.coll_of_term(&ty, x);
                }
                _ => {}
            }
        }
        let x = self.ex(e, env);
        let x = self.unwrap_opt(&ty, x);
        self.coll_of_term(ty.non_null(), x)
    }

    /// A collection's elements, each with its key where it comes from a
    /// map (`m.values.filter {..}` keeps the keys of `m`), for comparing
    /// with a collection the code built. With no bound, the one element
    /// stands for every element through a variable, whose scope stays
    /// open until [`Enc::end_unfolded`].
    pub fn unfold(&mut self, e: &hir::Expr, env: &Env) -> Unfolded {
        self.keep_keys = true;
        let c = self.coll(e, env);
        self.keep_keys = false;
        Unfolded {
            items: c
                .items
                .iter()
                .map(|it| (it.guard.clone(), it.key.clone(), it.elem.clone()))
                .collect(),
            binder: c.binder.as_ref().map(|b| (b.var.clone(), b.sort.clone())),
            ordered: c.ordered.is_some(),
            is_set: c.is_set,
            coll: c,
        }
    }

    /// Close the scope [`Enc::unfold`] opened.
    pub fn end_unfolded(&mut self, u: &Unfolded) {
        self.end(&u.coll);
    }

    /// Apply a lambda to one element.
    fn apply(&mut self, lambda: &hir::Expr, it: &Item, coll_ty: &Ty, env: &Env) -> Sx {
        match self.lambda_env(lambda, it, coll_ty, env) {
            Some((inner, body)) => self.ex(body, &inner),
            None => self.unknown(&Ty::Bool, "a lambda of another shape"),
        }
    }

    /// A lambda's body, and the scope it is read in for one element.
    fn lambda_env<'e>(
        &mut self,
        lambda: &'e hir::Expr,
        it: &Item,
        coll_ty: &Ty,
        env: &Env,
    ) -> Option<(Env, &'e hir::Expr)> {
        let ExprKind::Lambda { params, body } = &lambda.kind else {
            return None;
        };
        let (kt, vt) = match self.base(coll_ty.non_null()) {
            Ty::List(t) | Ty::Set(t) => (None, *t),
            Ty::Map(k, v) => (Some(*k), *v),
            _ => (None, Ty::Error),
        };
        let mut inner = env.clone();
        match (params.as_slice(), &kt) {
            ([k, v], Some(kt)) => {
                inner.bind(k, it.key.clone().unwrap_or(tru()), kt.clone());
                inner.bind(v, it.elem.clone(), vt.clone());
            }
            ([one], _) if one == "it" => inner.it = Some((it.elem.clone(), vt.clone())),
            ([one], _) => inner.bind(one, it.elem.clone(), vt.clone()),
            _ => return None,
        }
        Some((inner, body))
    }

    /// Element type of a collection type, as lambdas see it.
    fn elem_ty(&self, ty: &Ty) -> Ty {
        match self.base(ty.non_null()) {
            Ty::List(t) | Ty::Set(t) => *t,
            Ty::Map(_, v) => *v,
            _ => Ty::Error,
        }
    }

    /// Items with duplicates of earlier ones switched off, for counting
    /// the elements of a set.
    fn distinct_items(&self, c: &Coll) -> Vec<Item> {
        let mut out: Vec<Item> = Vec::new();
        for (i, it) in c.items.iter().enumerate() {
            let earlier: Vec<Sx> = c.items[..i]
                .iter()
                .map(|o| and(vec![o.guard.clone(), eq(o.elem.clone(), it.elem.clone())]))
                .collect();
            out.push(Item {
                guard: and(vec![it.guard.clone(), not(or(earlier))]),
                key: it.key.clone(),
                elem: it.elem.clone(),
            });
        }
        out
    }

    fn builtin(
        &mut self,
        op: Builtin,
        receiver: Option<&hir::Expr>,
        args: &[hir::Expr],
        ty: &Ty,
        env: &Env,
    ) -> Sx {
        // the size of a filtered collection is the count of what passes,
        // which is stated for collections of any size; a function with no
        // parameters is looked through first
        if op == Builtin::Size
            && let Some(r) = receiver
        {
            let mut r = r;
            if let ExprKind::Call {
                def, args: cargs, ..
            } = &r.kind
                && cargs.is_empty()
                && let DefKind::Fn(f) = &self.p.def(*def).kind
                && f.params.is_empty()
                && let Some(body) = &f.body
            {
                r = body;
            }
            if let ExprKind::Builtin {
                op: Builtin::Filter,
                receiver: Some(inner),
                args: fargs,
            } = &r.kind
            {
                return self.builtin(Builtin::Count, Some(inner), fargs, ty, env);
            }
        }
        if matches!(
            op,
            Builtin::Size | Builtin::Count | Builtin::Sum | Builtin::Take | Builtin::TakeLast
        ) {
            self.counts = true;
            self.counting = true;
        }
        // a method on an optional receiver with `?.`
        if let Some(r) = receiver {
            let rt = self.ty_of(r, env);
            if self.is_opt(&rt)
                && self.is_opt(ty)
                && !self.is_derived(r)
                && !matches!(op, Builtin::Filter | Builtin::Map)
            {
                let x = self.ex(r, env);
                let g = self.is_some(&rt, x.clone());
                let v = self.val(&rt, x);
                let inner_ty = ty.non_null().clone();
                let rt_inner = rt.non_null().clone();
                let fresh_r = hir::Expr {
                    kind: ExprKind::Var("recv!".into()),
                    ty: rt_inner.clone(),
                    span: r.span,
                };
                let mut inner_env = env.clone();
                inner_env.bind("recv!", v, rt_inner);
                let inner = self.builtin(op, Some(&fresh_r), args, &inner_ty, &inner_env);
                let s = self.some(ty, inner);
                let n = self.none(ty);
                return ite(g, s, n);
            }
        }
        let recv_ty = receiver.map(|r| self.ty_of(r, env)).unwrap_or(Ty::Error);
        let scalar = |enc: &mut Self| {
            let r = receiver.expect("a receiver");
            let x = enc.ex(r, env);
            enc.unwrap_opt(&recv_ty, x)
        };
        match op {
            Builtin::Length => app("str.len", vec![scalar(self)]),
            Builtin::StartsWith | Builtin::EndsWith | Builtin::Contains => {
                let s = scalar(self);
                let x = self.ex_as(&args[0], &Ty::String, env);
                match op {
                    Builtin::StartsWith => app("str.prefixof", vec![x, s]),
                    Builtin::EndsWith => app("str.suffixof", vec![x, s]),
                    _ => app("str.contains", vec![s, x]),
                }
            }
            Builtin::Matches => {
                let s = scalar(self);
                match &args[0].kind {
                    ExprKind::String(p) => match regex::translate(p) {
                        Some(re) if self.unbounded && self.pinned.is_none() => {
                            // for proofs each pattern is a name. What it
                            // means is said only of the texts that are
                            // written out (see `script`): with the pattern
                            // itself in sight the solver stalls on
                            // questions that never needed it. Knowing less
                            // can cost a proof, never fake one.
                            let key = re.to_string();
                            let name = match self.match_names.get(&key) {
                                Some((n, _)) => n.clone(),
                                None => {
                                    self.fresh += 1;
                                    let name = sym(&format!("matches!{}", self.fresh));
                                    self.match_names.insert(key, (name.clone(), re));
                                    self.funs.push(app(
                                        "declare-fun",
                                        vec![name.clone(), Sx::L(vec![a("String")]), a("Bool")],
                                    ));
                                    name
                                }
                            };
                            call(&name, vec![s])
                        }
                        Some(re) => app("str.in_re", vec![s, re]),
                        None => self.unknown(&Ty::Bool, "a pattern this version can't translate"),
                    },
                    _ => self.unknown(&Ty::Bool, "a computed pattern"),
                }
            }
            Builtin::Scale => {
                // exact for up to 12 decimal places
                let x = scalar(self);
                let x = if matches!(self.base(&recv_ty), Ty::Int) {
                    app("to_real", vec![x])
                } else {
                    x
                };
                self.approx.insert(SCALE_LOOSE.into());
                if self.in_quant {
                    self.scales.1 = true;
                } else {
                    self.scales.0.push(x.clone());
                }
                // for proofs the count has a name, with one fact that says
                // what it means: written out at every use, the arithmetic
                // keeps the solver from seeing that two uses are the same
                let named = self.unbounded && self.pinned.is_none();
                let of = if named { a("s!") } else { x.clone() };
                let mut out = int(13);
                for n in (0..=12).rev() {
                    let scaled = app("*", vec![of.clone(), a(format!("{}.0", 10_i64.pow(n)))]);
                    out = ite(app("is_int", vec![scaled]), int(n as i64), out);
                }
                if !named {
                    return out;
                }
                if self.fun_keys.insert("usef.scale".into()) {
                    self.funs.push(app(
                        "declare-fun",
                        vec![a("usef.scale"), Sx::L(vec![a("Real")]), a("Int")],
                    ));
                    let held = app("usef.scale", vec![of.clone()]);
                    self.set_facts.push(app(
                        "forall",
                        vec![
                            Sx::L(vec![Sx::L(vec![of, a("Real")])]),
                            app(
                                "!",
                                vec![eq(held.clone(), out), a(":pattern"), Sx::L(vec![held])],
                            ),
                        ],
                    ));
                }
                app("usef.scale", vec![x])
            }
            Builtin::Size => {
                let r = receiver.expect("a receiver");
                let seq_term = !self.is_derived(r)
                    || matches!(
                        &r.kind,
                        ExprKind::Builtin {
                            op: Builtin::SortedBy | Builtin::Take | Builtin::TakeLast,
                            ..
                        }
                    );
                if matches!(self.base(recv_ty.non_null()), Ty::List(_)) && seq_term {
                    return app("seq.len", vec![scalar(self)]);
                }
                let c = self.coll(r, env);
                if c.binder.is_some() {
                    return self.count_coll(&c, Vec::new(), ty);
                }
                let items = if c.is_set {
                    self.distinct_items(&c)
                } else {
                    c.items
                };
                plus(
                    items
                        .into_iter()
                        .map(|it| ite(it.guard, int(1), int(0)))
                        .collect(),
                    int(0),
                )
            }
            Builtin::All | Builtin::Any | Builtin::None | Builtin::Count => {
                let r = receiver.expect("a receiver");
                let c = self.coll(r, env);
                let items = if op == Builtin::Count && c.is_set && c.binder.is_none() {
                    self.distinct_items(&c)
                } else {
                    c.items.clone()
                };
                let mut out = Vec::new();
                for it in &items {
                    let p = self.apply(&args[0], it, &recv_ty, env);
                    out.push((it.guard.clone(), p));
                }
                if c.binder.is_some() {
                    let each = |out: &[(Sx, Sx)]| -> Sx {
                        and(out
                            .iter()
                            .map(|(g, p)| implies(g.clone(), p.clone()))
                            .collect())
                    };
                    let some = |out: &[(Sx, Sx)]| -> Sx {
                        or(out
                            .iter()
                            .map(|(g, p)| and(vec![g.clone(), p.clone()]))
                            .collect())
                    };
                    return match op {
                        Builtin::All => self.wrap(&c, Q::All, each(&out)),
                        Builtin::Any => self.wrap(&c, Q::Any, some(&out)),
                        Builtin::None => not(self.wrap(&c, Q::Any, some(&out))),
                        _ => {
                            let ps = out.into_iter().map(|(_, p)| p).collect();
                            self.count_coll(&c, ps, ty)
                        }
                    };
                }
                match op {
                    Builtin::All => and(out.into_iter().map(|(g, p)| implies(g, p)).collect()),
                    Builtin::Any => or(out.into_iter().map(|(g, p)| and(vec![g, p])).collect()),
                    Builtin::None => {
                        not(or(out.into_iter().map(|(g, p)| and(vec![g, p])).collect()))
                    }
                    _ => plus(
                        out.into_iter()
                            .map(|(g, p)| ite(and(vec![g, p]), int(1), int(0)))
                            .collect(),
                        int(0),
                    ),
                }
            }
            Builtin::Sum => {
                let r = receiver.expect("a receiver");
                let c = self.coll(r, env);
                let real = matches!(self.base(ty), Ty::Decimal);
                let zero = if real { a("0.0") } else { int(0) };
                let elem_ty = self.elem_ty(&recv_ty);
                if c.binder.is_some() && !c.single() {
                    self.end(&c);
                    return self.unknown(ty, "a sum over what `.flatMap` built, without a bound");
                }
                if c.binder.is_some() {
                    let it = c.items[0].clone();
                    let (v, vty) = match args.first() {
                        Some(l) => {
                            let lty = match &l.kind {
                                ExprKind::Lambda { body, .. } => self.ty_of(body, env),
                                _ => Ty::Error,
                            };
                            (self.apply(l, &it, &recv_ty, env), lty)
                        }
                        None => (it.elem.clone(), elem_ty.clone()),
                    };
                    let v = self.unwrap_opt(&vty, v);
                    let v = if real && matches!(self.base(vty.non_null()), Ty::Int) {
                        app("to_real", vec![v])
                    } else {
                        v
                    };
                    return self.sum_list(&c, ite(it.guard.clone(), v, zero.clone()), zero, ty);
                }
                let mut terms = Vec::new();
                for it in &c.items {
                    let (v, vty) = match args.first() {
                        Some(l) => {
                            let lty = match &l.kind {
                                ExprKind::Lambda { body, .. } => self.ty_of(body, env),
                                _ => Ty::Error,
                            };
                            (self.apply(l, it, &recv_ty, env), lty)
                        }
                        None => (it.elem.clone(), elem_ty.clone()),
                    };
                    let v = self.unwrap_opt(&vty, v);
                    let v = if real && matches!(self.base(vty.non_null()), Ty::Int) {
                        app("to_real", vec![v])
                    } else {
                        v
                    };
                    terms.push(ite(it.guard.clone(), v, zero.clone()));
                }
                plus(terms, zero)
            }
            Builtin::Find => {
                let r = receiver.expect("a receiver");
                let c = self.coll(r, env);
                if c.binder.is_some() && !c.single() {
                    self.end(&c);
                    return self.unknown(ty, "`.find` over what `.flatMap` built, without a bound");
                }
                if c.binder.is_some() {
                    let it = c.items[0].clone();
                    let p = self.apply(&args[0], &it, &recv_ty, env);
                    return self.find_list(&c, p, ty);
                }
                let mut out = self.none(ty);
                for it in c.items.iter().rev() {
                    let p = self.apply(&args[0], it, &recv_ty, env);
                    let s = self.some(ty, it.elem.clone());
                    out = ite(and(vec![it.guard.clone(), p]), s, out);
                }
                out
            }
            Builtin::IsDistinct => {
                let r = receiver.expect("a receiver");
                let c = self.coll(r, env);
                if c.binder.is_some() {
                    if c.is_set {
                        self.end(&c);
                        return tru();
                    }
                    return self.distinct_list(&c, ty);
                }
                if c.is_set {
                    return tru();
                }
                let mut out = Vec::new();
                for i in 0..c.items.len() {
                    for j in i + 1..c.items.len() {
                        let (x, y) = (&c.items[i], &c.items[j]);
                        out.push(implies(
                            and(vec![x.guard.clone(), y.guard.clone()]),
                            not(eq(x.elem.clone(), y.elem.clone())),
                        ));
                    }
                }
                and(out)
            }
            Builtin::Filter
            | Builtin::Map
            | Builtin::Keys
            | Builtin::Values
            | Builtin::ToList
            | Builtin::ToSet
            | Builtin::Indexed
            | Builtin::FlatMap
            | Builtin::ListOf
            | Builtin::SetOf => {
                let c = self.coll(
                    &hir::Expr {
                        kind: ExprKind::Builtin {
                            op,
                            receiver: receiver.map(|r| Box::new(r.clone())),
                            args: args.to_vec(),
                        },
                        ty: ty.clone(),
                        span: Span::at(0),
                    },
                    env,
                );
                self.materialize(c, ty)
            }
            Builtin::ListEmpty => Sx::L(vec![a("as"), a("seq.empty"), self.sort(ty)]),
            Builtin::SetEmpty => {
                Sx::L(vec![Sx::L(vec![a("as"), a("const"), self.sort(ty)]), fls()])
            }
            Builtin::MapEmpty => {
                let v = match self.base(ty) {
                    Ty::Map(_, v) => *v,
                    _ => Ty::Error,
                };
                let n = self.none(&Ty::Optional(Box::new(v)));
                Sx::L(vec![Sx::L(vec![a("as"), a("const"), self.sort(ty)]), n])
            }
            Builtin::SortedBy => {
                let r = receiver.expect("a receiver");
                let c = self.coll(r, env);
                if c.binder.is_some() {
                    return self.sorted_list(c, &args[0], &recv_ty, ty, env);
                }
                self.sorted(c, &args[0], &recv_ty, ty, env)
            }
            Builtin::Take | Builtin::TakeLast => {
                let r = receiver.expect("a receiver");
                let s = self.ex(r, env);
                let s = self.unwrap_opt(&recv_ty, s);
                let n = self.ex(&args[0], env);
                let len = app("seq.len", vec![s.clone()]);
                let n = ite(
                    app("<", vec![n.clone(), int(0)]),
                    int(0),
                    ite(app(">", vec![n.clone(), len.clone()]), len.clone(), n),
                );
                if op == Builtin::Take {
                    app("seq.extract", vec![s, int(0), n])
                } else {
                    app("seq.extract", vec![s, app("-", vec![len, n.clone()]), n])
                }
            }
            Builtin::Each => self.unknown(ty, "`.each` outside changes"),
        }
    }

    /// A collection as a term of its type.
    fn materialize(&mut self, c: Coll, ty: &Ty) -> Sx {
        if c.binder.is_some() {
            if let Some(s) = c.ordered.clone() {
                self.end(&c);
                return s;
            }
            return self.materialize_unbounded(c, ty);
        }
        if let Some(s) = c.ordered {
            return s;
        }
        let sort = self.sort(ty);
        match self.base(ty) {
            Ty::List(_) => {
                let empty = Sx::L(vec![a("as"), a("seq.empty"), sort.clone()]);
                let parts: Vec<Sx> = c
                    .items
                    .into_iter()
                    .map(|it| ite(it.guard, app("seq.unit", vec![it.elem]), empty.clone()))
                    .collect();
                match parts.len() {
                    0 => empty,
                    1 => parts.into_iter().next().unwrap(),
                    _ => app("seq.++", parts),
                }
            }
            Ty::Set(_) => {
                let mut term = Sx::L(vec![Sx::L(vec![a("as"), a("const"), sort.clone()]), fls()]);
                // each step uses the set so far twice: past a few items it
                // is given a name, or the term doubles with every item
                let name = c.items.len() > 4;
                for it in c.items {
                    if name {
                        let named = self.fresh_const("set", sort.clone());
                        self.side(eq(named.clone(), term));
                        term = named;
                    }
                    term = ite(
                        it.guard,
                        app("store", vec![term.clone(), it.elem, tru()]),
                        term,
                    );
                }
                term
            }
            Ty::Map(_, v) => {
                let opt = Ty::Optional(v);
                let n = self.none(&opt);
                let mut term = Sx::L(vec![Sx::L(vec![a("as"), a("const"), sort.clone()]), n]);
                let name = c.items.len() > 4;
                for it in c.items {
                    if name {
                        let named = self.fresh_const("map", sort.clone());
                        self.side(eq(named.clone(), term));
                        term = named;
                    }
                    let Some(k) = it.key else {
                        return self.unknown(ty, "a map without keys");
                    };
                    let s = self.some(&opt, it.elem);
                    term = ite(it.guard, app("store", vec![term.clone(), k, s]), term);
                }
                term
            }
            _ => self.unknown(ty, "a collection of an unknown kind"),
        }
    }

    /// `.sortedBy { key }`: a fresh list that is a sorted permutation of
    /// the elements. Exact up to the bound.
    fn sorted(&mut self, c: Coll, key: &hir::Expr, coll_ty: &Ty, ty: &Ty, env: &Env) -> Sx {
        let sort = self.sort(ty);
        let r = self.fresh_const("sorted", sort);
        let n = c.items.len();
        let len = app("seq.len", vec![r.clone()]);
        let count = plus(
            c.items
                .iter()
                .map(|it| ite(it.guard.clone(), int(1), int(0)))
                .collect(),
            int(0),
        );
        self.side(eq(len.clone(), count));
        let elem_ty = self.elem_ty(coll_ty);
        let at = |j: usize| app("seq.nth", vec![r.clone(), int(j as i64)]);
        for j in 0..n {
            let inside = app("<", vec![int(j as i64), len.clone()]);
            let from: Vec<Sx> = c
                .items
                .iter()
                .map(|it| and(vec![it.guard.clone(), eq(it.elem.clone(), at(j))]))
                .collect();
            self.side(implies(inside.clone(), or(from)));
            if j + 1 < n {
                let next = app("<", vec![int(j as i64 + 1), len.clone()]);
                let kj = self.apply(
                    key,
                    &Item {
                        guard: tru(),
                        key: None,
                        elem: at(j),
                    },
                    coll_ty,
                    env,
                );
                let kn = self.apply(
                    key,
                    &Item {
                        guard: tru(),
                        key: None,
                        elem: at(j + 1),
                    },
                    coll_ty,
                    env,
                );
                let kty = match &key.kind {
                    ExprKind::Lambda { body, .. } => self.ty_of(body, env),
                    _ => Ty::Error,
                };
                let le = if matches!(self.base(&kty), Ty::String | Ty::Id) {
                    app("str.<=", vec![kj, kn])
                } else {
                    app("<=", vec![kj, kn])
                };
                self.side(implies(next, le));
            }
        }
        // a permutation: each element appears as often as in the source
        for it in &c.items {
            let in_src = plus(
                c.items
                    .iter()
                    .map(|o| {
                        ite(
                            and(vec![o.guard.clone(), eq(o.elem.clone(), it.elem.clone())]),
                            int(1),
                            int(0),
                        )
                    })
                    .collect(),
                int(0),
            );
            let in_r = plus(
                (0..n)
                    .map(|j| {
                        ite(
                            and(vec![
                                app("<", vec![int(j as i64), len.clone()]),
                                eq(at(j), it.elem.clone()),
                            ]),
                            int(1),
                            int(0),
                        )
                    })
                    .collect(),
                int(0),
            );
            self.side(implies(it.guard.clone(), eq(in_src, in_r)));
        }
        let _ = elem_ty;
        r
    }
}

/// The longest list any contract writes out with `List.of`.
fn longest_list(p: &Program) -> usize {
    let mut n = 0;
    for m in &p.modules {
        for d in &m.defs {
            for e in d.exprs() {
                e.visit(&mut |x| {
                    if let ExprKind::Builtin {
                        op: Builtin::ListOf,
                        args,
                        ..
                    } = &x.kind
                    {
                        n = n.max(args.len());
                    }
                });
            }
        }
    }
    n
}

/// Every text written out in a term.
fn written_texts(x: &Sx, out: &mut BTreeSet<String>) {
    match x {
        Sx::A(s) if s.starts_with('"') => {
            out.insert(s.clone());
        }
        Sx::A(_) => {}
        Sx::L(xs) => xs.iter().for_each(|x| written_texts(x, out)),
    }
}
