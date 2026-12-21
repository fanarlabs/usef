//! Collections with no bound, for proofs.
//!
//! In this mode a map, set or list is its array or sequence and nothing
//! more: an operation over its elements is a quantifier over one bound
//! variable (a key, or a list index), and a count is a function with
//! facts about it. The solver's "no example" is then a proof for
//! collections of every size; its examples are not trusted (quantifiers
//! make them partial), so a counterexample always comes from the bounded
//! encoding.
//!
//! Counts. `m.values.count { it.owner == u }` becomes `cnt!3(m, u)`: the
//! condition with the bound variable kept and every other part (here `m`
//! and `u`) passed in, so that two counts with the same shape share one
//! function and are equal when their arguments are. What is known about
//! each count function:
//!
//! - it is never negative;
//! - an element that meets the condition makes it at least 1;
//! - for each write `x = store(y, k, v)` the encoder made, counting over
//!   `x` is counting over `y`, less 1 if `k` counted in `y`, plus 1 if it
//!   counts in `x`. This holds because the condition reads the map only
//!   at the bound key.

use std::collections::HashMap;

use super::*;

/// The bound variable of a collection being unfolded, open in the
/// encoder's scope until the operation over it is finished.
#[derive(Clone, Debug)]
pub(crate) struct Binder {
    pub(crate) var: Sx,
    pub(crate) sort: Sx,
    mark: usize,
}

/// One count function: its symbol, the condition with `%k` for the bound
/// variable and `%p0`, `%p1`, ... for its arguments, and their sorts.
#[derive(Clone, Debug)]
pub(crate) struct CountFn {
    name: Sx,
    template: Sx,
    sorts: Vec<Sx>,
    key_sort: Sx,
}

/// A write the encoder knows: `named` is `base` with `key` set to `val`.
#[derive(Clone, Debug)]
pub(crate) struct KnownStore {
    named: Sx,
    base: Sx,
    key: Sx,
    sort: Sx,
}

/// The quantifier that finishes an operation over a collection.
pub(crate) enum Q {
    All,
    Any,
}

impl Enc<'_> {
    /// An encoder for proofs about collections of any size.
    pub fn new_unbounded(p: &Program) -> Enc<'_> {
        let mut e = Enc::new(p, 0);
        e.unbounded = true;
        e
    }

    /// An encoder that replays a path on states of a given size: each
    /// map state before has exactly `size` entries, with plain keys, and
    /// everything is encoded exactly, so an example is a real one.
    pub fn new_pinned(p: &Program, size: usize) -> Enc<'_> {
        let mut e = Enc::new_unbounded(p);
        e.pinned = Some(size);
        e
    }

    /// Counts made outside any quantifier, whose values in an example
    /// say how big a state it needs.
    pub fn ground_counts(&self) -> &[Sx] {
        &self.ground_counts
    }

    /// A map state with exactly `n` entries: copies of one value the
    /// solver picks, under plain keys `k0`, `k1`, ... (a text field equal
    /// to the first key follows each copy's key, so a rule like "the key
    /// is the id" can hold). A chain of writes over the empty map, each
    /// known to the count facts. Picking one value keeps the replay small;
    /// a state it can't express just isn't found.
    pub(crate) fn pin_map(&mut self, name: &str, term: &Sx, ty: &Ty, n: usize) {
        let (k, v) = match self.base(ty) {
            Ty::Map(k, v) => (*k, *v),
            _ => return,
        };
        let sort = self.sort(ty);
        let ks = self.sort(&k);
        let vs = self.sort(&v);
        let opt = Ty::Optional(Box::new(v.clone()));
        let none = self.none(&opt);
        let empty = Sx::L(vec![Sx::L(vec![a("as"), a("const"), sort.clone()]), none]);
        let m0 = self.named_const(&format!("{name}.0"), sort.clone());
        self.side(eq(m0.clone(), empty));
        self.empties.push((m0.clone(), sort.clone()));
        let template = self.named_const(&format!("{name}.value"), vs);
        let plain_keys = matches!(self.base(&k), Ty::Id | Ty::String | Ty::Int);
        let key_at = |i: usize, e: &mut Self| -> Sx {
            match e.base(&k) {
                Ty::Id | Ty::String => string(&format!("k{i}")),
                Ty::Int => int(i as i64),
                _ => e.named_const(&format!("{name}.key{i}"), ks.clone()),
            }
        };
        let first = key_at(0, self);
        let ctor = self.record_ctor(&v);
        let mut cur = m0;
        let mut entries = Vec::new();
        let mut keys = Vec::new();
        for i in 0..n {
            let key = key_at(i, self);
            keys.push(key.clone());
            let val = match (&ctor, i, plain_keys) {
                (Some((c, fields)), i, true) if i > 0 => {
                    let mut args = Vec::new();
                    for (f, ft) in fields.clone() {
                        let Some((x, _)) = self.select_field(&v, template.clone(), &f) else {
                            return;
                        };
                        let same_sort = matches!(
                            (self.base(&ft), self.base(&k)),
                            (Ty::Id | Ty::String, Ty::Id | Ty::String) | (Ty::Int, Ty::Int)
                        );
                        args.push(if same_sort {
                            ite(eq(x.clone(), first.clone()), key.clone(), x)
                        } else {
                            x
                        });
                    }
                    call(&sym(c), args)
                }
                _ => template.clone(),
            };
            let next = self.named_const(&format!("{name}.{}", i + 1), sort.clone());
            let stored = self.some(&opt, val.clone());
            self.side(eq(
                next.clone(),
                app("store", vec![cur.clone(), key.clone(), stored]),
            ));
            self.register_store(next.clone(), cur, key.clone(), sort.clone());
            entries.push(Entry {
                present: tru(),
                key,
                val: Some(val),
            });
            cur = next;
        }
        if keys.len() > 1 {
            self.side(app("distinct", keys));
        }
        self.side(eq(term.clone(), cur));
        self.enums.insert(term.clone(), entries);
    }

    /// A collection term's elements as one item over a bound variable:
    /// a list index, a set element or a map key.
    pub(crate) fn coll_of_term_unbounded(&mut self, ty: &Ty, x: Sx) -> Coll {
        match self.base(ty) {
            Ty::List(_) => {
                let b = self.open("i", a("Int"));
                let i = b.var.clone();
                let len = app("seq.len", vec![x.clone()]);
                Coll {
                    items: vec![Item {
                        guard: and(vec![
                            app("<=", vec![int(0), i.clone()]),
                            app("<", vec![i.clone(), len]),
                        ]),
                        key: None,
                        elem: app("seq.nth", vec![x.clone(), i]),
                    }],
                    ordered: Some(x),
                    is_set: false,
                    binder: Some(b),
                }
            }
            Ty::Set(t) => {
                let s = self.sort(&t);
                let b = self.open("e", s);
                let v = b.var.clone();
                Coll {
                    items: vec![Item {
                        guard: app("select", vec![x, v.clone()]),
                        key: None,
                        elem: v,
                    }],
                    ordered: None,
                    is_set: true,
                    binder: Some(b),
                }
            }
            Ty::Map(k, v) => {
                let s = self.sort(&k);
                let b = self.open("k", s);
                let kv = b.var.clone();
                let opt = Ty::Optional(v);
                let sel = app("select", vec![x, kv.clone()]);
                let guard = self.is_some(&opt, sel.clone());
                let elem = self.val(&opt, sel);
                Coll {
                    items: vec![Item {
                        guard,
                        key: Some(kv),
                        elem,
                    }],
                    ordered: None,
                    is_set: false,
                    binder: Some(b),
                }
            }
            _ => Coll {
                items: Vec::new(),
                ordered: None,
                is_set: false,
                binder: None,
            },
        }
    }

    /// The number of elements of a collection over a bound variable that
    /// meet `p` (one per item), closing its scope.
    pub(crate) fn count_coll(&mut self, c: &Coll, ps: Vec<Sx>, ty: &Ty) -> Sx {
        let Some(b) = c.binder.clone() else {
            return tru();
        };
        // a set built by `map` may hold one value twice
        let it = &c.items[0];
        let ok = !c.is_set || it.elem == b.var;
        let cond = and(vec![it.guard.clone(), and(ps)]);
        self.end(c);
        if !ok {
            return self.unknown(ty, "counting a set built by `map`");
        }
        self.count_where(&b.var, &b.sort, cond)
    }

    /// A collection over a bound variable as a term: a set or map as a
    /// lambda. Closes its scope.
    pub(crate) fn materialize_unbounded(&mut self, c: Coll, ty: &Ty) -> Sx {
        let Some(b) = c.binder.clone() else {
            return tru();
        };
        self.end(&c);
        let it = c.items[0].clone();
        match self.base(ty) {
            Ty::Set(t) if it.elem == b.var => {
                let _ = t;
                lambda(&b.var, &b.sort, it.guard)
            }
            Ty::Set(t) => {
                let s = self.sort(&t);
                let y = self.bound_var("y");
                let body = exists(&b.var, &b.sort, and(vec![it.guard, eq(it.elem, y.clone())]));
                lambda(&y, &s, body)
            }
            Ty::Map(_, v) if it.key.as_ref() == Some(&b.var) => {
                let opt = Ty::Optional(v);
                let s = self.some(&opt, it.elem);
                let n = self.none(&opt);
                lambda(&b.var, &b.sort, ite(it.guard, s, n))
            }
            _ => self.unknown(ty, "building this collection without a bound"),
        }
    }

    /// Whether a bound variable is in scope, so that a term may mention
    /// it.
    pub fn in_scope(&self) -> bool {
        !self.scopes.is_empty()
    }

    /// A fresh bound variable.
    pub fn bound_var(&mut self, hint: &str) -> Sx {
        self.fresh += 1;
        a(format!("{hint}!{}", self.fresh))
    }

    /// Open a scope for a bound variable: values made up inside it depend
    /// on the variable. Returns the mark to pass to `leave`.
    pub fn enter(&mut self, var: Sx, sort: Sx) -> usize {
        self.scopes.push((var, sort));
        self.asserts.len()
    }

    /// Close the innermost scope. Side facts made inside it that mention
    /// its variable can't stand outside the quantifier, so they are
    /// dropped (which only loses facts).
    pub fn leave(&mut self, mark: usize) {
        let Some((var, _)) = self.scopes.pop() else {
            return;
        };
        let before = self.asserts.len();
        let mut i = mark;
        while i < self.asserts.len() {
            if mentions(&self.asserts[i].1, &var) {
                self.asserts.remove(i);
            } else {
                i += 1;
            }
        }
        if self.asserts.len() != before {
            self.approx
                .insert("a fact about each element that can't be stated".into());
        }
    }

    pub(crate) fn open(&mut self, hint: &str, sort: Sx) -> Binder {
        let var = self.bound_var(hint);
        let mark = self.enter(var.clone(), sort.clone());
        Binder { var, sort, mark }
    }

    /// Finish an operation over a collection's elements: close the scope
    /// of its variable, if it has one.
    pub(crate) fn end(&mut self, c: &Coll) {
        if let Some(b) = &c.binder {
            self.leave(b.mark);
        }
    }

    /// `body` for every (or some) element, closing the collection's scope.
    pub(crate) fn wrap(&mut self, c: &Coll, q: Q, body: Sx) -> Sx {
        self.end(c);
        match &c.binder {
            None => body,
            Some(b) => match q {
                Q::All => forall(&b.var, &b.sort, body),
                Q::Any => exists(&b.var, &b.sort, body),
            },
        }
    }

    pub fn forall(&mut self, var: &Sx, sort: &Sx, body: Sx) -> Sx {
        forall(var, sort, body)
    }

    pub fn exists(&mut self, var: &Sx, sort: &Sx, body: Sx) -> Sx {
        exists(var, sort, body)
    }

    /// How many values of `var` meet `cond`, which must hold for only
    /// finitely many (a collection's membership is part of it).
    pub fn count_where(&mut self, var: &Sx, sort: &Sx, cond: Sx) -> Sx {
        if self.pinned.is_some() {
            // a replay counts only listed entries exactly
            self.approx
                .insert("a count over a collection the replay doesn't list".into());
        }
        let mut params: Vec<(Sx, Sx)> = Vec::new();
        let mut locals = vec![var.clone()];
        let Some(template) = self.abstract_term(&cond, var, &mut locals, &mut params) else {
            return self.unknown(&Ty::Int, "a count this version can't state");
        };
        let key = format!("{sort} {template}");
        let i = match self.count_keys.get(&key) {
            Some(&i) => i,
            None => {
                self.fresh += 1;
                let name = sym(&format!("count!{}", self.fresh));
                let sorts: Vec<Sx> = params.iter().map(|(_, s)| s.clone()).collect();
                self.funs.push(app(
                    "declare-fun",
                    vec![name.clone(), Sx::L(sorts.clone()), a("Int")],
                ));
                self.count_fns.push(CountFn {
                    name,
                    template,
                    sorts,
                    key_sort: sort.clone(),
                });
                self.count_keys.insert(key, self.count_fns.len() - 1);
                self.count_fns.len() - 1
            }
        };
        let args: Vec<Sx> = params.into_iter().map(|(x, _)| x).collect();
        let x = call(&self.count_fns[i].name, args);
        if self.scopes.is_empty() && !self.ground_counts.contains(&x) {
            self.ground_counts.push(x.clone());
        }
        x
    }

    /// Tell the encoder that `named` is `store(base, key, _)`, so that
    /// counts over it can be related to counts over `base`.
    pub fn register_store(&mut self, named: Sx, base: Sx, key: Sx, sort: Sx) {
        self.known_stores.push(KnownStore {
            named,
            base,
            key,
            sort,
        });
    }

    /// The facts about every count function used.
    pub(crate) fn count_lemmas(&mut self) {
        let fns = self.count_fns.clone();
        let stores = self.known_stores.clone();
        for cf in &fns {
            let vars: Vec<Sx> = (0..cf.sorts.len()).map(|j| a(format!("p!{j}"))).collect();
            let head = call(&cf.name, vars.clone());
            let binders: Vec<(Sx, Sx)> = vars.iter().cloned().zip(cf.sorts.clone()).collect();
            // never negative
            let fact = app(">=", vec![head.clone(), int(0)]);
            self.side(quantified(&binders, fact, vec![head.clone()]));
            let pointwise: Vec<usize> = (0..cf.sorts.len())
                .filter(|&j| {
                    is_array(&cf.sorts[j])
                        && mentions(&cf.template, &param(j))
                        && only_at_key(&cf.template, &param(j))
                })
                .collect();
            // an element that counts makes it at least 1
            if let Some(&j) = pointwise.first() {
                let k = a("k!w");
                let body = instantiate(&cf.template, &vars, &k);
                let mut bs = binders.clone();
                bs.push((k.clone(), cf.key_sort.clone()));
                let fact = implies(body, app(">=", vec![head.clone(), int(1)]));
                let sel = app("select", vec![vars[j].clone(), k]);
                self.side(quantified(&bs, fact, vec![head.clone(), sel]));
            }
            // nothing counts in an empty map
            for &j in &pointwise {
                for (empty, sort) in self.empties.clone() {
                    if sort != cf.sorts[j] {
                        continue;
                    }
                    let mut xs = vars.clone();
                    xs[j] = empty;
                    let c = call(&cf.name, xs);
                    let bs: Vec<(Sx, Sx)> = binders
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != j)
                        .map(|(_, b)| b.clone())
                        .collect();
                    self.side(quantified(&bs, eq(c.clone(), int(0)), vec![c]));
                }
            }
            // each write changes it by the one key written
            for &j in &pointwise {
                for st in stores.iter().filter(|s| s.sort == cf.sorts[j]) {
                    let mut xs = vars.clone();
                    xs[j] = st.named.clone();
                    let mut ys = vars.clone();
                    ys[j] = st.base.clone();
                    let in_x = instantiate(&cf.template, &xs, &st.key);
                    let in_y = instantiate(&cf.template, &ys, &st.key);
                    let cx = call(&cf.name, xs);
                    let cy = call(&cf.name, ys);
                    let fact = eq(
                        cx.clone(),
                        app(
                            "+",
                            vec![
                                app("-", vec![cy, ite(in_y, int(1), int(0))]),
                                ite(in_x, int(1), int(0)),
                            ],
                        ),
                    );
                    let bs: Vec<(Sx, Sx)> = binders
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| *i != j)
                        .map(|(_, b)| b.clone())
                        .collect();
                    self.side(quantified(&bs, fact, vec![cx]));
                }
            }
        }
    }

    /// The condition with the bound variable as `%k` and every maximal
    /// part without bound variables as a parameter `%pN`. `None` when a
    /// part that mentions an outer bound variable has no known sort.
    fn abstract_term(
        &self,
        x: &Sx,
        k: &Sx,
        locals: &mut Vec<Sx>,
        params: &mut Vec<(Sx, Sx)>,
    ) -> Option<Sx> {
        if !locals.iter().any(|l| mentions(x, l)) {
            if is_literal(x) {
                return Some(x.clone());
            }
            return match self.sort_of(x) {
                Some(s) => {
                    let i = match params.iter().position(|(p, _)| p == x) {
                        Some(i) => i,
                        None => {
                            params.push((x.clone(), s));
                            params.len() - 1
                        }
                    };
                    Some(param(i))
                }
                None if self.scopes.iter().any(|(v, _)| mentions(x, v)) => None,
                None => Some(x.clone()),
            };
        }
        match x {
            Sx::A(_) if x == k => Some(a("%k")),
            Sx::A(_) => Some(x.clone()),
            Sx::L(items) => {
                if let Some(Sx::A(h)) = items.first()
                    && matches!(h.as_str(), "forall" | "exists" | "lambda")
                    && items.len() == 3
                {
                    let Sx::L(bs) = &items[1] else { return None };
                    let n = locals.len();
                    for b in bs {
                        if let Sx::L(pair) = b
                            && let Some(v) = pair.first()
                        {
                            locals.push(v.clone());
                        }
                    }
                    let body = self.abstract_term(&items[2], k, locals, params);
                    locals.truncate(n);
                    return Some(Sx::L(vec![items[0].clone(), items[1].clone(), body?]));
                }
                let keep_head = match items.first() {
                    Some(Sx::A(_)) => true,
                    Some(Sx::L(h)) => matches!(h.first(), Some(Sx::A(s)) if s == "_" || s == "as"),
                    None => false,
                };
                let mut out = Vec::new();
                for (i, it) in items.iter().enumerate() {
                    if i == 0 && keep_head {
                        out.push(it.clone());
                    } else {
                        out.push(self.abstract_term(it, k, locals, params)?);
                    }
                }
                Some(Sx::L(out))
            }
        }
    }

    /// The sort of a term, from the declarations made so far.
    fn sort_of(&self, x: &Sx) -> Option<Sx> {
        match x {
            Sx::A(s) => {
                if s == "true" || s == "false" {
                    return Some(a("Bool"));
                }
                if s.starts_with('"') {
                    return Some(a("String"));
                }
                if s.chars().all(|c| c.is_ascii_digit()) {
                    return Some(a("Int"));
                }
                if s.chars().all(|c| c.is_ascii_digit() || c == '.') {
                    return Some(a("Real"));
                }
                if let Some((_, srt)) = self.scopes.iter().rev().find(|(v, _)| v == x) {
                    return Some(srt.clone());
                }
                for c in &self.consts {
                    if let Sx::L(d) = c
                        && d.len() == 3
                        && d[1] == *x
                    {
                        return Some(d[2].clone());
                    }
                }
                for d in &self.dts {
                    if d.ctors.iter().any(|(c, fs)| c == x && fs.is_empty()) {
                        return Some(d.name.clone());
                    }
                }
                None
            }
            Sx::L(items) => {
                let head = items.first()?;
                let arg = |i: usize| items.get(i);
                match head {
                    Sx::A(h) => match h.as_str() {
                        "select" => match self.sort_of(arg(1)?)? {
                            Sx::L(s) if s.len() == 3 => Some(s[2].clone()),
                            _ => None,
                        },
                        "store" | "seq.++" | "seq.extract" => self.sort_of(arg(1)?),
                        "ite" => self.sort_of(arg(2)?).or_else(|| self.sort_of(arg(3)?)),
                        "=" | "and" | "or" | "not" | "=>" | "<" | "<=" | ">" | ">="
                        | "distinct" | "is_int" | "str.in_re" | "str.prefixof" | "str.suffixof"
                        | "str.contains" | "seq.contains" | "str.<" | "str.<=" | "forall"
                        | "exists" => Some(a("Bool")),
                        "+" | "-" | "*" => self
                            .sort_of(arg(1)?)
                            .or_else(|| arg(2).and_then(|y| self.sort_of(y))),
                        "div" | "mod" | "abs" | "str.len" | "seq.len" | "to_int"
                        | "str.indexof" => Some(a("Int")),
                        "/" | "to_real" => Some(a("Real")),
                        "str.++" | "str.substr" | "str.at" => Some(a("String")),
                        "seq.nth" => match self.sort_of(arg(1)?)? {
                            Sx::L(s) if s.len() == 2 => Some(s[1].clone()),
                            _ => None,
                        },
                        "seq.unit" => Some(Sx::L(vec![a("Seq"), self.sort_of(arg(1)?)?])),
                        "as" => items.get(2).cloned(),
                        _ => {
                            for d in &self.dts {
                                for (c, fs) in &d.ctors {
                                    if c == head {
                                        return Some(d.name.clone());
                                    }
                                    if let Some((_, s)) = fs.iter().find(|(f, _)| f == head) {
                                        return Some(s.clone());
                                    }
                                }
                            }
                            for f in &self.funs {
                                if let Sx::L(d) = f
                                    && d.len() == 4
                                    && d[1] == *head
                                {
                                    return Some(d[3].clone());
                                }
                            }
                            None
                        }
                    },
                    Sx::L(h) => match h.first() {
                        Some(Sx::A(s)) if s == "_" => Some(a("Bool")),
                        Some(Sx::A(s)) if s == "as" => h.get(2).cloned(),
                        _ => None,
                    },
                }
            }
        }
    }
}

fn param(i: usize) -> Sx {
    a(format!("%p{i}"))
}

fn is_literal(x: &Sx) -> bool {
    match x {
        Sx::A(s) => {
            s == "true"
                || s == "false"
                || s.starts_with('"')
                || s.chars().all(|c| c.is_ascii_digit() || c == '.')
        }
        Sx::L(_) => false,
    }
}

fn is_array(sort: &Sx) -> bool {
    matches!(sort, Sx::L(s) if s.first() == Some(&a("Array")))
}

/// Whether a term mentions an atom.
pub(crate) fn mentions(x: &Sx, atom: &Sx) -> bool {
    match x {
        Sx::A(_) => x == atom,
        Sx::L(xs) => xs.iter().any(|y| mentions(y, atom)),
    }
}

/// Whether `p` appears in `x` only as `(select p %k)`.
fn only_at_key(x: &Sx, p: &Sx) -> bool {
    match x {
        Sx::A(_) => x != p,
        Sx::L(xs) => {
            if xs.len() == 3 && xs[0] == a("select") && xs[1] == *p && xs[2] == a("%k") {
                return true;
            }
            xs.iter().all(|y| only_at_key(y, p))
        }
    }
}

/// A template with its parameters and bound variable filled in.
fn instantiate(t: &Sx, args: &[Sx], k: &Sx) -> Sx {
    let mut map: HashMap<String, Sx> = HashMap::new();
    for (i, x) in args.iter().enumerate() {
        map.insert(format!("%p{i}"), x.clone());
    }
    map.insert("%k".into(), k.clone());
    subst(t, &map)
}

pub(crate) fn subst(x: &Sx, map: &HashMap<String, Sx>) -> Sx {
    match x {
        Sx::A(s) => map.get(s).cloned().unwrap_or_else(|| x.clone()),
        Sx::L(xs) => Sx::L(xs.iter().map(|y| subst(y, map)).collect()),
    }
}

fn lambda(var: &Sx, sort: &Sx, body: Sx) -> Sx {
    app(
        "lambda",
        vec![Sx::L(vec![Sx::L(vec![var.clone(), sort.clone()])]), body],
    )
}

fn forall(var: &Sx, sort: &Sx, body: Sx) -> Sx {
    if body == tru() {
        return body;
    }
    app(
        "forall",
        vec![Sx::L(vec![Sx::L(vec![var.clone(), sort.clone()])]), body],
    )
}

fn exists(var: &Sx, sort: &Sx, body: Sx) -> Sx {
    if body == fls() {
        return body;
    }
    app(
        "exists",
        vec![Sx::L(vec![Sx::L(vec![var.clone(), sort.clone()])]), body],
    )
}

/// `forall` with a trigger, or the fact itself when nothing is bound.
fn quantified(binders: &[(Sx, Sx)], body: Sx, pattern: Vec<Sx>) -> Sx {
    if binders.is_empty() {
        return body;
    }
    let bs: Vec<Sx> = binders
        .iter()
        .map(|(v, s)| Sx::L(vec![v.clone(), s.clone()]))
        .collect();
    app(
        "forall",
        vec![
            Sx::L(bs),
            app("!", vec![body, a(":pattern"), Sx::L(pattern)]),
        ],
    )
}
