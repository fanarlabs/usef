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
    /// Where the collection is read at the variable (`select m k`,
    /// `seq.nth s i`): what a fact about each element is matched on.
    access: Option<Sx>,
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

/// One `.find` over a list: its result, and what makes an index a match
/// and gives its element, over the bound variable `var`.
#[derive(Clone, Debug)]
pub(crate) struct FindRec {
    out: Sx,
    sort: Sx,
    var: Sx,
    hit: Sx,
    elem: Sx,
}

/// A write the encoder knows: `named` is `base` with `key` set to `val`.
#[derive(Clone, Debug)]
pub(crate) struct KnownStore {
    named: Sx,
    base: Sx,
    key: Sx,
    sort: Sx,
}

/// The most counts, or finds, the pairwise facts are stated for.
const MAX_PAIRED: usize = 8;

/// A set built from one source by `map` (and `filter`): its function,
/// the function that names the source element a member came from, the
/// sort of a source element, and the member an element gives (with
/// `%p` holes for the set's arguments and `%b0` for the element).
#[derive(Clone, Debug)]
pub(crate) struct SetRec {
    name: Sx,
    from: Sx,
    source: Sx,
    elem: Sx,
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
                let mut b = self.open("i", a("Int"));
                let i = b.var.clone();
                b.access = Some(app("seq.nth", vec![x.clone(), i.clone()]));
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
                    more: Vec::new(),
                }
            }
            Ty::Set(t) => {
                let s = self.sort(&t);
                let mut b = self.open("e", s);
                let v = b.var.clone();
                b.access = Some(app("select", vec![x.clone(), v.clone()]));
                Coll {
                    items: vec![Item {
                        guard: app("select", vec![x, v.clone()]),
                        key: None,
                        elem: v,
                    }],
                    ordered: None,
                    is_set: true,
                    binder: Some(b),
                    more: Vec::new(),
                }
            }
            Ty::Map(k, v) => {
                let s = self.sort(&k);
                let mut b = self.open("k", s);
                let kv = b.var.clone();
                let opt = Ty::Optional(v);
                let sel = app("select", vec![x, kv.clone()]);
                b.access = Some(sel.clone());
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

    /// The number of elements of a collection over a bound variable that
    /// meet `p` (one per item), closing its scope.
    pub(crate) fn count_coll(&mut self, c: &Coll, ps: Vec<Sx>, ty: &Ty) -> Sx {
        let Some(b) = c.binder.clone() else {
            return tru();
        };
        if !c.single() {
            self.end(c);
            return self.unknown(ty, "counting what `.flatMap` built, without a bound");
        }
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

    /// The list a collection over a list index ranges over: the `s` of
    /// its `i < seq.len s`, when it has one.
    fn list_of(c: &Coll) -> Option<Sx> {
        fn find(x: &Sx, i: &Sx) -> Option<Sx> {
            let Sx::L(xs) = x else { return None };
            if xs.len() == 3
                && xs[0] == a("<")
                && xs[1] == *i
                && let Sx::L(l) = &xs[2]
                && l.len() == 2
                && l[0] == a("seq.len")
            {
                return Some(l[1].clone());
            }
            xs.iter().find_map(|y| find(y, i))
        }
        let b = c.binder.as_ref()?;
        if b.sort != a("Int") {
            return None;
        }
        find(&c.items[0].guard, &b.var)
    }

    /// `term` (zero where an element doesn't count) summed over a list's
    /// indices, closing the collection's scope. Each term shape gets one
    /// recursive function `sum!n(params, j)`: the sum over the indices
    /// below `j`, so the sum is `sum!n(params, len)`. The solver unfolds
    /// it as far as a proof needs, which states it for lists of any
    /// length.
    pub(crate) fn sum_list(&mut self, c: &Coll, term: Sx, zero: Sx, ty: &Ty) -> Sx {
        let b = c.binder.clone().expect("a bound variable");
        let list = Self::list_of(c);
        self.end(c);
        let Some(list) = list else {
            return self.unknown(ty, "a sum over a set or a map without a bound");
        };
        let mut params: Vec<(Sx, Sx)> = Vec::new();
        let mut locals = vec![b.var.clone()];
        let Some(template) = self.abstract_term(&term, &b.var, &mut locals, &mut params) else {
            return self.unknown(ty, "a sum this version can't state");
        };
        let ret = self.sort(ty);
        let key = format!("{ret} {template}");
        let name = match self.sum_keys.get(&key) {
            Some(n) => n.clone(),
            None => {
                self.fresh += 1;
                let name = sym(&format!("sum!{}", self.fresh));
                let vars: Vec<Sx> = (0..params.len()).map(|j| a(format!("p!{j}"))).collect();
                let j = a("j!");
                let mut decl: Vec<Sx> = vars
                    .iter()
                    .zip(params.iter())
                    .map(|(v, (_, s))| Sx::L(vec![v.clone(), s.clone()]))
                    .collect();
                decl.push(Sx::L(vec![j.clone(), a("Int")]));
                let prev = app("-", vec![j.clone(), int(1)]);
                let mut args = vars.clone();
                args.push(prev.clone());
                let body = ite(
                    app("<=", vec![j.clone(), int(0)]),
                    zero.clone(),
                    app(
                        "+",
                        vec![call(&name, args), instantiate(&template, &vars, &prev)],
                    ),
                );
                self.funs.push(Sx::L(vec![
                    a("define-fun-rec"),
                    name.clone(),
                    Sx::L(decl),
                    ret,
                    body,
                ]));
                self.sum_keys.insert(key, name.clone());
                name
            }
        };
        let mut args: Vec<Sx> = params.into_iter().map(|(x, _)| x).collect();
        args.push(app("seq.len", vec![list]));
        call(&name, args)
    }

    /// The first element of a list that meets `p`, closing the
    /// collection's scope: a new value with the first matching index.
    pub(crate) fn find_list(&mut self, c: &Coll, p: Sx, ty: &Ty) -> Sx {
        let b = c.binder.clone().expect("a bound variable");
        let it = c.items[0].clone();
        self.end(c);
        if b.sort != a("Int") || !self.scopes.is_empty() {
            return self.unknown(ty, "`.find` over a set or a map without a bound");
        }
        let hit = and(vec![it.guard.clone(), p.clone()]);
        let at = |x: &Sx, k: &Sx| {
            let mut m = HashMap::new();
            if let Sx::A(v) = &b.var {
                m.insert(v.clone(), k.clone());
            }
            subst(x, &m)
        };
        let n = self.fresh_const("found", a("Int"));
        let sort = self.sort(ty);
        let out = self.fresh_const("find", sort);
        let any = exists(&b.var, &b.sort, hit.clone());
        let none = self.none(ty);
        let first = and(vec![
            at(&hit, &n),
            forall(
                &b.var,
                &b.sort,
                implies(
                    and(vec![
                        app("<=", vec![int(0), b.var.clone()]),
                        app("<", vec![b.var.clone(), n.clone()]),
                    ]),
                    not(hit.clone()),
                ),
            ),
            eq(out.clone(), self.some(ty, at(&it.elem, &n))),
        ]);
        self.side(ite(any, first, eq(out.clone(), none)));
        self.register_find(out.clone(), ty, &b.var, hit, it.elem.clone());
        out
    }

    /// Tell the encoder that `out` is the first element of a list to
    /// match: `hit` says whether the index `var` is in the list and
    /// matches, and `elem` is the element there. Two finds whose matches
    /// agree are then known to agree (see `find_lemmas`).
    pub fn register_find(&mut self, out: Sx, ty: &Ty, var: &Sx, hit: Sx, elem: Sx) {
        if !self.unbounded || !self.scopes.is_empty() {
            return;
        }
        let sort = self.sort(ty);
        self.finds.push(FindRec {
            out,
            sort,
            var: var.clone(),
            hit,
            elem,
        });
    }

    /// Two counts, one never more than the other when everything it
    /// counts is counted by the other too (`SUBSET` in `BUILTIN.md`,
    /// where it is proven by induction). For each ordered pair of counts
    /// written outside any quantifier, over keys of one sort:
    ///
    /// ```text
    /// count_a <= count_b, or some key d counts in a and not in b
    /// ```
    ///
    /// with `d` a new constant, so the solver has only to look at one
    /// key. Both ways round give "the same things counted, the same
    /// count".
    pub(crate) fn subset_lemmas(&mut self) {
        let fns = self.count_fns.clone();
        let ground: Vec<(usize, Vec<Sx>, Sx)> = self
            .ground_counts
            .iter()
            .filter_map(|x| {
                let Sx::L(parts) = x else { return None };
                let i = fns.iter().position(|cf| Some(&cf.name) == parts.first())?;
                Some((i, parts[1..].to_vec(), x.clone()))
            })
            .collect();
        // every pair is one clause; past a few counts the pairs are
        // noise, and leaving them out only loses facts
        if ground.len() > MAX_PAIRED {
            return;
        }
        for (i, args_a, a_count) in &ground {
            for (j, args_b, b_count) in &ground {
                if a_count == b_count || fns[*i].key_sort != fns[*j].key_sort {
                    continue;
                }
                let d = self.fresh_const("differs", fns[*i].key_sort.clone());
                let in_a = instantiate(&fns[*i].template, args_a, &d);
                let in_b = instantiate(&fns[*j].template, args_b, &d);
                self.side(or(vec![
                    app("<=", vec![a_count.clone(), b_count.clone()]),
                    and(vec![in_a, not(in_b)]),
                ]));
            }
        }
    }

    /// Two finds give the same answer when the same indices match and
    /// the element at a match is the same (`FIRST` in `BUILTIN.md`, where
    /// it is proven by induction). For each pair of finds over lists:
    ///
    /// ```text
    /// find_a = find_b, or some index d matches in one only,
    /// or matches with different elements
    /// ```
    ///
    /// with `d` a new constant.
    pub(crate) fn find_lemmas(&mut self) {
        let finds = self.finds.clone();
        if finds.len() > MAX_PAIRED {
            return;
        }
        for (i, fa) in finds.iter().enumerate() {
            for fb in &finds[i + 1..] {
                if fa.sort != fb.sort {
                    continue;
                }
                let d = self.fresh_const("differs", a("Int"));
                let at = |x: &Sx, var: &Sx| {
                    let mut m = HashMap::new();
                    if let Sx::A(v) = var {
                        m.insert(v.clone(), d.clone());
                    }
                    subst(x, &m)
                };
                let (hit_a, hit_b) = (at(&fa.hit, &fa.var), at(&fb.hit, &fb.var));
                let (elem_a, elem_b) = (at(&fa.elem, &fa.var), at(&fb.elem, &fb.var));
                self.side(or(vec![
                    eq(fa.out.clone(), fb.out.clone()),
                    app("xor", vec![hit_a.clone(), hit_b]),
                    and(vec![hit_a, not(eq(elem_a, elem_b))]),
                ]));
            }
        }
    }

    /// Whether a list's elements differ pairwise, closing its scope.
    pub(crate) fn distinct_list(&mut self, c: &Coll, ty: &Ty) -> Sx {
        let b = c.binder.clone().expect("a bound variable");
        if !c.single() {
            self.end(c);
            return self.unknown(
                ty,
                "`.isDistinct` of what `.flatMap` built, without a bound",
            );
        }
        let it = c.items[0].clone();
        self.end(c);
        if b.sort != a("Int") {
            return self.unknown(ty, "`.isDistinct` over a map without a bound");
        }
        let j = self.bound_var("j");
        let at = |x: &Sx| {
            let mut m = HashMap::new();
            if let Sx::A(v) = &b.var {
                m.insert(v.clone(), j.clone());
            }
            subst(x, &m)
        };
        let body = implies(
            and(vec![
                it.guard.clone(),
                at(&it.guard),
                app("<", vec![b.var.clone(), j.clone()]),
            ]),
            not(eq(it.elem.clone(), at(&it.elem))),
        );
        app(
            "forall",
            vec![
                Sx::L(vec![
                    Sx::L(vec![b.var.clone(), a("Int")]),
                    Sx::L(vec![j.clone(), a("Int")]),
                ]),
                body,
            ],
        )
    }

    /// A list sorted by a key, closing the collection's scope: a new list
    /// as long as the source, holding only its elements and each of them,
    /// in order of the key. (That two equal elements appear as often in
    /// both is not stated, which only loses facts.)
    pub(crate) fn sorted_list(
        &mut self,
        c: Coll,
        key: &hir::Expr,
        coll_ty: &Ty,
        ty: &Ty,
        env: &Env,
    ) -> Sx {
        let b = c.binder.clone().expect("a bound variable");
        if !c.single() {
            self.end(&c);
            return self.unknown(ty, "`.sortedBy` of what `.flatMap` built, without a bound");
        }
        let it = c.items[0].clone();
        let list = Self::list_of(&c);
        self.end(&c);
        let range = |i: &Sx, s: &Sx| {
            and(vec![
                app("<=", vec![int(0), i.clone()]),
                app("<", vec![i.clone(), app("seq.len", vec![s.clone()])]),
            ])
        };
        let plain = list.as_ref().is_some_and(|s| it.guard == range(&b.var, s));
        let (Some(src), true, true) = (list, plain, self.scopes.is_empty()) else {
            return self.unknown(ty, "`.sortedBy` of a filtered list without a bound");
        };
        let shape = self.apply(
            key,
            &Item {
                guard: tru(),
                key: None,
                elem: a("%e"),
            },
            coll_ty,
            env,
        );
        let cache = format!("{src} {shape}");
        if let Some(r) = self.sorted_keys.get(&cache) {
            return r.clone();
        }
        let sort = self.sort(ty);
        let r = self.fresh_const("sorted", sort);
        self.sorted_keys.insert(cache, r.clone());
        self.side(eq(
            app("seq.len", vec![r.clone()]),
            app("seq.len", vec![src.clone()]),
        ));
        let (i, j) = (self.bound_var("i"), self.bound_var("j"));
        let nth = |s: &Sx, k: &Sx| app("seq.nth", vec![s.clone(), k.clone()]);
        // each element comes from the source, and each source element is
        // somewhere: through index maps, so no `exists` is needed
        self.fresh += 1;
        let (from, to) = (
            sym(&format!("from!{}", self.fresh)),
            sym(&format!("to!{}", self.fresh)),
        );
        for f in [&from, &to] {
            self.funs.push(app(
                "declare-fun",
                vec![f.clone(), Sx::L(vec![a("Int")]), a("Int")],
            ));
        }
        let fi = call(&from, vec![i.clone()]);
        self.side(quantified(
            &[(i.clone(), a("Int"))],
            implies(
                range(&i, &r),
                and(vec![range(&fi, &src), eq(nth(&r, &i), nth(&src, &fi))]),
            ),
            vec![nth(&r, &i)],
        ));
        let tj = call(&to, vec![j.clone()]);
        self.side(quantified(
            &[(j.clone(), a("Int"))],
            implies(
                range(&j, &src),
                and(vec![range(&tj, &r), eq(nth(&r, &tj), nth(&src, &j))]),
            ),
            vec![nth(&src, &j)],
        ));
        // in order: a key is at most every later one's
        let mark = self.enter(i.clone(), a("Int"));
        let mark_j = self.enter(j.clone(), a("Int"));
        let item = |k: Sx| Item {
            guard: tru(),
            key: None,
            elem: nth(&r, &k),
        };
        let ki = self.apply(key, &item(i.clone()), coll_ty, env);
        let kj = self.apply(key, &item(j.clone()), coll_ty, env);
        self.leave(mark_j);
        self.leave(mark);
        let kty = match &key.kind {
            ExprKind::Lambda { body, .. } => self.ty_of(body, env),
            _ => Ty::Error,
        };
        let le = if matches!(self.base(&kty), Ty::String | Ty::Id) {
            app("str.<=", vec![ki, kj])
        } else {
            app("<=", vec![ki, kj])
        };
        let pair = and(vec![
            app("<=", vec![int(0), i.clone()]),
            app("<", vec![i.clone(), j.clone()]),
            app("<", vec![j.clone(), app("seq.len", vec![r.clone()])]),
        ]);
        self.side(app(
            "forall",
            vec![
                Sx::L(vec![
                    Sx::L(vec![i.clone(), a("Int")]),
                    Sx::L(vec![j.clone(), a("Int")]),
                ]),
                implies(pair, le),
            ],
        ));
        r
    }

    /// A collection over a bound variable as a term: a set or map as a
    /// lambda. Closes its scope.
    pub(crate) fn materialize_unbounded(&mut self, c: Coll, ty: &Ty) -> Sx {
        let Some(b) = c.binder.clone() else {
            return tru();
        };
        self.end(&c);
        if let Ty::Set(t) = self.base(ty)
            && (!c.single() || c.items[0].elem != b.var)
        {
            let s = self.sort(&t);
            if let Some(x) = self.built_set(&c, &s) {
                return x;
            }
        }
        if let Ty::List(t) = self.base(ty)
            && c.single()
        {
            let s = self.sort(&t);
            if let Some(x) = self.built_list(&c, &s) {
                return x;
            }
        }
        if !c.single() {
            // a set: every value some item gives, for some values of the
            // bound variables
            let Ty::Set(t) = self.base(ty) else {
                return self.unknown(ty, "building this collection without a bound");
            };
            let s = self.sort(&t);
            let y = self.bound_var("y");
            let mut body = or(c
                .items
                .iter()
                .map(|it| and(vec![it.guard.clone(), eq(it.elem.clone(), y.clone())]))
                .collect());
            for v in c.more.iter().rev().chain(std::iter::once(&b)) {
                body = exists(&v.var, &v.sort, body);
            }
            return lambda(&y, &s, body);
        }
        let it = c.items[0].clone();
        match self.base(ty) {
            Ty::Set(t) if it.elem == b.var => {
                let _ = t;
                match self.picked_set(&b, &it.guard) {
                    Some(x) => x,
                    None => lambda(&b.var, &b.sort, it.guard),
                }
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

    /// The elements of a sort that pass a test (`m.keys.filter { .. }`),
    /// as a function of everything the test reads: `set!n(m, ..)`. An
    /// element is in it exactly when it passes. Two sets picked the same
    /// way are one function, so they are equal when what they read is,
    /// and comparing two of them is a comparison of two names (written as
    /// two tests, the solver has to compare the tests themselves).
    ///
    /// `None` when a part of the test can't be made an argument.
    fn picked_set(&mut self, b: &Binder, guard: &Sx) -> Option<Sx> {
        let Sx::A(v) = &b.var else { return None };
        let hole = a("%b0");
        let holes: HashMap<String, Sx> = [(v.clone(), hole.clone())].into();
        let mut locals = vec![hole];
        let mut params: Vec<(Sx, Sx)> = Vec::new();
        let g = self.abstract_term(&subst(guard, &holes), &a("%none"), &mut locals, &mut params)?;
        let args: Vec<Sx> = params.iter().map(|(x, _)| x.clone()).collect();
        let key = format!("picked {} {g}", b.sort);
        if let Some(name) = self.set_keys.get(&key) {
            return Some(call(name, args));
        }
        self.fresh += 1;
        let name = sym(&format!("set!{}", self.fresh));
        let sorts: Vec<Sx> = params.iter().map(|(_, s)| s.clone()).collect();
        self.funs.push(app(
            "declare-fun",
            vec![
                name.clone(),
                Sx::L(sorts.clone()),
                app("Array", vec![b.sort.clone(), a("Bool")]),
            ],
        ));
        let vars: Vec<Sx> = (0..sorts.len()).map(|j| a(format!("p!{j}"))).collect();
        let k = a("k!p");
        let mut m: HashMap<String, Sx> = HashMap::new();
        for (j, v) in vars.iter().enumerate() {
            m.insert(format!("%p{j}"), v.clone());
        }
        m.insert("%b0".into(), k.clone());
        let mut all: Vec<(Sx, Sx)> = vars.iter().cloned().zip(sorts).collect();
        all.push((k.clone(), b.sort.clone()));
        let member = app("select", vec![call(&name, vars), k]);
        self.set_facts.push(quantified(
            &all,
            app("=", vec![member.clone(), subst(&g, &m)]),
            vec![member],
        ));
        self.set_keys.insert(key, name.clone());
        Some(call(&name, args))
    }

    /// A list built from a list by `filter` and `map`, in the list's own
    /// order: a fold over it that appends each element that passes, as
    /// the solver's own `seq.foldl`. `None` when it is built from
    /// anything else, or reads the position.
    fn built_list(&mut self, c: &Coll, elem_sort: &Sx) -> Option<Sx> {
        let b = c.binder.as_ref()?;
        let it = &c.items[0];
        let Some(Sx::L(access)) = &b.access else {
            return None;
        };
        if access.len() != 3 || access[0] != a("seq.nth") || access[2] != b.var {
            return None;
        }
        let list = access[1].clone();
        let Sx::L(list_sort) = self.sort_of(&list)? else {
            return None;
        };
        let source_sort = list_sort.get(1)?.clone();
        // being in the list is what the fold ranges over
        let low = app("<=", vec![int(0), b.var.clone()]);
        let high = app("<", vec![b.var.clone(), app("seq.len", vec![list.clone()])]);
        let e = self.bound_var("e");
        let acc = self.bound_var("acc");
        let at = Sx::L(access.clone());
        let pass = replace(&replace(&it.guard, &low, &tru()), &high, &tru());
        let pass = replace(&pass, &at, &e);
        let value = replace(&it.elem, &at, &e);
        if mentions(&pass, &b.var) || mentions(&value, &b.var) {
            return None;
        }
        let out_sort = app("Seq", vec![elem_sort.clone()]);
        let step = app(
            "lambda",
            vec![
                Sx::L(vec![
                    Sx::L(vec![acc.clone(), out_sort.clone()]),
                    Sx::L(vec![e.clone(), source_sort.clone()]),
                ]),
                ite(
                    pass.clone(),
                    app(
                        "seq.++",
                        vec![acc.clone(), app("seq.unit", vec![value.clone()])],
                    ),
                    acc,
                ),
            ],
        );
        let empty = Sx::L(vec![a("as"), a("seq.empty"), out_sort.clone()]);
        let plain = app("seq.foldl", vec![step, empty.clone(), list.clone()]);
        // the same list as a named function of what it reads, so that
        // what follows from the fold can be said once for every argument
        let Sx::A(e_name) = &e else {
            return Some(plain);
        };
        let hole = a("%b0");
        let holes: HashMap<String, Sx> = [(e_name.clone(), hole.clone())].into();
        let mut locals = vec![hole.clone()];
        let mut params: Vec<(Sx, Sx)> = Vec::new();
        let nothing = a("%none");
        let (Some(g), Some(v)) = (
            self.abstract_term(&subst(&pass, &holes), &nothing, &mut locals, &mut params),
            self.abstract_term(&subst(&value, &holes), &nothing, &mut locals, &mut params),
        ) else {
            return Some(plain);
        };
        let mut args: Vec<Sx> = params.iter().map(|(x, _)| x.clone()).collect();
        args.push(list);
        let key = format!("list {out_sort} {source_sort} {g} {v}");
        if let Some(name) = self.set_keys.get(&key) {
            return Some(call(name, args));
        }
        self.fresh += 1;
        let name = sym(&format!("list!{}", self.fresh));
        let mut sorts: Vec<Sx> = params.iter().map(|(_, s)| s.clone()).collect();
        let vars: Vec<Sx> = (0..sorts.len()).map(|j| a(format!("p!{j}"))).collect();
        let src = a("l!");
        let src_sort = app("Seq", vec![source_sort.clone()]);
        sorts.push(src_sort.clone());
        self.funs.push(app(
            "declare-fun",
            vec![name.clone(), Sx::L(sorts.clone()), out_sort.clone()],
        ));
        let mut all: Vec<(Sx, Sx)> = vars.iter().cloned().zip(sorts.clone()).collect();
        all.push((src.clone(), src_sort));
        let mut fargs = vars.clone();
        fargs.push(src.clone());
        let built = call(&name, fargs);
        let fill = |t: &Sx, at: &Sx| -> Sx {
            let mut m: HashMap<String, Sx> = HashMap::new();
            for (j, v) in vars.iter().enumerate() {
                m.insert(format!("%p{j}"), v.clone());
            }
            m.insert("%b0".into(), at.clone());
            subst(t, &m)
        };
        // what it is for a list of each short length, element by element.
        // (The fold itself is left out: the solver unrolls it poorly, and
        // with it in sight it loses the proofs these facts give. So of a
        // longer list's filter nothing is known, which can only cost a
        // proof, never make a wrong one.)
        for n in 0..=self.list_bound {
            let parts: Vec<Sx> = (0..n)
                .map(|i| {
                    let at = app("seq.nth", vec![src.clone(), int(i as i64)]);
                    ite(
                        fill(&g, &at),
                        app("seq.unit", vec![fill(&v, &at)]),
                        empty.clone(),
                    )
                })
                .collect();
            let whole = match parts.len() {
                0 => empty.clone(),
                1 => parts[0].clone(),
                _ => app("seq.++", parts),
            };
            self.set_facts.push(quantified(
                &all,
                implies(
                    app("=", vec![app("seq.len", vec![src.clone()]), int(n as i64)]),
                    app("=", vec![built.clone(), whole]),
                ),
                vec![built.clone()],
            ));
        }
        self.set_keys.insert(key, name.clone());
        Some(call(&name, args))
    }

    /// A set built from other collections (`m.map { .. }.toSet`), as a
    /// function of everything it reads: `set!n(m, ..)`. Two sets built the
    /// same way are one function, so they are equal when what they read
    /// is. What is known of it is stated once, for every argument:
    ///
    /// - each element of the source that passes puts its value in the set
    ///   (matched where the source is read at that element);
    /// - each value in the set comes from some element, which a function
    ///   of the value names (`from!n`), so nothing has to be searched for.
    ///
    /// `None` when a part of it can't be made an argument.
    fn built_set(&mut self, c: &Coll, elem_sort: &Sx) -> Option<Sx> {
        let binders: Vec<&Binder> = c.binder.iter().chain(&c.more).collect();
        let holes: HashMap<String, Sx> = binders
            .iter()
            .enumerate()
            .filter_map(|(j, b)| match &b.var {
                Sx::A(v) => Some((v.clone(), a(format!("%b{j}")))),
                _ => None,
            })
            .collect();
        let mut locals: Vec<Sx> = (0..binders.len()).map(|j| a(format!("%b{j}"))).collect();
        let mut params: Vec<(Sx, Sx)> = Vec::new();
        let nothing = a("%none");
        let mut items = Vec::new();
        for it in &c.items {
            let g = self.abstract_term(
                &subst(&it.guard, &holes),
                &nothing,
                &mut locals,
                &mut params,
            )?;
            let e =
                self.abstract_term(&subst(&it.elem, &holes), &nothing, &mut locals, &mut params)?;
            items.push((g, e));
        }
        let mut accesses = Vec::new();
        for b in &binders {
            if let Some(x) = &b.access {
                accesses.push(self.abstract_term(
                    &subst(x, &holes),
                    &nothing,
                    &mut locals,
                    &mut params,
                )?);
            }
        }
        let bsorts: Vec<Sx> = binders.iter().map(|b| b.sort.clone()).collect();
        let key = format!("{elem_sort} {bsorts:?} {items:?}");
        let args: Vec<Sx> = params.iter().map(|(x, _)| x.clone()).collect();
        if let Some(name) = self.set_keys.get(&key) {
            return Some(call(name, args));
        }
        self.fresh += 1;
        let n = self.fresh;
        let name = sym(&format!("set!{n}"));
        let sorts: Vec<Sx> = params.iter().map(|(_, s)| s.clone()).collect();
        let set_sort = app("Array", vec![elem_sort.clone(), a("Bool")]);
        self.funs.push(app(
            "declare-fun",
            vec![name.clone(), Sx::L(sorts.clone()), set_sort],
        ));
        let vars: Vec<Sx> = (0..sorts.len()).map(|j| a(format!("p!{j}"))).collect();
        let pbinders: Vec<(Sx, Sx)> = vars.iter().cloned().zip(sorts.clone()).collect();
        let set = call(&name, vars.clone());
        let fill = |t: &Sx, at: &[Sx]| -> Sx {
            let mut m: HashMap<String, Sx> = HashMap::new();
            for (j, v) in vars.iter().enumerate() {
                m.insert(format!("%p{j}"), v.clone());
            }
            for (j, x) in at.iter().enumerate() {
                m.insert(format!("%b{j}"), x.clone());
            }
            subst(t, &m)
        };
        // each element that passes is in the set
        let bvars: Vec<Sx> = (0..binders.len()).map(|j| a(format!("b!{j}"))).collect();
        let mut all = pbinders.clone();
        all.extend(bvars.iter().cloned().zip(bsorts.clone()));
        for (g, e) in &items {
            let fact = implies(
                fill(g, &bvars),
                app("select", vec![set.clone(), fill(e, &bvars)]),
            );
            let mut pattern: Vec<Sx> = accesses.iter().map(|x| fill(x, &bvars)).collect();
            if pattern.is_empty() || !bvars.iter().all(|v| pattern.iter().any(|t| mentions(t, v))) {
                pattern = vec![app("select", vec![set.clone(), fill(e, &bvars)])];
            } else if !vars.iter().all(|v| pattern.iter().any(|t| mentions(t, v))) {
                pattern.push(set.clone());
            }
            self.set_facts.push(quantified(&all, fact, pattern));
        }
        // each value in the set comes from an element
        let y = a("y!");
        let mut wsorts = sorts.clone();
        wsorts.push(elem_sort.clone());
        let mut wargs = vars.clone();
        wargs.push(y.clone());
        let mut from = Vec::new();
        for (j, s) in bsorts.iter().enumerate() {
            let w = sym(&format!("from!{n}.{j}"));
            self.funs.push(app(
                "declare-fun",
                vec![w.clone(), Sx::L(wsorts.clone()), s.clone()],
            ));
            from.push(call(&w, wargs.clone()));
        }
        let member = app("select", vec![set, y.clone()]);
        let comes = or(items
            .iter()
            .map(|(g, e)| and(vec![fill(g, &from), eq(fill(e, &from), y.clone())]))
            .collect());
        let mut all = pbinders;
        all.push((y, elem_sort.clone()));
        self.set_facts.push(quantified(
            &all,
            implies(member.clone(), comes),
            vec![member],
        ));
        if let ([sort], [(_, e)]) = (bsorts.as_slice(), items.as_slice()) {
            self.set_recs.push(SetRec {
                name: name.clone(),
                from: sym(&format!("from!{n}.0")),
                source: sort.clone(),
                elem: e.clone(),
            });
        }
        self.set_keys.insert(key, name.clone());
        Some(call(&name, args))
    }

    /// Two counts over keys of different sorts, one never more than the
    /// other when its keys can be sent to the other's keys with no two
    /// sent to the same one (`INJ` in `BUILTIN.md`, where it is proven by
    /// induction). The way to send them comes from a fact that says two
    /// built sets are equal, `setA(..) == setB(..)`: an element of A's
    /// source gives a member, and that member names the element of B's
    /// source it came from. For each such fact and each pair of counts
    /// written outside any quantifier, over the two sources' sorts:
    ///
    /// ```text
    /// count_a <= count_b, or d1 counts in a and where it is sent doesn't
    /// count in b, or d1 and d2 both count in a, differ, and are sent to
    /// the same key
    /// ```
    ///
    /// with `d1` and `d2` new constants. Both ways round give "as many".
    pub(crate) fn inj_lemmas(&mut self) {
        let fns = self.count_fns.clone();
        let recs = self.set_recs.clone();
        let ground: Vec<(usize, Vec<Sx>, Sx)> = self
            .ground_counts
            .iter()
            .filter_map(|x| {
                let Sx::L(parts) = x else { return None };
                let i = fns.iter().position(|cf| Some(&cf.name) == parts.first())?;
                Some((i, parts[1..].to_vec(), x.clone()))
            })
            .collect();
        if ground.len() > MAX_PAIRED || recs.is_empty() {
            return;
        }
        // the facts that say two built sets are equal
        fn equalities(x: &Sx, out: &mut Vec<(Sx, Sx)>) {
            let Sx::L(parts) = x else { return };
            match parts.first() {
                Some(h) if *h == a("and") => {
                    for p in &parts[1..] {
                        equalities(p, out);
                    }
                }
                Some(h) if *h == a("=") && parts.len() == 3 => {
                    out.push((parts[1].clone(), parts[2].clone()));
                }
                _ => {}
            }
        }
        let mut eqs = Vec::new();
        for (_, x) in &self.asserts {
            equalities(x, &mut eqs);
        }
        let built = |x: &Sx| -> Option<(SetRec, Vec<Sx>)> {
            let Sx::L(parts) = x else { return None };
            let r = recs.iter().find(|r| Some(&r.name) == parts.first())?;
            Some((r.clone(), parts[1..].to_vec()))
        };
        let mut links = Vec::new();
        for (l, r) in &eqs {
            if let (Some(x), Some(y)) = (built(l), built(r)) {
                links.push((x.clone(), y.clone()));
                links.push((y, x));
            }
        }
        links.dedup_by(|x, y| format!("{x:?}") == format!("{y:?}"));
        let mut stated = 0;
        for ((ra, args_a), (rb, args_b)) in &links {
            if ra.source == rb.source {
                continue;
            }
            // where an element of A's source is sent
            let send = |x: &Sx| -> Sx {
                let mut m: HashMap<String, Sx> = HashMap::new();
                for (j, v) in args_a.iter().enumerate() {
                    m.insert(format!("%p{j}"), v.clone());
                }
                m.insert("%b0".into(), x.clone());
                let mut args = args_b.clone();
                args.push(subst(&ra.elem, &m));
                call(&rb.from, args)
            };
            for (i, at_a, a_count) in &ground {
                if fns[*i].key_sort != ra.source {
                    continue;
                }
                for (j, at_b, b_count) in &ground {
                    if fns[*j].key_sort != rb.source {
                        continue;
                    }
                    // the fact that links the two sets is about two
                    // maps at one moment. A count that takes a map of
                    // either's kind must take that very map (one over
                    // another map, or the same map at another moment,
                    // learns nothing from sending keys across), and one
                    // of the two counts must
                    let takes = |at: &[Sx], args: &[Sx]| -> Option<bool> {
                        let m = args.first()?;
                        let sort = self.sort_of(m)?;
                        let same: Vec<&Sx> = at
                            .iter()
                            .filter(|x| self.sort_of(x).as_ref() == Some(&sort))
                            .collect();
                        if same.is_empty() {
                            None
                        } else {
                            Some(same.iter().all(|x| *x == m))
                        }
                    };
                    let (ta, tb) = (takes(at_a, args_a), takes(at_b, args_b));
                    if ta == Some(false) || tb == Some(false) || (ta.is_none() && tb.is_none()) {
                        continue;
                    }
                    stated += 1;
                    if stated > 4 * MAX_PAIRED {
                        return;
                    }
                    let d1 = self.fresh_const("sent", ra.source.clone());
                    let d2 = self.fresh_const("sent", ra.source.clone());
                    let in_a = |d: &Sx| instantiate(&fns[*i].template, at_a, d);
                    let in_b = |d: &Sx| instantiate(&fns[*j].template, at_b, d);
                    self.side(or(vec![
                        app("<=", vec![a_count.clone(), b_count.clone()]),
                        and(vec![in_a(&d1), not(in_b(&send(&d1)))]),
                        and(vec![
                            in_a(&d1),
                            in_a(&d2),
                            not(eq(d1.clone(), d2.clone())),
                            eq(send(&d1), send(&d2)),
                        ]),
                    ]));
                }
            }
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
        Binder {
            var,
            sort,
            mark,
            access: None,
        }
    }

    /// Finish an operation over a collection's elements: close the scope
    /// of its variable, if it has one.
    pub(crate) fn end(&mut self, c: &Coll) {
        for b in c.more.iter().rev().chain(&c.binder) {
            self.leave(b.mark);
        }
    }

    /// `body` for every (or some) element, closing the collection's scope.
    pub(crate) fn wrap(&mut self, c: &Coll, q: Q, body: Sx) -> Sx {
        self.end(c);
        let mut body = body;
        for b in c.more.iter().rev().chain(&c.binder) {
            body = match q {
                Q::All => forall(&b.var, &b.sort, body),
                Q::Any => exists(&b.var, &b.sort, body),
            };
        }
        body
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
        // wherever one of the two maps is read, the other is read at the
        // same key: the changed map holds what the first one holds
        // everywhere but at the changed key. It follows from how the
        // changed map is defined, and it is what lets a fact about every
        // entry of one map be used for the other.
        if let Sx::L(parts) = &sort
            && parts.len() == 3
            && parts[0] == a("Array")
        {
            let b = a("b!s");
            let read = |m: &Sx, k: &Sx| app("select", vec![m.clone(), k.clone()]);
            let fact = app(
                "=",
                vec![
                    read(&named, &b),
                    ite(
                        app("=", vec![b.clone(), key.clone()]),
                        read(&named, &key),
                        read(&base, &b),
                    ),
                ],
            );
            // the changed entry is read by name, so that it is in sight
            // as one of the reads these facts start from
            let at = self.fresh_const("changed", parts[2].clone());
            self.set_facts.push(app("=", vec![at, read(&named, &key)]));
            for m in [&base, &named] {
                self.set_facts.push(quantified(
                    &[(b.clone(), parts[1].clone())],
                    fact.clone(),
                    vec![read(m, &b)],
                ));
            }
        }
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
            // a count of at least 1 has an element that counts: name one
            if !pointwise.is_empty() {
                self.fresh += 1;
                let w = sym(&format!("witness!{}", self.fresh));
                self.funs.push(app(
                    "declare-fun",
                    vec![w.clone(), Sx::L(cf.sorts.clone()), cf.key_sort.clone()],
                ));
                let k = call(&w, vars.clone());
                let body = instantiate(&cf.template, &vars, &k);
                let fact = implies(app(">=", vec![head.clone(), int(1)]), body);
                self.side(quantified(&binders, fact, vec![head.clone()]));
            }
            // a count against an optional value that holds `x` is the
            // count against `x` itself, when that one is used too
            for j in 0..cf.sorts.len() {
                let pj = param(j);
                let Some(plain) = unwrap_some(&cf.template, &pj) else {
                    continue;
                };
                for other in fns.iter() {
                    if other.key_sort != cf.key_sort
                        || other.template != plain
                        || other.sorts.len() != cf.sorts.len()
                        || (0..cf.sorts.len()).any(|i| i != j && other.sorts[i] != cf.sorts[i])
                    {
                        continue;
                    }
                    let ctor = some_ctor(&cf.template, &pj).expect("found above");
                    let bs: Vec<(Sx, Sx)> = vars.iter().cloned().zip(other.sorts.clone()).collect();
                    let mut xs = vars.clone();
                    xs[j] = Sx::L(vec![ctor, vars[j].clone()]);
                    let plain_count = call(&other.name, vars.clone());
                    let fact = eq(call(&cf.name, xs), plain_count.clone());
                    self.side(quantified(&bs, fact, vec![plain_count]));
                }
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
                // a term built from a lemma's variables is taken apart
                // until its parts have a sort
                None if self.lemma_vars.iter().any(|(v, _)| mentions(x, v)) => {
                    let Sx::L(items) = x else { return None };
                    let mut out = Vec::new();
                    for (i, it) in items.iter().enumerate() {
                        if i == 0 && matches!(it, Sx::A(_)) {
                            out.push(it.clone());
                        } else {
                            out.push(self.abstract_term(it, k, locals, params)?);
                        }
                    }
                    Some(Sx::L(out))
                }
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
                if let Some((_, srt)) = self.lemma_vars.iter().rev().find(|(v, _)| v == x) {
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

/// The `(some_ctor x)` compared with `p` in `t`, as `(= (some_ctor x) p)`.
fn some_ctor(t: &Sx, p: &Sx) -> Option<Sx> {
    let Sx::L(xs) = t else { return None };
    if xs.len() == 3 && xs[0] == a("=") {
        for (x, y) in [(&xs[1], &xs[2]), (&xs[2], &xs[1])] {
            if y == p
                && let Sx::L(c) = x
                && c.len() == 2
                && let Sx::A(name) = &c[0]
                && name.starts_with("|some ")
            {
                return Some(c[0].clone());
            }
        }
    }
    xs.iter().find_map(|y| some_ctor(y, p))
}

/// `t` with `(= (some x) p)` written `(= x p)`, when it has that and `p`
/// appears nowhere else.
fn unwrap_some(t: &Sx, p: &Sx) -> Option<Sx> {
    fn go(t: &Sx, p: &Sx, n: &mut usize) -> Sx {
        let Sx::L(xs) = t else { return t.clone() };
        if xs.len() == 3 && xs[0] == a("=") {
            for (x, y, flip) in [(&xs[1], &xs[2], false), (&xs[2], &xs[1], true)] {
                if y == p
                    && let Sx::L(c) = x
                    && c.len() == 2
                    && matches!(&c[0], Sx::A(s) if s.starts_with("|some "))
                {
                    *n += 1;
                    let inner = c[1].clone();
                    return if flip {
                        Sx::L(vec![a("="), p.clone(), inner])
                    } else {
                        Sx::L(vec![a("="), inner, p.clone()])
                    };
                }
            }
        }
        Sx::L(xs.iter().map(|y| go(y, p, n)).collect())
    }
    let mut n = 0;
    let out = go(t, p, &mut n);
    // every use of `p` was such a comparison
    let mut rest = 0;
    fn count(x: &Sx, p: &Sx, c: &mut usize) {
        match x {
            Sx::A(_) => *c += usize::from(x == p),
            Sx::L(xs) => xs.iter().for_each(|y| count(y, p, c)),
        }
    }
    count(t, p, &mut rest);
    (n > 0 && n == rest).then_some(out)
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

/// `x` with every `old` written `new`.
fn replace(x: &Sx, old: &Sx, new: &Sx) -> Sx {
    if x == old {
        return new.clone();
    }
    match x {
        Sx::A(_) => x.clone(),
        Sx::L(xs) => Sx::L(xs.iter().map(|y| replace(y, old, new)).collect()),
    }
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
