//! States kept in a storage module (decision: storage is an ordinary
//! external module). The code reads and saves through the module's own
//! functions, converting values with the store block's generated
//! conversions (`todosStore(ctx.Postgres)`).
//!
//! Other requests may run between any two calls, so each call is a step
//! of its own: the states there are new, with only their types and their
//! module's rules known. A commit applies its writes at a step of its
//! own, where what the code read still holds as far as the module's
//! contract promises it; there its writes are the action's whole effect,
//! and the contract is checked at that step.
//!
//! No storage module is known here by name. What each of its functions
//! does (a read of one row, a search, a commit and what each of its
//! outcomes promises) is proven from its contract in [`crate::meaning`],
//! and this file uses only that.
//!
//! Still read off the store block's shape and not proven: rows of a table
//! are the state's entries under the block's key, and a filter on a
//! column is a test of the field kept in it.

use usef_hir::{DefId, DefKind, ModuleId, StateView, Ty};
use usef_logic::sx::{Sx, a, and, app, eq, ite, not};
use usef_span::Span;

use super::{Run, V, field_ty, sum};
use crate::ir::{self, ExprKind, Prop};
use crate::meaning::{Case, Commit, Effect, Meaning};

impl Run<'_, '_> {
    pub(super) fn key_ty(&mut self, st: DefId) -> Ty {
        match &self.v.p.def(st).kind {
            DefKind::State(d) => match self.e.base(&d.ty) {
                Ty::Map(k, _) => *k,
                Ty::Set(k) => *k,
                _ => Ty::Error,
            },
            _ => Ty::Error,
        }
    }

    pub(super) fn value_ty(&mut self, st: DefId) -> Ty {
        match &self.v.p.def(st).kind {
            DefKind::State(d) => match self.e.base(&d.ty) {
                Ty::Map(_, v) => *v,
                _ => Ty::Bool,
            },
            _ => Ty::Error,
        }
    }

    /// The type of a column of the store block: `key`, `value` or a field.
    pub(super) fn column_ty(&mut self, st: DefId, name: &str) -> Option<Ty> {
        match name {
            "key" => Some(self.key_ty(st)),
            "value" => Some(self.value_ty(st)),
            f => {
                let vt = self.value_ty(st);
                let vt = self.e.base(&vt);
                field_ty(self.v.p, &vt, f)
            }
        }
    }

    /// The store block's conversions: `ref`, `row`, `value` and `keyOf`.
    pub(super) fn conversion(&mut self, st: DefId, name: &str, args: &[ir::Expr], span: Span) -> V {
        let kt = self.key_ty(st);
        let vt = self.value_ty(st);
        let key = |r: &mut Self, i: usize| -> Option<Sx> {
            let x = args.get(i)?;
            let v = r.eval(x, Some(&kt), false);
            Some(r.term_of(v, &kt, x.span, "the key"))
        };
        match name {
            "ref" => match key(self, 0) {
                Some(k) => V::Ref(st, k),
                None => self.fail(span, "`ref` takes a key"),
            },
            "row" => {
                let (Some(k), Some(x)) = (key(self, 0), args.get(1)) else {
                    return self.fail(span, "`row` takes a key and a value");
                };
                let v = self.eval(x, Some(&vt), false);
                let v = self.term_of(v, &vt, x.span, "the value");
                V::Row(st, k, v)
            }
            "value" => match args.first().map(|x| self.eval(x, None, false)) {
                Some(V::Row(s2, _, v)) if s2 == st => V::T(v, vt),
                Some(V::MaybeRow(..)) => {
                    self.fail(span, "this row may be missing: check `row === null` first")
                }
                _ => self.fail(span, "`value` takes a row the storage module gave"),
            },
            "values" => match args.first().map(|x| self.eval(x, None, false)) {
                Some(V::Rows(None)) => V::Items(Vec::new(), super::ItemsKind::Of(vt), None),
                Some(V::Rows(Some(rows))) => self.rows_items(st, &rows, span),
                _ => self.fail(
                    span,
                    "`values` takes the rows a `for` over what `search` found read",
                ),
            },
            "keyOf" => match args.first().map(|x| self.eval(x, None, false)) {
                Some(V::Ref(s2, k)) if s2 == st => V::T(k, kt),
                _ => self.fail(span, "`keyOf` takes a ref"),
            },
            _ => self.fail(span, format!("the store has no conversion `{name}`")),
        }
    }

    /// A call to the storage module, such as `ctx.Postgres.get(ref)`. What
    /// the function does is what the module's own contract was proven to
    /// say (see [`crate::meaning`]); its name plays no part.
    pub(super) fn storage_call(
        &mut self,
        m: ModuleId,
        name: &str,
        args: &[ir::Expr],
        effects: bool,
        span: Span,
    ) -> V {
        let p = self.v.p;
        let module = p.module(m).name.clone();
        let def = p
            .module(m)
            .defs
            .iter()
            .position(|d| d.name == name && d.is_pub)
            .map(|i| DefId {
                module: m,
                index: i as u32,
            });
        let meaning = def.and_then(|d| self.v.storage.get(&m).and_then(|s| s.fns.get(&d)));
        let Some(meaning) = meaning.cloned() else {
            // not about the rows: a function like any other module's
            return self.contract_fn(m, name, args, span, true);
        };
        if let Some((_, at)) = &self.committed {
            let line = self.line(*at);
            return self.fail(
                span,
                format!("after the transaction at line {line} commits, the action returns: more calls to {module} are checked in a later version"),
            );
        }
        if self.unknown.is_some() {
            return self.fail(
                span,
                "after an outcome that may or may not have saved, the request stops (throw)",
            );
        }
        match meaning {
            Meaning::Unclear(why) => self.fail(
                span,
                format!("{why}, so the verifier can't tell from {module}'s contract what this call does to the rows"),
            ),
            Meaning::Entry => {
                let Some(V::Ref(st, k)) = args.first().map(|x| self.eval(x, None, false)) else {
                    return self.fail(span, format!("`{name}` takes a ref: `todosStore(..).ref(key)`"));
                };
                if self.each.is_some() {
                    return self.get_each(st, k, span);
                }
                self.new_step(span);
                let m = self.stores[&st].clone();
                V::MaybeRow(st, k.clone(), app("select", vec![m, k]))
            }
            Meaning::Search { .. } | Meaning::Commit(_) if self.each.is_some() => self.fail(
                span,
                format!("inside a `for` over what a search found, the verifier reads only one row at a time (`{name}` is checked in a later version)"),
            ),
            Meaning::Search { table, filter } => {
                let (Some(t), Some(f)) = (args.get(table), args.get(filter)) else {
                    return self.fail(span, format!("`{name}` takes a table and a filter"));
                };
                let V::Table(st) = self.eval(t, None, false) else {
                    return self.fail(t.span, "the table is `todosStore(..).place.name`");
                };
                let filter = match self.eval(f, None, false) {
                    V::Null => None,
                    V::Filter(s2, col, x) if s2 == st => Some((col, x)),
                    _ => return self.fail(f.span, "the filter is `todosStore(..).where.field(value)`, or null"),
                };
                self.new_step(span);
                let m = self.stores[&st].clone();
                V::Found(st, filter, m)
            }
            Meaning::Commit(c) => {
                if !effects {
                    return self.fail(span, "a transaction is awaited in its own statement: `const r = await ...`");
                }
                let callee = format!("{module}.{name}");
                if let Some(t) = def.and_then(|d| p.def(d).trust.as_ref()) {
                    self.v.assumed.borrow_mut().insert(format!("{callee}: {t}"));
                }
                self.transaction(&callee, &c, args, span)
            }
        }
    }

    /// A storage call: other requests may have run since the last one.
    pub(super) fn new_step(&mut self, span: Span) {
        let line = self.line(span);
        let hint = format!("line{line}");
        let mut modules = Vec::new();
        // the first call reads the state the request started with: it is
        // just as unknown, and one state fewer keeps the questions small
        let first = self.step.is_none() && self.committed.is_none();
        for st in self.stored.clone() {
            let m = if first {
                self.stores[&st].clone()
            } else {
                let m = self.e.fresh_state(st, &hint);
                self.e.set_state(st, StateView::Before, m.clone());
                self.stores.insert(st, m.clone());
                m
            };
            if !modules.contains(&st.module) {
                modules.push(st.module);
            }
            let entries: Vec<(Sx, Sx, Sx)> = self
                .e
                .entries_of(&m)
                .unwrap_or_default()
                .into_iter()
                .map(|(p, k, v)| (p, k, v.unwrap_or(a("true"))))
                .collect();
            self.shows.push(super::Show {
                line,
                text: format!("`{}` as other requests left it", self.v.p.def(st).name),
                term: if entries.is_empty() {
                    Some(m.clone())
                } else {
                    None
                },
                entries,
            });
            // a new id stays unused
            let kt = self.key_ty(st);
            if matches!(self.e.base(&kt), Ty::Id) {
                let opt = Ty::Optional(Box::new(self.value_ty(st)));
                for id in self.new_ids.clone() {
                    let sel = app("select", vec![m.clone(), id]);
                    let some = self.e.is_some(&opt, sel);
                    self.e.assume(None, not(some));
                }
            }
        }
        for m in modules {
            self.e.assume_rules(m, &format!("at line {line}"));
        }
        self.step = Some(self.stores.clone());
    }

    /// Whether the entry at `k` of `m` is there and meets the filter.
    pub(super) fn matches(
        &mut self,
        st: DefId,
        m: &Sx,
        k: &Sx,
        filter: Option<&(String, Sx)>,
    ) -> Sx {
        let vt = self.value_ty(st);
        let opt = Ty::Optional(Box::new(vt.clone()));
        let sel = app("select", vec![m.clone(), k.clone()]);
        let has = self.e.is_some(&opt, sel.clone());
        let Some((col, x)) = filter else { return has };
        let holds = if col == "key" {
            eq(k.clone(), x.clone())
        } else if col == "value" {
            eq(self.e.val(&opt, sel), x.clone())
        } else {
            let v = self.e.val(&opt, sel);
            match self.e.field_of(&vt, v, col) {
                Some(f) => eq(f, x.clone()),
                None => a("false"),
            }
        };
        and(vec![has, holds])
    }

    /// How many entries of `m` meet the filter.
    pub(super) fn count_matching(
        &mut self,
        st: DefId,
        m: &Sx,
        filter: Option<&(String, Sx)>,
    ) -> Sx {
        self.e.counts = true;
        let kt = self.key_ty(st);
        if (!self.e.unbounded || self.e.pinned.is_some())
            && let Some(es) = self.e.entries_of(m)
        {
            let terms: Vec<Sx> = es
                .into_iter()
                .map(|(p, k, _)| {
                    let c = self.matches(st, m, &k, filter);
                    ite(and(vec![p, c]), a("1"), a("0"))
                })
                .collect();
            return sum(terms);
        }
        let ks = self.e.sort(&kt);
        let k = self.e.bound_var("k");
        let mark = self.e.enter(k.clone(), ks.clone());
        let c = self.matches(st, m, &k, filter);
        self.e.leave(mark);
        self.e.count_where(&k, &ks, c)
    }

    /// A commit, such as `transaction(reads, scans, writes)`: the path
    /// takes one of the outcomes its contract lists, and knows of that
    /// outcome what the contract was proven to promise, and no more.
    fn transaction(&mut self, callee: &str, c: &Commit, args: &[ir::Expr], span: Span) -> V {
        let line = self.line(span);
        let (Some(r0), Some(s0), Some(w0)) =
            (args.get(c.reads), args.get(c.scans), args.get(c.writes))
        else {
            return self.fail(
                span,
                format!("`{callee}` takes the rows read, the searches made and the rows to write"),
            );
        };
        // the reads: written out, or filled by a `for` over a search
        let mut keyed = None;
        let reads = if matches!(r0.kind, ExprKind::New { .. }) {
            match self.pairs(r0) {
                Some(r) => r,
                None => return V::Undef,
            }
        } else {
            match self.eval(r0, None, false) {
                V::Rows(rows) => {
                    keyed = rows;
                    Vec::new()
                }
                _ => {
                    return self.fail(
                        r0.span,
                        "the reads are `new Map([[ref, row]])`, or a map filled by a `for` over what a search found",
                    );
                }
            }
        };
        let Some(mut scans) = self.scans(s0, c) else {
            return V::Undef;
        };
        let Some(writes) = self.pairs(w0) else {
            return V::Undef;
        };

        // which outcome: the last one needs no choice
        let mut case = c.cases.len().saturating_sub(1);
        for n in 0..c.cases.len().saturating_sub(1) {
            let i = self.taken.len();
            let this = self.decisions.get(i).copied().unwrap_or(true);
            self.taken.push(this);
            if this {
                case = n;
                break;
            }
        }
        let Some(Case { variant, effect }) = c.cases.get(case).cloned() else {
            return self.fail(span, format!("`{callee}` has no outcome"));
        };
        let (reads_hold, scans_hold) = match effect {
            Effect::Nothing => {
                self.show(
                    span,
                    format!(
                        "the transaction at line {line} ends with `{variant}`: nothing changes"
                    ),
                    None,
                );
                return V::Outcome(variant);
            }
            Effect::Either { .. } => {
                self.show(
                    span,
                    format!("the transaction at line {line} ends with `{variant}`: it may or may not have saved"),
                    None,
                );
                // one that writes nothing changed nothing either way, so
                // the request may simply look again
                if !writes.is_empty() {
                    self.unknown = Some(span);
                }
                return V::Outcome(variant);
            }
            Effect::Unframed => {
                return self.fail(
                    span,
                    format!("`{callee}`'s contract doesn't promise that, with the outcome `{variant}`, the rows it wasn't asked to write stay as they were, so nothing can be proven after this call"),
                );
            }
            Effect::Unclear => {
                return self.fail(
                    span,
                    format!("`{callee}`'s contract doesn't say what the outcome `{variant}` does to the rows (the rows to write are written and no others change, or nothing changes, or one of the two), so nothing can be proven after this call"),
                );
            }
            Effect::Applied { reads, scans } => (reads, scans),
        };

        // it commits at a step of its own; what the code read holds there
        // only as far as the contract promises it
        self.new_step(span);
        if reads_hold {
            for (st, k, row) in reads {
                let opt = Ty::Optional(Box::new(self.value_ty(st)));
                let now = app("select", vec![self.stores[&st].clone(), k.clone()]);
                let x = match row {
                    None => not(self.e.is_some(&opt, now)),
                    Some(Read::Value(v)) => eq(now, self.e.some(&opt, v)),
                    Some(Read::Option(o)) => eq(now, o),
                };
                self.e.assume(None, x);
            }
            if let Some(rows) = &keyed {
                self.assume_rows(rows);
            }
        }
        if !scans_hold {
            scans.clear();
        }
        for (st, filter, found_filter, found_state) in scans {
            let now = self.stores[&st].clone();
            let listed =
                self.e.entries_of(&now).is_some() && self.e.entries_of(&found_state).is_some();
            if self.e.unbounded && !(self.e.pinned.is_some() && listed) {
                let kt = self.key_ty(st);
                let ks = self.e.sort(&kt);
                let k = self.e.bound_var("k");
                let mark = self.e.enter(k.clone(), ks.clone());
                let x = self.matches(st, &now, &k, filter.as_ref());
                let y = self.matches(st, &found_state, &k, found_filter.as_ref());
                self.e.leave(mark);
                let all = self.e.forall(&k, &ks, eq(x, y));
                self.e.assume(None, all);
            } else {
                let mut keys: Vec<Sx> = Vec::new();
                for m in [&now, &found_state] {
                    for (_, k, _) in self.e.entries_of(m).unwrap_or_default() {
                        if !keys.contains(&k) {
                            keys.push(k);
                        }
                    }
                }
                for k in keys {
                    let x = self.matches(st, &now, &k, filter.as_ref());
                    let y = self.matches(st, &found_state, &k, found_filter.as_ref());
                    self.e.assume(None, eq(x, y));
                }
            }
            // the same rows match, so as many do
            let c1 = self.count_matching(st, &now, filter.as_ref());
            let c2 = self.count_matching(st, &found_state, found_filter.as_ref());
            self.e.assume(None, eq(c1, c2));
        }
        let at_commit = self.stores.clone();
        for (st, k, row) in writes {
            let new = match row {
                None => None,
                Some(Read::Value(v)) => Some(v),
                Some(Read::Option(_)) => {
                    return self.fail(span, "a write is a row from `row(key, value)`, or null");
                }
            };
            self.write_entry(st, k, new, span);
        }
        self.show(
            span,
            format!("the transaction at line {line} commits"),
            None,
        );
        self.committed = Some((at_commit, span));
        V::Outcome(variant)
    }

    /// `new Map([[ref, row], ...])`, or `new Map()`: each ref's state, key
    /// and row (null for none).
    fn pairs(&mut self, x: &ir::Expr) -> Option<Vec<(DefId, Sx, Option<Read>)>> {
        let ExprKind::New { callee, args } = &x.kind else {
            self.fail(x.span, "write reads and writes as `new Map([[ref, row]])`");
            return None;
        };
        if !matches!(&callee.kind, ExprKind::Var(n) if n == "Map") {
            self.fail(x.span, "write reads and writes as `new Map([[ref, row]])`");
            return None;
        }
        let mut out = Vec::new();
        let elems = match args.as_slice() {
            [] => return Some(out),
            [e] => match &e.kind {
                ExprKind::Array(xs) => xs,
                _ => {
                    self.fail(e.span, "a list of `[ref, row]` pairs");
                    return None;
                }
            },
            _ => {
                self.fail(x.span, "a list of `[ref, row]` pairs");
                return None;
            }
        };
        for e in elems {
            let ExprKind::Array(kv) = &e.kind else {
                self.fail(e.span, "a pair `[ref, row]`");
                return None;
            };
            let [k, v] = kv.as_slice() else {
                self.fail(e.span, "a pair `[ref, row]`");
                return None;
            };
            let V::Ref(st, key) = self.eval(k, None, false) else {
                self.fail(k.span, "a ref: `todosStore(..).ref(key)`");
                return None;
            };
            let row = match self.eval(v, None, false) {
                V::Null => None,
                V::Row(s2, k2, val) if s2 == st => {
                    if k2 != key {
                        let line = self.line(v.span);
                        self.goal(
                            format!("the row at line {line} is for its ref's key"),
                            eq(key.clone(), k2),
                        );
                    }
                    Some(Read::Value(val))
                }
                V::MaybeRow(s2, _, o) if s2 == st => Some(Read::Option(o)),
                _ => {
                    self.fail(
                        v.span,
                        "a row from the storage module or `row(key, value)`, or null",
                    );
                    return None;
                }
            };
            out.push((st, key, row));
        }
        Some(out)
    }

    /// `[{ table, filter, found }, ...]`: each scan's state, its filter,
    /// and the search it says it found.
    #[allow(clippy::type_complexity)]
    fn scans(
        &mut self,
        x: &ir::Expr,
        c: &Commit,
    ) -> Option<Vec<(DefId, Option<(String, Sx)>, Option<(String, Sx)>, Sx)>> {
        let ExprKind::Array(xs) = &x.kind else {
            self.fail(x.span, "write scans as `[{ table, filter, found }]`");
            return None;
        };
        let mut out = Vec::new();
        for e in xs {
            let ExprKind::Object(props) = &e.kind else {
                self.fail(e.span, "a scan `{ table, filter, found }`");
                return None;
            };
            let mut table = None;
            let mut filter = None;
            let mut found = None;
            for p in props {
                let Prop::Field { name, value } = p else {
                    self.fail(e.span, "a scan `{ table, filter, found }`");
                    return None;
                };
                let v = self.eval(value, None, false);
                match name {
                    n if *n == c.scan_table => table = Some(v),
                    n if *n == c.scan_filter => filter = Some(v),
                    n if *n == c.scan_found => found = Some(v),
                    _ => {
                        self.fail(value.span, format!("a scan has no `{name}`"));
                        return None;
                    }
                }
            }
            let (Some(V::Table(st)), Some(f), Some(V::Found(s2, ff, m))) = (table, filter, found)
            else {
                self.fail(
                    e.span,
                    "a scan names the table, its filter, and what `search` found",
                );
                return None;
            };
            if s2 != st {
                self.fail(e.span, "the scan and its search are on different tables");
                return None;
            }
            let f = match f {
                V::Null => None,
                V::Filter(s3, c, x) if s3 == st => Some((c, x)),
                _ => {
                    self.fail(
                        e.span,
                        "the filter is `todosStore(..).where.field(value)`, or null",
                    );
                    return None;
                }
            };
            out.push((st, f, ff, m));
        }
        Some(out)
    }

    /// The state after a write at `k`: the value, or none.
    pub(super) fn write_entry(&mut self, st: DefId, k: Sx, new: Option<Sx>, span: Span) {
        self.written.push((st, k.clone(), new.clone()));
        let ty = match &self.v.p.def(st).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => return,
        };
        let sname = self.v.p.def(st).name.clone();
        let vt = self.value_ty(st);
        let opt = Ty::Optional(Box::new(vt));
        let cur = self.stores[&st].clone();
        let newx = match &new {
            Some(v) => self.e.some(&opt, v.clone()),
            None => self.e.none(&opt),
        };
        let after = app("store", vec![cur.clone(), k.clone(), newx]);
        let sort = self.e.sort(&ty);
        let named = self
            .e
            .fresh_const(&format!("{sname}@write{}", self.line(span)), sort.clone());
        self.e.assume(None, eq(named.clone(), after));
        if self.e.unbounded {
            self.e
                .register_store(named.clone(), cur.clone(), k.clone(), sort);
        }
        let old = self.e.entries_of(&cur).unwrap_or_default();
        let mut entries: Vec<(Sx, Sx, Option<Sx>)> = old
            .into_iter()
            .map(|(present, key, val)| {
                (
                    and(vec![present, not(eq(key.clone(), k.clone()))]),
                    key,
                    val,
                )
            })
            .collect();
        if let Some(v) = new.clone() {
            entries.push((a("true"), k.clone(), Some(v)));
        }
        self.e.register_entries(named.clone(), entries);
        self.stores.insert(st, named);
        let text = if new.is_some() {
            format!("`{sname}` gets an entry")
        } else {
            format!("`{sname}` loses the entry")
        };
        self.show(span, text, Some(k));
    }
}

/// A row a transaction reads or writes: a value, or (for a read) what
/// `get` gave, which may be none.
pub(super) enum Read {
    Value(Sx),
    Option(Sx),
}

/// The storage modules a module's states are kept in, and those states.
pub(super) fn stored_states(p: &usef_hir::Program, m: ModuleId) -> (Vec<ModuleId>, Vec<DefId>) {
    let mut providers = Vec::new();
    let mut states = Vec::new();
    for d in &p.module(m).defs {
        if let DefKind::Store(s) = &d.kind {
            if !providers.contains(&s.provider) {
                providers.push(s.provider);
            }
            states.push(s.state);
        }
    }
    (providers, states)
}
