//! What a storage module's contract promises, in the terms the verifier
//! works in.
//!
//! The verifier knows nothing about any storage module: not its name, and
//! not the names of its functions. For each function of the module a
//! state is stored in, it asks the solver what the function's own
//! contract says about the module's rows, once:
//!
//! - a function with a body is an **entry read** if its definition is
//!   proven to be the row at the ref it is given (`rows[r]`), and a
//!   **search** if it is proven to give exactly the refs of a table whose
//!   row is there and has the filter's value in the filter's column;
//! - an action is a **commit** if its `then` lines are proven to say, for
//!   some outcome, that the rows it was asked to write hold what it was
//!   given. For each outcome the contract can give, four more promises
//!   are asked one by one, and the verifier later assumes only those that
//!   were proven: the other rows stay as they were; every row the caller
//!   says it read is still what it read; every search the caller says it
//!   made still finds the same refs; nothing changed at all.
//!
//! So a storage module whose commit promises less gets less: a module
//! that doesn't promise the searches still hold lets another request add
//! a row in between, and the proof that needed it fails.
//!
//! What is still taken from the store block's shape and not proven here:
//! that a table's rows are a state's entries under the block's key (see
//! `VERIFY.md`, "Assumptions").

use std::collections::HashMap;
use std::sync::Mutex;
use std::time::Duration;

use usef_hir::{self as hir, DefId, DefKind, ModuleId, Program, StateView, Ty, TypeBody};
use usef_logic::enc::{Enc, Env, Mode};
use usef_logic::sx::{Sx, a, and, app, eq, implies, not, or};
use usef_span::Span;

/// What each function of a storage module was proven to mean.
#[derive(Clone, Debug, Default)]
pub struct Storage {
    pub fns: HashMap<DefId, Meaning>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meaning {
    /// `f(r)` is the row at `r`.
    Entry,
    /// `f(.., table, .., filter, ..)` is the refs of the table whose row
    /// matches; the parameters' positions.
    Search {
        table: usize,
        filter: usize,
    },
    Commit(Commit),
    /// Nothing the verifier can use was proven; why.
    Unclear(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commit {
    /// The positions of the parameters.
    pub reads: usize,
    pub scans: usize,
    pub writes: usize,
    /// The fields of one scan.
    pub scan_table: String,
    pub scan_filter: String,
    pub scan_found: String,
    /// One per outcome the contract can give: each variant of the result.
    pub cases: Vec<Case>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub variant: String,
    pub effect: Effect,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// The writes were applied and no other row changed, in a state where
    /// the reads held (if `reads`) and the scans held (if `scans`).
    Applied { reads: bool, scans: bool },
    /// No row changed.
    Nothing,
    /// Either of the two above.
    Either { reads: bool, scans: bool },
    /// The rows written hold what was given, but other rows may have
    /// changed.
    Unframed,
    /// The contract doesn't say.
    Unclear,
}

/// The rows of a storage module: its one map state, with the type of a
/// ref and of a row.
fn rows_state(p: &Program, e: &Enc, m: ModuleId) -> Option<(DefId, Ty, Ty)> {
    let mut found = None;
    for (i, d) in p.module(m).defs.iter().enumerate() {
        if let DefKind::State(s) = &d.kind
            && let Ty::Map(k, v) = e.base(&s.ty)
        {
            if found.is_some() {
                return None;
            }
            found = Some((
                DefId {
                    module: m,
                    index: i as u32,
                },
                *k,
                *v,
            ));
        }
    }
    found
}

fn record_fields(p: &Program, e: &Enc, ty: &Ty) -> Option<Vec<(String, Ty)>> {
    match e.base(ty) {
        Ty::Record(fs) => Some(fs),
        Ty::Named { def, args } => match &p.def(def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Record { fields, .. } => Some(
                    fields
                        .iter()
                        .map(|f| (f.name.clone(), f.ty.subst(&args)))
                        .collect(),
                ),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn variants(p: &Program, e: &Enc, ty: &Ty) -> Option<Vec<String>> {
    match e.base(ty) {
        Ty::Named { def, .. } => match &p.def(def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Variants(vs) => Some(vs.iter().map(|v| v.name.clone()).collect()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// One question about a storage module: an encoder with its rows.
struct Ask<'a> {
    p: &'a Program,
    m: ModuleId,
    e: Enc<'a>,
    rows: DefId,
    key: Ty,
    row: Ty,
}

impl<'a> Ask<'a> {
    /// With `small`, collections hold at most one entry: an example
    /// there shows at once that a promise isn't made.
    fn new(p: &'a Program, m: ModuleId, small: bool) -> Option<Ask<'a>> {
        let mut e = if small {
            Enc::new(p, 1)
        } else {
            Enc::new_unbounded(p)
        };
        e.acting = Some(m);
        let (rows, key, row) = rows_state(p, &e, m)?;
        Some(Ask {
            p,
            m,
            e,
            rows,
            key,
            row,
        })
    }

    fn same(&mut self, x: &Ty, y: &Ty) -> bool {
        self.e.sort(x) == self.e.sort(y)
    }

    fn value(&mut self, name: &str, ty: &Ty) -> Sx {
        let x = self.e.declare_value(name, ty);
        let env = Env::new(self.m, StateView::Before);
        let inv = self.e.inv(ty, x.clone(), &env);
        self.e.assume(None, inv);
        x
    }

    /// The type of a ref's table name, and of a filter (not optional)
    /// with the types of its column name and value: the store block's
    /// shape (`Ref { table, key }`, `Filter { col, value }`).
    fn table_ty(&mut self) -> Option<Ty> {
        let fs = record_fields(self.p, &self.e, &self.key.clone())?;
        fs.into_iter().find(|(n, _)| n == "table").map(|(_, t)| t)
    }

    /// Whether the row at `r` is there, in `table`, and meets the filter
    /// (an optional `{ col, value }`).
    fn matches(
        &mut self,
        rows: &Sx,
        r: &Sx,
        table: &Sx,
        filter: &Sx,
        filter_ty: &Ty,
    ) -> Option<Sx> {
        let opt_row = Ty::Optional(Box::new(self.row.clone()));
        let sel = app("select", vec![rows.clone(), r.clone()]);
        let has = self.e.is_some(&opt_row, sel.clone());
        let row = self.e.val(&opt_row, sel);
        let key = self.key.clone();
        let tab = self.e.field_of(&key, r.clone(), "table")?;
        let Ty::Map(_, cell) = self.e.base(&self.row.clone()) else {
            return None;
        };
        let opt_cell = Ty::Optional(cell);
        let fty = Ty::Optional(Box::new(filter_ty.non_null().clone()));
        let inner = filter_ty.non_null().clone();
        let none = not(self.e.is_some(&fty, filter.clone()));
        let f = self.e.val(&fty, filter.clone());
        let col = self.e.field_of(&inner, f.clone(), "col")?;
        let value = self.e.field_of(&inner, f, "value")?;
        let held = app("select", vec![row, col]);
        let want = self.e.some(&opt_cell, value);
        Some(and(vec![
            has,
            eq(tab, table.clone()),
            or(vec![none, eq(held, want)]),
        ]))
    }

    /// The question whether the goal can fail, given what was assumed.
    fn script(mut self, goal: Sx) -> String {
        self.e.assume(None, not(goal));
        self.e.close();
        self.e.script(Mode::Relaxed).0
    }
}

/// A question in two forms: for rows of any number, where "no example"
/// proves the promise, and with one entry per collection, which has no
/// quantifiers and so answers at once. A promise that holds has no
/// example there either, so the small form is asked first, and any other
/// answer to it ends the question: the promise isn't proven, and isn't
/// used.
type Question = Option<(String, String)>;

fn question(build: impl Fn(bool) -> Option<String>) -> Question {
    Some((build(false)?, build(true)?))
}

/// How long a proof of a promise may take. The ones that exist take a
/// few hundredths of a second.
const LIMIT: Duration = Duration::from_secs(3);

/// Answers already given in this process, by question.
static ASKED: Mutex<Option<HashMap<String, bool>>> = Mutex::new(None);

/// Which promises are proven. The questions are asked side by side.
fn decide(
    questions: Vec<Question>,
    solver: &usef_solver::Solver,
) -> Result<Vec<bool>, usef_solver::NotFound> {
    let debug = std::env::var_os("USEF_DEBUG_VERIFY").is_some();
    let solver = solver.with_timeout(LIMIT);
    let solver = &solver;
    let results: Vec<Result<bool, usef_solver::NotFound>> = std::thread::scope(|sc| {
        let handles: Vec<_> = questions
            .iter()
            .map(|q| {
                sc.spawn(move || {
                    let Some((any, small)) = q else {
                        return Ok(false);
                    };
                    if let Some(known) = ASKED
                        .lock()
                        .ok()
                        .and_then(|m| m.as_ref().and_then(|m| m.get(any).copied()))
                    {
                        return Ok(known);
                    }
                    let t0 = std::time::Instant::now();
                    // the small form first: it rules a promise out at once
                    let proven = match solver.check(small) {
                        Ok(usef_solver::Answer::Unsat { .. }) => solver
                            .check(any)
                            .map(|a| matches!(a, usef_solver::Answer::Unsat { .. })),
                        Ok(_) => Ok(false),
                        Err(e) => Err(e),
                    };
                    if debug {
                        eprintln!("meaning: {proven:?} ({:?})", t0.elapsed());
                    }
                    if let (Ok(yes), Ok(mut m)) = (&proven, ASKED.lock()) {
                        m.get_or_insert_with(HashMap::new).insert(any.clone(), *yes);
                    }
                    proven
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("a question's thread"))
            .collect()
    });
    results.into_iter().collect()
}

fn var(name: &str, ty: &Ty) -> hir::Expr {
    hir::Expr {
        kind: hir::ExprKind::Var(name.to_string()),
        ty: ty.clone(),
        span: Span::at(0),
    }
}

/// A function with a body, called with new values: its result.
fn applied(ask: &mut Ask<'_>, def: DefId, f: &hir::FnDef) -> (Vec<Sx>, Sx) {
    let mut env = Env::new(ask.m, StateView::Before);
    let mut xs = Vec::new();
    let mut args = Vec::new();
    for prm in &f.params {
        let x = ask.value(&format!("arg.{}", prm.name), &prm.ty);
        env.bind(&prm.name, x.clone(), prm.ty.clone());
        args.push(var(&prm.name, &prm.ty));
        xs.push(x);
    }
    let call = hir::Expr {
        kind: hir::ExprKind::Call {
            def,
            view: StateView::Before,
            type_args: Vec::new(),
            args,
        },
        ty: f.ret.clone(),
        span: Span::at(0),
    };
    let out = ask.e.ex(&call, &env);
    (xs, out)
}

/// A function's parameters by what they are for, when it can be a read
/// of one row or a search.
enum Reads {
    Entry,
    Search { table: usize, filter: usize },
}

fn reads_like(ask: &mut Ask<'_>, f: &hir::FnDef) -> Option<Reads> {
    let (key, row) = (ask.key.clone(), ask.row.clone());
    let opt_row = Ty::Optional(Box::new(row));
    let set = Ty::Set(Box::new(key.clone()));
    if let [prm] = f.params.as_slice()
        && ask.same(&prm.ty, &key)
        && ask.same(&f.ret, &opt_row)
    {
        return Some(Reads::Entry);
    }
    if let [_, p1] = f.params.as_slice()
        && ask.same(&f.ret, &set)
        && let Some(table_ty) = ask.table_ty()
    {
        let (table, filter) = if p1.ty.is_optional() { (0, 1) } else { (1, 0) };
        if f.params[filter].ty.is_optional() && ask.same(&f.params[table].ty, &table_ty) {
            return Some(Reads::Search { table, filter });
        }
    }
    None
}

/// The question whether a function is the read or search its
/// parameters fit.
fn function_script(
    p: &Program,
    m: ModuleId,
    def: DefId,
    f: &hir::FnDef,
    small: bool,
) -> Option<String> {
    let mut ask = Ask::new(p, m, small)?;
    let key = ask.key.clone();
    let rows = ask.e.state(ask.rows, StateView::Before);
    match reads_like(&mut ask, f)? {
        Reads::Entry => {
            let (xs, out) = applied(&mut ask, def, f);
            let goal = eq(out, app("select", vec![rows, xs[0].clone()]));
            Some(ask.script(goal))
        }
        Reads::Search { table, filter } => {
            let fty = f.params[filter].ty.clone();
            let (xs, out) = applied(&mut ask, def, f);
            let r = ask.value("some.ref", &key);
            let c = ask.matches(&rows, &r, &xs[table], &xs[filter], &fty)?;
            let goal = eq(app("select", vec![out, r]), c);
            Some(ask.script(goal))
        }
    }
}

/// What a function with a body means.
fn function(
    p: &Program,
    m: ModuleId,
    def: DefId,
    f: &hir::FnDef,
    solver: &usef_solver::Solver,
) -> Result<Meaning, usef_solver::NotFound> {
    let name = p.qualified_name(def);
    let unclear = |why: &str| Ok(Meaning::Unclear(format!("`{name}` {why}")));
    if f.body.is_none() {
        return unclear("has no definition to read its meaning from");
    }
    if !f.type_params.is_empty() {
        return unclear("is generic");
    }
    let Some(mut ask) = Ask::new(p, m, false) else {
        return unclear("is of a module that doesn't keep its rows in one map state");
    };
    let Some(kind) = reads_like(&mut ask, f) else {
        return unclear(
            "isn't a read of one row (a ref in, a row or none out) or a search (a table and an optional filter in, a set of refs out)",
        );
    };
    let proven = decide(
        vec![question(|small| function_script(p, m, def, f, small))],
        solver,
    )?[0];
    match (kind, proven) {
        (Reads::Entry, true) => Ok(Meaning::Entry),
        (Reads::Search { table, filter }, true) => Ok(Meaning::Search { table, filter }),
        (Reads::Entry, false) => unclear("isn't proven to give the row at its ref"),
        (Reads::Search { .. }, false) => {
            unclear("isn't proven to give exactly a table's rows that match its filter")
        }
    }
}

/// Which promise of a commit is asked.
#[derive(Clone, Copy)]
enum Fact {
    Writes,
    Frame,
    Reads,
    Scans,
    Nothing,
    Either { reads: bool, scans: bool },
}

struct Roles<'h> {
    reads: usize,
    scans: usize,
    writes: usize,
    scan_ty: Ty,
    table: String,
    filter: (String, Ty),
    found: String,
    result: &'h hir::Param,
}

/// The question whether the action's `then` lines give a promise, where
/// its result is the variant named.
#[allow(clippy::too_many_arguments)]
fn promise(
    p: &Program,
    m: ModuleId,
    def: DefId,
    act: &hir::ActionDef,
    roles: &Roles<'_>,
    variant: &str,
    fact: Fact,
    small: bool,
) -> Option<String> {
    let mut ask = Ask::new(p, m, small)?;
    let before = ask.e.state(ask.rows, StateView::Before);
    let mut env = Env::new(m, StateView::Before);
    let mut xs = Vec::new();
    for prm in &act.params {
        let x = ask.value(&format!("arg.{}", prm.name), &prm.ty);
        env.bind(&prm.name, x.clone(), prm.ty.clone());
        xs.push(x);
    }
    let out = ask.value("result", &roles.result.ty);
    env.bind(&roles.result.name, out.clone(), roles.result.ty.clone());
    let states: Vec<DefId> = (0..p.module(m).defs.len())
        .map(|i| DefId {
            module: m,
            index: i as u32,
        })
        .filter(|d| matches!(p.def(*d).kind, DefKind::State(_)))
        .collect();
    for s in &states {
        ask.e.state(*s, StateView::Before);
    }
    usef_logic::frame(&mut ask.e, p, def, act, &states, &env);
    let after = ask.e.state(ask.rows, StateView::After);
    let mut aenv = env.clone();
    aenv.view = StateView::After;
    for t in act.then.iter().flatten() {
        let x = ask.e.ex(t, &aenv);
        ask.e.assume(None, x);
    }
    let is = ask.e.is_variant(&roles.result.ty, out, variant);
    ask.e.assume(None, is);

    let key = ask.key.clone();
    let opt_row = Ty::Optional(Box::new(ask.row.clone()));
    let given = Ty::Optional(Box::new(opt_row.clone()));
    let part = |ask: &mut Ask<'_>, fact: Fact, n: usize| -> Option<Sx> {
        let r = ask.value(&format!("some.ref{n}"), &key);
        let at = |m: &Sx| app("select", vec![m.clone(), r.clone()]);
        Some(match fact {
            Fact::Writes => {
                let w = at(&xs[roles.writes]);
                let has = ask.e.is_some(&given, w.clone());
                implies(has, eq(at(&after), ask.e.val(&given, w)))
            }
            Fact::Frame => {
                let w = at(&xs[roles.writes]);
                let has = ask.e.is_some(&given, w);
                implies(not(has), eq(at(&after), at(&before)))
            }
            Fact::Reads => {
                let x = at(&xs[roles.reads]);
                let has = ask.e.is_some(&given, x.clone());
                implies(has, eq(at(&before), ask.e.val(&given, x)))
            }
            Fact::Scans => {
                let i = ask.e.fresh_const("some.scan", a("Int"));
                let scans = xs[roles.scans].clone();
                let within = and(vec![
                    app(">=", vec![i.clone(), a("0")]),
                    app("<", vec![i.clone(), app("seq.len", vec![scans.clone()])]),
                ]);
                let scan = app("seq.nth", vec![scans, i]);
                let table = ask.e.field_of(&roles.scan_ty, scan.clone(), &roles.table)?;
                let filter = ask
                    .e
                    .field_of(&roles.scan_ty, scan.clone(), &roles.filter.0)?;
                let found = ask.e.field_of(&roles.scan_ty, scan, &roles.found)?;
                let c = ask.matches(&before, &r, &table, &filter, &roles.filter.1)?;
                implies(within, eq(c, app("select", vec![found, r])))
            }
            Fact::Nothing | Fact::Either { .. } => eq(at(&after), at(&before)),
        })
    };
    let goal = match fact {
        Fact::Either { reads, scans } => {
            let mut all = vec![
                part(&mut ask, Fact::Writes, 1)?,
                part(&mut ask, Fact::Frame, 2)?,
            ];
            if reads {
                all.push(part(&mut ask, Fact::Reads, 3)?);
            }
            if scans {
                all.push(part(&mut ask, Fact::Scans, 4)?);
            }
            let same = part(&mut ask, Fact::Nothing, 5)?;
            or(vec![same, and(all)])
        }
        f => part(&mut ask, f, 0)?,
    };
    Some(ask.script(goal))
}

/// What an action means: a commit, if its contract says so.
fn action(
    p: &Program,
    m: ModuleId,
    def: DefId,
    act: &hir::ActionDef,
    solver: &usef_solver::Solver,
) -> Result<Meaning, usef_solver::NotFound> {
    let name = p.qualified_name(def);
    let unclear = |why: &str| Ok(Meaning::Unclear(format!("`{name}` {why}")));
    let Some(mut ask) = Ask::new(p, m, false) else {
        return unclear("is of a module that doesn't keep its rows in one map state");
    };
    let key = ask.key.clone();
    let given = Ty::Map(
        Box::new(key.clone()),
        Box::new(Ty::Optional(Box::new(ask.row.clone()))),
    );
    let set = Ty::Set(Box::new(key));
    if !act.errors.is_empty() || act.needs.as_ref().is_some_and(|n| !n.is_empty()) {
        // each would be more for a caller to handle or to prove
        return unclear(
            "has errors or `needs` lines, which aren't read for an action that changes rows yet",
        );
    }
    let Some(result) = &act.result else {
        return unclear("gives no outcome to tell a commit from a conflict by");
    };
    let Some(cases) = variants(p, &ask.e, &result.ty) else {
        return unclear("gives an outcome that isn't a variant type");
    };
    let maps: Vec<usize> = (0..act.params.len())
        .filter(|&i| {
            let t = act.params[i].ty.clone();
            ask.same(&t, &given)
        })
        .collect();
    let lists: Vec<(usize, Ty)> = (0..act.params.len())
        .filter_map(|i| match ask.e.base(&act.params[i].ty) {
            Ty::List(t) => Some((i, *t)),
            _ => None,
        })
        .collect();
    let ([m0, m1], [(scans, scan_ty)], 3) = (maps.as_slice(), lists.as_slice(), act.params.len())
    else {
        return unclear(
            "doesn't take the rows read, the searches made and the rows to write (two maps from a ref to a row or none, and a list of searches)",
        );
    };
    let table_ty = ask.table_ty();
    let Some(fields) = record_fields(p, &ask.e, scan_ty) else {
        return unclear("takes searches that aren't records");
    };
    let mut table = None;
    let mut filter = None;
    let mut found = None;
    for (n, t) in &fields {
        if ask.same(t, &set) {
            found = Some(n.clone());
        } else if t.is_optional() {
            filter = Some((n.clone(), t.clone()));
        } else if table_ty.as_ref().is_some_and(|tt| ask.same(t, tt)) {
            table = Some(n.clone());
        }
    }
    let (Some(table), Some(filter), Some(found), 3) = (table, filter, found, fields.len()) else {
        return unclear(
            "takes searches that aren't a table, an optional filter and the refs found",
        );
    };
    let roles = |reads: usize, writes: usize| Roles {
        reads,
        scans: *scans,
        writes,
        scan_ty: scan_ty.clone(),
        table: table.clone(),
        filter: filter.clone(),
        found: found.clone(),
        result,
    };
    // Which map is written: the one some outcome is proven to apply.
    // Then, for each outcome, each promise on its own.
    let orders = [roles(*m0, *m1), roles(*m1, *m0)];
    let facts = [
        Fact::Writes,
        Fact::Nothing,
        Fact::Frame,
        Fact::Reads,
        Fact::Scans,
    ];
    let mut chosen = None;
    for (o, r) in orders.iter().enumerate() {
        let mut questions = Vec::new();
        for v in &cases {
            for f in facts {
                questions.push(question(|small| promise(p, m, def, act, r, v, f, small)));
            }
        }
        let answers = decide(questions, solver)?;
        if (0..cases.len()).any(|c| answers[c * facts.len()]) {
            chosen = Some((o, answers));
            break;
        }
    }
    let Some((order, answers)) = chosen else {
        return unclear("doesn't promise, for any outcome, that the rows to write are written");
    };
    let roles = &orders[order];
    let mut effects = Vec::new();
    for c in 0..cases.len() {
        let [writes, nothing, frame, reads, scans] =
            [0, 1, 2, 3, 4].map(|f| answers[c * facts.len() + f]);
        effects.push(if nothing {
            // also an outcome the contract rules out
            Effect::Nothing
        } else if writes && frame {
            Effect::Applied { reads, scans }
        } else if writes {
            Effect::Unframed
        } else {
            Effect::Unclear
        });
    }
    // an outcome that may or may not have applied the writes: as the
    // weakest outcome that does apply them
    let applied: Vec<(bool, bool)> = effects
        .iter()
        .filter_map(|e| match e {
            Effect::Applied { reads, scans } => Some((*reads, *scans)),
            _ => None,
        })
        .collect();
    if !applied.is_empty() {
        let reads = applied.iter().all(|x| x.0);
        let scans = applied.iter().all(|x| x.1);
        let either = Fact::Either { reads, scans };
        let open: Vec<usize> = (0..cases.len())
            .filter(|c| effects[*c] == Effect::Unclear)
            .collect();
        let answers = decide(
            open.iter()
                .map(|c| {
                    question(|small| promise(p, m, def, act, roles, &cases[*c], either, small))
                })
                .collect(),
            solver,
        )?;
        for (c, yes) in open.into_iter().zip(answers) {
            if yes {
                effects[c] = Effect::Either { reads, scans };
            }
        }
    }
    Ok(Meaning::Commit(Commit {
        reads: roles.reads,
        scans: roles.scans,
        writes: roles.writes,
        scan_table: roles.table.clone(),
        scan_filter: roles.filter.0.clone(),
        scan_found: roles.found.clone(),
        cases: cases
            .into_iter()
            .zip(effects)
            .map(|(variant, effect)| Case { variant, effect })
            .collect(),
    }))
}

/// What every function and action of a storage module means, from its
/// own contract.
pub fn storage(
    p: &Program,
    m: ModuleId,
    solver: &usef_solver::Solver,
) -> Result<Storage, usef_solver::NotFound> {
    let mut out = Storage::default();
    for (i, d) in p.module(m).defs.iter().enumerate() {
        let def = DefId {
            module: m,
            index: i as u32,
        };
        let meaning = match &d.kind {
            DefKind::Fn(f) if f.reads_state && d.is_pub => function(p, m, def, f, solver)?,
            DefKind::Action(act) if d.is_pub => action(p, m, def, act, solver)?,
            _ => continue,
        };
        out.fns.insert(def, meaning);
    }
    Ok(out)
}

/// The storage modules of a program: each one a store block names.
pub fn providers(p: &Program) -> Vec<ModuleId> {
    let mut out = Vec::new();
    for m in &p.modules {
        for d in &m.defs {
            if let DefKind::Store(s) = &d.kind
                && !out.contains(&s.provider)
            {
                out.push(s.provider);
            }
        }
    }
    out
}
