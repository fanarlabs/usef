//! Proving an action body against its contract.
//!
//! The body runs symbolically, one path at a time: each `if` splits the
//! run, and a path ends at a `return`. For each path the solver is asked
//! whether some input and state take that path and break the contract
//! (or one of the checks the code relies on, such as a cast). No answer
//! means the path keeps its contract; an answer is a counterexample,
//! shown as a step-by-step trace.
//!
//! What a path must do:
//!
//! - returning `err(e)`: some `fails` line fires, `e` is the first one
//!   that does, and no state changed;
//! - returning `ok(v)`: no `fails` line fires, state changed only where
//!   `changes` says, every `then` line holds with the result `v`, and the
//!   state after has its types and meets its module's rules.
//!
//! A read (`pub fn` with a body) returns exactly what its definition
//! says, at one step (see `prove/read.rs`).
//!
//! Each path is asked twice: first with collections of every size (a
//! proof there holds for every state), then with collections bounded as
//! in the logic core, which gives real counterexamples and proofs up to
//! the bound. `VERIFY.md` explains both.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use usef_diagnostics::{Code, Diagnostic};
use usef_hir::{self as hir, DefId, DefKind, ModuleId, Program, StateView, Ty, TypeBody};
use usef_logic::enc::{Enc, Env, Mode};
use usef_logic::sx::{self, Sx, a, and, app, eq, ite, not, or, sym};
use usef_span::{FileId, Span};

use crate::ir::{self, BinOp, ExprKind, Pattern, Prop, StmtKind, UnOp};

mod read;
mod steps;
use steps::has_params;

/// The code can't be verified as written.
pub const CANT_VERIFY: Code = Code("I0001");

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The most entries in each collection, for the bounded check.
    pub bound: usize,
    /// Try to prove each path for collections of every size first.
    pub unbounded: bool,
    /// Told how far each operation has got: its name, the paths
    /// answered, and how many there are.
    pub progress: Option<fn(&str, usize, usize)>,
    /// Verify only the operation with this name, when given.
    pub only: Option<&'static str>,
    /// Ask a check the solver couldn't decide again with other solver
    /// seeds. A proof found with any seed is a proof; turning this off
    /// only gives up sooner.
    pub retries: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            bound: 3,
            unbounded: true,
            progress: None,
            only: None,
            retries: true,
        }
    }
}

/// What the verifier found about one operation.
#[derive(Clone, Debug)]
pub struct Report {
    /// `Todos.add`.
    pub name: String,
    pub file: FileId,
    pub span: Span,
    pub verdict: Verdict,
    /// What the verdict takes on trust beyond the contract's own `trust`
    /// lines: assumptions about the runtime and the world, one line each.
    pub assumes: Vec<String>,
    /// How long checking it took.
    pub elapsed: std::time::Duration,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Every path keeps the contract. When `bounded` and `unexamined`
    /// are empty, for every state; otherwise `bounded` lists the paths
    /// proven only for states with up to `bound` entries in each
    /// collection, and `unexamined` the paths no such state reaches (a
    /// bigger one might).
    Proven {
        bound: usize,
        bounded: Vec<String>,
        unexamined: Vec<String>,
    },
    /// A path breaks the contract: what breaks, and the steps there.
    Counterexample {
        broken: Vec<String>,
        trace: Vec<String>,
    },
    /// Neither could be settled.
    Unknown { reason: String },
    /// Not checked in this version (an opaque read, or a rule about
    /// another module's changing state). Never a pass: the code may still
    /// break its contract.
    NotVerified { reason: String },
}

/// Verify every operation of an implementation.
pub fn verify(
    p: &Program,
    imp: &ir::Impl,
    source: &str,
    contract: &dyn Fn(FileId, Span) -> String,
    solver: &usef_solver::Solver,
    opts: Options,
) -> Result<(Vec<Report>, Vec<Diagnostic>), usef_solver::NotFound> {
    let mut diags = Vec::new();
    let mut aliases = HashMap::new();
    for (alias, stem) in &imp.imports {
        if stem == "runtime" {
            aliases.insert(alias.clone(), Alias::Runtime);
        } else if let Some(m) = module_by_file(p, stem) {
            aliases.insert(alias.clone(), Alias::Module(m));
        }
    }
    let Some(&Alias::Module(m)) = aliases.get(&imp.module) else {
        diags.push(
            Diagnostic::error(
                CANT_VERIFY,
                format!("`{}` doesn't name a contract module", imp.module),
            )
            .in_file(imp.file)
            .primary(imp.span, "here")
            .note("import the generated module file: `import * as Todos from \"./gen/todos.js\"`"),
        );
        return Ok((Vec::new(), diags));
    };
    let mut reports = Vec::new();
    for method in &imp.methods {
        if opts.only.is_some_and(|only| only != method.name) {
            continue;
        }
        let found = p
            .module(m)
            .defs
            .iter()
            .position(|d| d.name == method.name)
            .map(|i| DefId {
                module: m,
                index: i as u32,
            });
        let name = format!("{}.{}", p.module(m).name, method.name);
        let Some(def) = found else {
            diags.push(
                Diagnostic::error(
                    CANT_VERIFY,
                    format!("the contract has no operation `{name}`"),
                )
                .in_file(imp.file)
                .primary(method.span, "here"),
            );
            continue;
        };
        let mut assumes: Vec<String> = Vec::new();
        let started = std::time::Instant::now();
        let verdict = match &p.def(def).kind {
            DefKind::Fn(f) if f.body.is_none() => Verdict::NotVerified {
                reason: "an opaque function has no definition to check against".into(),
            },
            DefKind::Action(_) | DefKind::Fn(_) => {
                let v = Verifier {
                    p,
                    imp,
                    source,
                    contract,
                    method,
                    def,
                    aliases: &aliases,
                    opts,
                    assumed: RefCell::new(BTreeSet::new()),
                    unchecked: RefCell::new(BTreeSet::new()),
                    siblings: RefCell::new(Vec::new()),
                };
                let verdict = v.run(solver)?;
                assumes.extend(v.assumed.take());
                match verdict {
                    Ok(v) => v,
                    Err(mut d) => {
                        diags.append(&mut d);
                        continue;
                    }
                }
            }
            _ => {
                diags.push(
                    Diagnostic::error(
                        CANT_VERIFY,
                        format!("`{name}` isn't an action or a function"),
                    )
                    .in_file(imp.file)
                    .primary(method.span, "here"),
                );
                continue;
            }
        };
        reports.push(Report {
            name,
            file: imp.file,
            span: method.span,
            verdict,
            assumes,
            elapsed: started.elapsed(),
        });
    }
    Ok((reports, diags))
}

/// The contract module a generated file is for: `todos` is `Todos`.
fn module_by_file(p: &Program, stem: &str) -> Option<ModuleId> {
    p.modules
        .iter()
        .position(|m| {
            let last = m.path.rsplit('/').next().unwrap_or(&m.path);
            kebab(last) == stem
        })
        .map(|i| ModuleId(i as u32))
}

fn kebab(s: &str) -> String {
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                out.push('-');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// How a path is encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pass {
    /// Collections of up to the bound: exact, with real examples.
    Bounded,
    /// Collections of every size: only proofs count.
    Unbounded,
    /// Map states of exactly this size, exact: a replay.
    Pinned(usize),
}

/// The biggest state a replay builds.
const MAX_REPLAY: usize = 300;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alias {
    Runtime,
    Module(ModuleId),
}

struct Verifier<'a> {
    p: &'a Program,
    imp: &'a ir::Impl,
    source: &'a str,
    contract: &'a dyn Fn(FileId, Span) -> String,
    method: &'a ir::Method,
    def: DefId,
    aliases: &'a HashMap<String, Alias>,
    opts: Options,
    /// What the paths took on trust (see [`Report::assumes`]).
    assumed: RefCell<BTreeSet<String>>,
    /// Rules the paths couldn't check.
    unchecked: RefCell<BTreeSet<String>>,
    /// What the paths that return a result saw at their last action
    /// (see [`steps`]): a path that stops may rely on them.
    siblings: RefCell<Vec<steps::Sibling>>,
}

/// One path through the body, and what it must keep.
struct PathResult {
    /// The branches taken, in order.
    taken: Vec<bool>,
    script_pooled: String,
    script_relaxed: String,
    script_full: String,
    /// Each Id flag and its string.
    lazy: Vec<(Sx, Sx)>,
    /// The names of the goal flags and what each says.
    goals: Vec<(String, String)>,
    /// Terms to show in a trace, with how to show them.
    shows: Vec<Show>,
    /// The path condition alone, to tell an unreachable path: with plain
    /// names (a model shows it is reachable) and relaxed (no model shows
    /// it isn't).
    reach_script: (String, String),
    counts: bool,
    approx: Vec<String>,
    /// Facts under which `.scale` is exact, when it is the one loose part.
    exact_scales: Option<String>,
    /// Counts made outside quantifiers (without a bound), whose values
    /// say how big a state an example needs.
    ground_counts: Vec<Sx>,
    /// The whole numbers the code writes.
    numbers: Vec<usize>,
    what: String,
}

#[derive(Clone, Debug)]
struct Show {
    line: usize,
    text: String,
    term: Option<Sx>,
    /// For a map: its entries (present, key, value), shown as `{k: v}`.
    entries: Vec<(Sx, Sx, Sx)>,
}

impl Verifier<'_> {
    fn name(&self) -> String {
        self.p.qualified_name(self.def)
    }

    fn run(
        &self,
        solver: &usef_solver::Solver,
    ) -> Result<Result<Verdict, Vec<Diagnostic>>, usef_solver::NotFound> {
        // every path: run with a prefix of decisions, then try the other
        // side of each decision past it
        let mut todo: Vec<Vec<bool>> = vec![Vec::new()];
        let mut paths = Vec::new();
        while let Some(prefix) = todo.pop() {
            let r = match self.path(&prefix, Pass::Bounded) {
                Ok(r) => r,
                Err(d) => return Ok(Err(d)),
            };
            for i in prefix.len()..r.taken.len() {
                let mut alt = r.taken[..i].to_vec();
                alt.push(!r.taken[i]);
                todo.push(alt);
            }
            paths.push(r);
            if paths.len() > 64 {
                return Ok(Ok(Verdict::Unknown {
                    reason: "more than 64 paths".into(),
                }));
            }
        }
        paths.sort_by(|a, b| a.taken.cmp(&b.taken));
        // a path that stops may rely on what the paths that return saw:
        // those are all known now, so run the stopping ones again
        if !self.siblings.borrow().is_empty() {
            for r in paths.iter_mut() {
                if r.what.starts_with("the path that stops") {
                    *r = match self.path(&r.taken, Pass::Bounded) {
                        Ok(r) => r,
                        Err(d) => return Ok(Err(d)),
                    };
                }
            }
        }
        // code that only ever stops keeps every contract, and does nothing
        if paths
            .iter()
            .all(|r| r.what.starts_with("the path that stops"))
        {
            return Ok(Ok(Verdict::NotVerified {
                reason:
                    "every path stops with a defect, so the code never does what the contract says"
                        .into(),
            }));
        }
        let mut unexamined = Vec::new();
        let mut bounded = Vec::new();
        // the encodings without a bound, then every path's questions at
        // once (as many solvers as there are cores); the answers are then
        // read in path order, as if asked one by one
        let unbounded: Vec<Option<PathResult>> = paths
            .iter()
            .map(|r| {
                if self.opts.unbounded {
                    self.path(&r.taken, Pass::Unbounded).ok()
                } else {
                    None
                }
            })
            .collect();
        let (name, total, report) = (self.name(), paths.len(), self.opts.progress);
        let checked = check_paths(solver, &paths, &unbounded, self.opts.retries, &|done| {
            if let Some(f) = report {
                f(&name, done, total);
            }
        })?;
        if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
            eprintln!("{name}: every path checked");
        }
        // a counterexample on any path is the answer; failing that, the
        // first path left undecided
        let mut open: Option<Verdict> = None;
        for (r, outcome) in paths.iter().zip(checked) {
            let (size, answer, undecided) = match outcome {
                Checked::Proven => continue,
                Checked::Answered {
                    size,
                    answer,
                    undecided,
                } => (size, answer, undecided),
            };
            // the example without a bound may need a bigger state than
            // the bounded check has: replay the path, exactly, on one
            // that big; only a confirmed example is reported
            if matches!(answer, Answer::Holds | Answer::Unreachable) {
                // the size the example needs; without one (the check
                // without a bound timed out), the sizes the path's own
                // numbers name, such as a limit of 100
                let sizes: Vec<usize> = match size {
                    Some(n) => vec![n],
                    None if r.counts => size_hints(r, self.opts.bound),
                    None => Vec::new(),
                };
                if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
                    eprintln!("{}: replay sizes {sizes:?} (counts: {})", r.what, r.counts);
                }
                for n in sizes {
                    if n > self.opts.bound
                        && n <= MAX_REPLAY
                        && let Ok(big) = self.path(&r.taken, Pass::Pinned(n))
                        && let Some(Answer::Breaks { broken, trace }) = replay(solver, &big)?
                    {
                        return Ok(Ok(Verdict::Counterexample { broken, trace }));
                    }
                }
            }
            match answer {
                Answer::Holds => bounded.push(r.what.clone()),
                // no state within the bound reaches the path, so nothing
                // was examined there: with a check the solver left
                // undecided for bigger states, that is no pass
                Answer::Unreachable if undecided.is_some() => {
                    let check = undecided.unwrap_or_default();
                    open.get_or_insert(Verdict::Unknown {
                        reason: format!(
                            "{}: no state with up to {} entries gets here, and for bigger ones the solver couldn't decide: {check}",
                            r.what, self.opts.bound
                        ),
                    });
                }
                Answer::Unreachable => unexamined.push(r.what.clone()),
                Answer::Breaks { broken, trace } => {
                    return Ok(Ok(Verdict::Counterexample { broken, trace }));
                }
                Answer::Unknown(reason) => {
                    // say which check it is, when one is known: that
                    // is where to look
                    let reason = match undecided {
                        Some(check) => format!("{reason}: {check}"),
                        None => reason,
                    };
                    open.get_or_insert(Verdict::Unknown {
                        reason: format!("{}: {reason}", r.what),
                    });
                }
            }
        }
        if let Some(v) = open {
            return Ok(Ok(v));
        }
        let unchecked = self.unchecked.take();
        if !unchecked.is_empty() {
            let rules: Vec<String> = unchecked.into_iter().collect();
            return Ok(Ok(Verdict::NotVerified {
                reason: format!("every path holds, but not checked: {}", rules.join("; ")),
            }));
        }
        Ok(Ok(Verdict::Proven {
            bound: self.opts.bound,
            bounded,
            unexamined,
        }))
    }

    /// Run the body along the decisions given (and `true` past them).
    fn path(&self, decisions: &[bool], pass: Pass) -> Result<PathResult, Vec<Diagnostic>> {
        let p = self.p;
        let act = match &p.def(self.def).kind {
            DefKind::Action(act) => act,
            DefKind::Fn(f) => return self.read_path(f, decisions, pass),
            _ => unreachable!(),
        };
        let m = self.def.module;
        let (mut run, mut env, states) = self.begin(decisions, pass, &act.params)?;
        run.env = env.clone();

        // the body
        let flow = run.block(&self.method.body);
        if !run.diags.is_empty() {
            return Err(run.diags);
        }

        // the step the contract is checked at: on a path that returns a
        // result, the last action of a module that keeps this module's
        // state; or else the last call into one (the action changed
        // nothing, so it may as well have run whole there)
        let changed = match &flow {
            Flow::Return(V::Ok(_), _) => run.last_act(),
            _ => None,
        };
        if let Some(i) = changed {
            run.settle(i);
            run.unchanged_goals(0..i);
            if let Some(s) = run.sibling(i) {
                let mut known = self.siblings.borrow_mut();
                if !known.contains(&s) {
                    known.push(s);
                }
            }
        }
        // the contract's locals, `needs` and `on`, at that step; a call
        // local is what the code's own call gave
        let mut call_locals: Vec<(String, DefId, usize)> = Vec::new();
        // a call that failed on this path: its error is the action's
        let mut callee_failed: Option<(String, Sx, Ty, Span)> = None;
        for l in &act.locals {
            let Some(c) = l.calls else {
                let v = run.e.ex_as(&l.expr, &l.ty, &env);
                env.bind(&l.name, v, l.ty.clone());
                continue;
            };
            let made: Vec<usize> = (0..run.calls.len())
                .filter(|&i| run.calls[i].def == c)
                .collect();
            let callee = p.qualified_name(c);
            if made.len() > 1 {
                let at = line_of(self.source, run.calls[made[1]].span);
                run.goal(
                    format!(
                        "the code calls `{callee}` again at line {at}; the contract calls it once"
                    ),
                    a("false"),
                );
            }
            let v = match made.first() {
                Some(&i) => {
                    if let Some((x, t)) = &run.calls[i].failed {
                        callee_failed =
                            Some((callee.clone(), x.clone(), t.clone(), run.calls[i].span));
                    }
                    // with the contract's arguments, as they are at this step
                    if let hir::ExprKind::Call { args, .. } = &l.expr.kind
                        && let DefKind::Action(ca) = &p.def(c).kind
                    {
                        let mut same = Vec::new();
                        for ((a0, prm), x) in args.iter().zip(&ca.params).zip(&run.calls[i].args) {
                            let want = run.e.ex_as(a0, &prm.ty, &env);
                            same.push(eq(x.clone(), want));
                        }
                        let at = line_of(self.source, run.calls[i].span);
                        run.goal(
                            format!(
                                "the call to `{callee}` at line {at} has the contract's arguments"
                            ),
                            and(same),
                        );
                    }
                    if run.calls[i].failed.is_some() {
                        // it gave no result: nothing the contract says
                        // about one applies on this path
                        run.e.fresh_value(&l.name, &l.ty)
                    } else {
                        run.calls[i].result.clone()
                    }
                }
                None => run.e.fresh_value(&l.name, &l.ty),
            };
            call_locals.push((l.name.clone(), c, made.len()));
            env.bind(&l.name, v, l.ty.clone());
        }
        for c in act.needs.iter().flatten() {
            let x = run.e.ex(c, &env);
            run.e.assume(None, x);
        }
        let on = act.auto.as_ref().map(|auto| {
            let xs: Vec<Sx> = auto.on.iter().map(|c| run.e.ex(c, &env)).collect();
            and(xs)
        });
        let goals_from = run.goals.len();

        let (ret, ret_span) = match flow {
            Flow::Return(v, s) => (v, s),
            Flow::Throw(s) | Flow::Again(s) => {
                let again = matches!(flow, Flow::Again(_));
                let line = line_of(self.source, s);
                if again {
                    let n = run.acts.len();
                    run.unchanged_goals(0..n);
                } else {
                    run.stopped_goals();
                }
                // a call the contract itself makes must not be made
                // twice. A call it doesn't make, into a module that keeps
                // this module's state, is covered by the goal above: it
                // left what is stored as it was.
                let own_call = |c: &Called| {
                    act.locals.iter().any(|l| l.calls == Some(c.def))
                        || run.lines_in(c.def.module).is_empty()
                };
                if again && let Some(c) = run.calls.iter().find(|c| c.in_loop && own_call(c)) {
                    let at = line_of(self.source, c.span);
                    let callee = p.qualified_name(c.def);
                    run.goal(
                        format!("the code calls `{callee}` at line {at} and then tries again, so it may call it twice; the contract calls it once"),
                        a("false"),
                    );
                }
                let what = if again {
                    format!("the path that tries again at line {line}")
                } else {
                    format!("the path that stops with a defect at line {line}")
                };
                return self.finish(run, what);
            }
            Flow::Continue => {
                return Err(vec![run.error(
                    self.method.span,
                    "this path ends without returning `$.ok(...)` or `$.err(...)`".into(),
                )]);
            }
        };

        // what the contract asks of this outcome
        let fails = act.fails.as_deref().unwrap_or(&[]);
        let mut fires = Vec::new();
        for f in fails {
            let x = run.e.ex(f, &env);
            let some = run.e.is_some(&f.ty, x.clone());
            fires.push((some, x, f.ty.clone(), f.span));
        }
        // a call happens exactly when every `fails` line that doesn't use
        // its result has passed
        for (name, c, made) in &call_locals {
            let before: Vec<Sx> = fails
                .iter()
                .zip(&fires)
                .filter(|(f, _)| !uses_var(f, name))
                .map(|(_, (some, ..))| some.clone())
                .collect();
            let callee = p.qualified_name(*c);
            if *made > 0 {
                run.goal(
                    format!("`{callee}` is called only once the `fails` lines that don't use `{name}` have passed"),
                    not(or(before)),
                );
            } else {
                run.goal(
                    format!("`{callee}` is called whenever the `fails` lines that don't use `{name}` pass"),
                    or(before),
                );
            }
        }
        let what;
        match ret {
            V::Err(err) => {
                what = format!(
                    "the path returning an error at line {}",
                    line_of(self.source, ret_span)
                );
                let (eterm, ety) = match *err {
                    V::T(x, t) => (x, t),
                    _ => {
                        return Err(vec![
                            run.error(ret_span, "`$.err` needs a contract error".into()),
                        ]);
                    }
                };
                // the first line that fires is this error
                let mut alts = Vec::new();
                if let Some((callee, cx, cty, at)) = &callee_failed {
                    let line = line_of(self.source, *at);
                    let same = if run.e.base(cty) == run.e.base(&ety) {
                        eq(eterm.clone(), cx.clone())
                    } else {
                        a("false")
                    };
                    run.goal(
                        format!("`{callee}` failed at line {line}, so the action fails with that same error"),
                        same,
                    );
                }
                let fires_own: &[(Sx, Sx, Ty, Span)] =
                    if callee_failed.is_some() { &[] } else { &fires };
                for (i, (some, x, fty, _)) in fires_own.iter().enumerate() {
                    let inner = fty.non_null().clone();
                    if run.e.base(&inner) != run.e.base(&ety) {
                        continue;
                    }
                    let mut c: Vec<Sx> = fires[..i].iter().map(|f| not(f.0.clone())).collect();
                    c.push(some.clone());
                    let val = run.e.val(fty, x.clone());
                    c.push(eq(val, eterm.clone()));
                    alts.push(and(c));
                }
                let ename = type_name(p, &ety);
                if callee_failed.is_none() {
                    run.goal(
                        format!("`{ename}` is the error of the first `fails` line that fires"),
                        or(alts),
                    );
                }
                let n = run.acts.len();
                run.unchanged_goals(0..n);
                for s in &states {
                    let now = run.stores[s].clone();
                    let before = run.e.state(*s, StateView::Before);
                    run.goal(
                        format!("a failed action leaves `{}` unchanged", p.def(*s).name),
                        eq(now, before),
                    );
                }
            }
            V::Ok(val) => {
                what = format!(
                    "the path succeeding at line {}",
                    line_of(self.source, ret_span)
                );
                if let Some((callee, _, _, at)) = &callee_failed {
                    let line = line_of(self.source, *at);
                    run.goal(
                        format!("`{callee}` failed at line {line}, so the action fails with its error instead of succeeding"),
                        a("false"),
                    );
                }
                for (some, _, _, span) in &fires {
                    let text = self.contract_text(*span);
                    run.goal(
                        format!("`fails` line `{text}` doesn't fire"),
                        not(some.clone()),
                    );
                }
                // the result
                let mut aenv = env.clone();
                if let Some(r) = &act.result {
                    let x = run.term_of(*val, &r.ty, ret_span, "the result");
                    aenv.bind(&r.name, x, r.ty.clone());
                }
                // the states after, where another module keeps them
                if let Some(i) = changed {
                    run.witness(act, i, &aenv);
                }
                // the frame of `changes`
                for s in &states {
                    let now = run.stores[s].clone();
                    let allowed = run.frame(act, *s, &now, &aenv);
                    if let Some(x) = allowed {
                        run.goal(
                            format!("`{}` changes only where `changes` says", p.def(*s).name),
                            x,
                        );
                    }
                }
                // the after state
                for s in &states {
                    let now = run.stores[s].clone();
                    run.e.set_state(*s, StateView::After, now);
                }
                aenv.view = StateView::After;
                for t in act.then.iter().flatten() {
                    let x = run.e.ex(t, &aenv);
                    let text = self.contract_text(t.span);
                    run.goal(format!("`then` line `{text}` holds"), x);
                }
                for s in &states {
                    let now = run.stores[s].clone();
                    let ty = match &p.def(*s).kind {
                        DefKind::State(d) => d.ty.clone(),
                        _ => continue,
                    };
                    // a stored state had its type at the step, so only
                    // the entries that differ after can break it
                    let inv = match run.e.base(&ty) {
                        Ty::Map(kt, vt)
                            if run.stored.contains(s)
                                && run.witnessed
                                && !run.whole.contains(s) =>
                        {
                            let opt = Ty::Optional(vt);
                            let writes: Vec<(Sx, Sx)> = run
                                .written
                                .iter()
                                .filter(|(st, _, _)| st == s)
                                .map(|(_, k, v)| (k.clone(), v.clone()))
                                .collect();
                            let mut parts = Vec::new();
                            for (k, v) in writes {
                                parts.push(run.e.inv_goal(&kt, k, &aenv));
                                parts.push(run.e.inv_goal(&opt, v, &aenv));
                            }
                            and(parts)
                        }
                        _ => run.e.inv_goal(&ty, now, &aenv),
                    };
                    run.goal(
                        format!("every value in `{}` has its type after", p.def(*s).name),
                        inv,
                    );
                }
                for d in &p.module(m).defs {
                    if let DefKind::Rule(r) = &d.kind {
                        // a rule about later states is kept by the
                        // automatic actions, not by one action's step
                        if mentions_eventually(&r.expr) {
                            continue;
                        }
                        // a rule that compares stored values with what an
                        // outside module says now (`Clock.now()`) can break
                        // while nobody acts, so one action can't keep it
                        if let Some(f) = reads_outside(p, m, &r.expr) {
                            self.unchecked.borrow_mut().insert(format!(
                                "rule `{}` reads `{f}()`, which other requests and time change without any action",
                                d.name
                            ));
                            continue;
                        }
                        let x = run.e.ex(&r.expr, &aenv);
                        run.goal(format!("rule `{}` holds after", d.name), x);
                    }
                }
            }
            _ => {
                return Err(vec![run.error(
                    ret_span,
                    "an action returns `$.ok(...)` or `$.err(...)`".into(),
                )]);
            }
        }
        if !run.diags.is_empty() {
            return Err(run.diags);
        }

        // auto actions: the `on` facts, at the step
        if let Some(on) = on {
            if changed.is_some() {
                run.goal(
                    "the `on` facts hold where the action changes its state".into(),
                    on,
                );
            } else {
                // nothing changed: fine where `on` no longer holds, since the
                // automatic action then has nothing to do
                for g in &mut run.goals[goals_from..] {
                    g.1 = sx::implies(on.clone(), g.1.clone());
                }
            }
        }
        self.finish(run, what)
    }

    /// A run at the start of the body: the encoder for the pass, the
    /// inputs named as the code names them, and the module's states.
    fn begin(
        &self,
        decisions: &[bool],
        pass: Pass,
        params: &[hir::Param],
    ) -> Result<(Run<'_, '_>, Env, Vec<DefId>), Vec<Diagnostic>> {
        let p = self.p;
        let m = self.def.module;
        let mut e = match pass {
            Pass::Bounded => Enc::new(p, self.opts.bound),
            Pass::Unbounded => Enc::new_unbounded(p),
            Pass::Pinned(n) => Enc::new_pinned(p, n),
        };
        e.sure_examples = !matches!(pass, Pass::Unbounded);
        e.acting = Some(m);
        let mut env = Env::new(m, StateView::Before);
        let name = p.qualified_name(self.def);

        // the module's states, before
        let states: Vec<DefId> = (0..p.module(m).defs.len())
            .map(|i| DefId {
                module: m,
                index: i as u32,
            })
            .filter(|d| matches!(p.def(*d).kind, DefKind::State(_)))
            .collect();
        let mut stores = HashMap::new();
        for s in &states {
            let t = e.state(*s, StateView::Before);
            stores.insert(*s, t);
        }
        let lines = steps::store_lines(p, m);
        let stored: Vec<DefId> = lines
            .iter()
            .filter_map(|l| match &p.def(*l).kind {
                DefKind::Store(s) => Some(s.state),
                _ => None,
            })
            .collect();

        let mut run = Run {
            v: self,
            e,
            env: Env::new(m, StateView::Before),
            vars: Vec::new(),
            ctx: self.method.params.first().cloned().unwrap_or_default(),
            decisions: decisions.to_vec(),
            taken: Vec::new(),
            path: Vec::new(),
            goals: Vec::new(),
            goal_marks: Vec::new(),
            targs: Vec::new(),
            shows: Vec::new(),
            stores,
            fresh: 0,
            diags: Vec::new(),
            lines,
            stored,
            stepped: false,
            acts: Vec::new(),
            witnessed: false,
            whole: Vec::new(),
            loop_mark: None,
            each: None,
            fills: Vec::new(),
            loop_entered: Vec::new(),
            depth: 0,
            returns: None,
            numbers: Vec::new(),
            written: Vec::new(),
            typed: Vec::new(),
            calls: Vec::new(),
        };

        // inputs: the contract's parameters, named as the code names them
        if self.method.params.len() != params.len() + 1 {
            return Err(vec![run.error(
                self.method.span,
                format!("`{name}` takes ctx and {} parameter(s)", params.len()),
            )]);
        }
        for (prm, code_name) in params.iter().zip(&self.method.params[1..]) {
            let x = run
                .e
                .declare_value(&format!("{name}.{}", prm.name), &prm.ty);
            let inv = run.e.inv(&prm.ty, x.clone(), &env);
            let l = run.e.label(self.def, format!("the type of `{}`", prm.name));
            run.e.assume(Some(l), inv);
            env.bind(&prm.name, x.clone(), prm.ty.clone());
            run.vars.push(Var {
                name: code_name.clone(),
                val: V::T(x.clone(), prm.ty.clone()),
                mutable: false,
            });
            run.shows.push(Show {
                line: 0,
                text: format!("input `{}`", prm.name),
                term: Some(x),
                entries: Vec::new(),
            });
        }
        for s in &states {
            // a state kept in a storage module is read anew at each call
            if run.stored.contains(s) {
                continue;
            }
            let t = run.stores[s].clone();
            let entries: Vec<(Sx, Sx, Sx)> = run
                .e
                .entries_of(&t)
                .unwrap_or_default()
                .into_iter()
                .map(|(p, k, v)| (p, k, v.unwrap_or(a("true"))))
                .collect();
            run.shows.push(Show {
                line: 0,
                text: format!("state `{}` when the request starts", p.def(*s).name),
                term: if entries.is_empty() { Some(t) } else { None },
                entries,
            });
        }
        Ok((run, env, states))
    }

    /// The queries for a path that has run.
    fn finish(&self, mut run: Run<'_, '_>, what: String) -> Result<PathResult, Vec<Diagnostic>> {
        if !run.diags.is_empty() {
            return Err(run.diags);
        }
        // the queries
        run.e.close();
        let path_conds = run.path.clone();
        // where each decision is among the facts (one that is plainly
        // true is not written)
        let mut cond_at: Vec<Option<usize>> = Vec::new();
        for c in &path_conds {
            let at = run.e.assert_count();
            run.e.assume(None, c.clone());
            cond_at.push((run.e.assert_count() > at).then_some(at));
        }
        // A replay (a pinned state) reads only the relaxed script, and
        // only when nothing is encoded loosely and no id is pooled (see
        // [`replay`]): build no more than it reads.
        let replay_only = run.e.pinned.is_some();
        let unused = replay_only
            && (!run.e.lazy.is_empty() || {
                run.e.extra_terms = run.goals.iter().map(|(_, x)| x.clone()).collect();
                !run.e.loose().is_empty()
            });
        let script = |e: &usef_logic::enc::Enc, mode: Mode| -> String {
            let used = matches!(mode, Mode::Relaxed) || !replay_only;
            if used && !unused {
                e.script(mode).0
            } else {
                String::new()
            }
        };
        // relaxed: "unreachable" is then final, and a path it can't rule
        // out is simply checked
        let reach = (script(&run.e, Mode::Pooled), script(&run.e, Mode::Relaxed));
        let mut goals = Vec::new();
        let mut flags = Vec::new();
        for (i, (text, x)) in run.goals.iter().enumerate() {
            let g = sym(&format!("goal!{i}"));
            flags.push(g.clone());
            goals.push((g.to_string(), text.clone()));
            let _ = x;
        }
        let decl: String = run
            .goals
            .iter()
            .enumerate()
            .map(|(i, (text, x))| {
                format!(
                    "; @{} {}\n(declare-const {} Bool)\n(assert (= {} {x}))\n",
                    match run.goal_marks.get(i) {
                        Some((facts, conds)) => format!(
                            "{facts}:{}",
                            cond_at
                                .iter()
                                .take(*conds)
                                .flatten()
                                .map(|n| n.to_string())
                                .collect::<Vec<_>>()
                                .join(",")
                        ),
                        None => "all:".to_string(),
                    },
                    text.replace('\n', " "),
                    sym(&format!("goal!{i}")),
                    sym(&format!("goal!{i}"))
                )
            })
            .collect();
        let negated = format!(
            "; @asserts {}\n(assert {})\n",
            run.e.assert_count(),
            not(and(flags))
        );
        let finish = |s: String| -> String {
            // the goals go before the check
            let at = s.find("(check-sat)").unwrap_or(s.len());
            format!("{}{decl}{negated}{}", &s[..at], &s[at..])
        };
        // the goals decide which trusted lemmas are needed too
        run.e.extra_terms = run.goals.iter().map(|(_, x)| x.clone()).collect();
        let pooled = script(&run.e, Mode::Pooled);
        let relaxed = script(&run.e, Mode::Relaxed);
        let full = script(&run.e, Mode::Full);
        let approx = run.e.loose();
        let exact_scales = run.e.exact_scales().map(|xs| {
            xs.iter()
                .map(|x| format!("(assert {x})\n"))
                .collect::<String>()
        });
        Ok(PathResult {
            taken: run.taken.clone(),
            script_pooled: finish(pooled),
            script_relaxed: finish(relaxed),
            script_full: finish(full),
            lazy: run.e.lazy.clone(),
            goals,
            shows: run.shows.clone(),
            reach_script: reach,
            counts: run.e.counts,
            approx,
            exact_scales,
            ground_counts: run.e.ground_counts().to_vec(),
            numbers: run.numbers.clone(),
            what,
        })
    }

    fn contract_text(&self, span: Span) -> String {
        let file = self.p.module(self.def.module).file;
        let text = (self.contract)(file, span);
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }
}

fn line_of(source: &str, span: Span) -> usize {
    source[..(span.start as usize).min(source.len())]
        .matches('\n')
        .count()
        + 1
}

fn type_name(p: &Program, t: &Ty) -> String {
    match t {
        Ty::Named { def, .. } => p.def(*def).name.clone(),
        other => format!("{other:?}"),
    }
}

// ---- running a body

#[derive(Clone, Debug)]
enum V {
    T(Sx, Ty),
    Null,
    Undef,
    Ctx,
    CtxMod(ModuleId),
    Store(DefId),
    Ns(Alias),
    /// A collection as items: guard, key (for entries), element. With no
    /// bound, one item over a bound variable (and its sort) stands for
    /// every element.
    Items(Vec<Item>, ItemsKind, Option<(Sx, Sx)>),
    Lambda(Vec<Pattern>, Box<ir::Expr>),
    Ok(Box<V>),
    Err(Box<V>),
    /// `x._tag` of a contract variant value: the value and its type.
    VariantTag(Sx, Ty),
}

#[derive(Clone, Debug)]
struct Item {
    guard: Sx,
    key: Option<Sx>,
    elem: Sx,
}

#[derive(Clone, Debug)]
enum ItemsKind {
    /// `[key, value]` pairs of a map.
    Entries(Ty, Ty),
    /// Elements of a type.
    Of(Ty),
}

struct Var {
    name: String,
    val: V,
    mutable: bool,
}

enum Flow {
    Continue,
    Return(V, Span),
    /// `throw`: the request stops with a defect.
    Throw(Span),
    /// The end of a `while (true)` body: the loop runs again.
    Again(Span),
}

struct Run<'v, 'a> {
    v: &'v Verifier<'a>,
    e: Enc<'a>,
    /// The contract's names, for expressions the encoder evaluates.
    env: Env,
    vars: Vec<Var>,
    ctx: String,
    decisions: Vec<bool>,
    taken: Vec<bool>,
    path: Vec<Sx>,
    goals: Vec<(String, Sx)>,
    /// For each goal, how many facts were known when it was raised, and
    /// how many decisions the path had made.
    goal_marks: Vec<(usize, usize)>,
    /// The type arguments written at the call being read.
    targs: Vec<ir::TypeRef>,
    shows: Vec<Show>,
    /// Each state of the module, as the code has left it so far.
    stores: HashMap<DefId, Sx>,
    fresh: usize,
    diags: Vec<Diagnostic>,
    /// The module's store lines, and the states they keep elsewhere.
    lines: Vec<DefId>,
    stored: Vec<DefId>,
    /// A call read or changed a module that keeps a state of this one.
    stepped: bool,
    /// The calls to other modules' actions, in order (see [`steps`]).
    acts: Vec<steps::Act>,
    /// The states after were built from the contract's `then` lines.
    witnessed: bool,
    /// States that a `then` line gives whole.
    whole: Vec<DefId>,
    /// Inside a `while (true)`: how many variables were declared outside.
    loop_mark: Option<usize>,
    /// Inside a `for`: the element it is at.
    each: Option<read::Each>,
    /// Inside a `for` over elements of any number: the entries its body
    /// sets in maps declared outside (variable, key, value),
    fills: Vec<(usize, Sx, Sx)>,
    /// and the modules its body reads, each at a moment of its own.
    loop_entered: Vec<ModuleId>,
    /// Inside a helper function of the file: how deep, and the type it
    /// returns.
    depth: usize,
    returns: Option<Ty>,
    /// The whole numbers the code writes, as sizes worth a replay.
    numbers: Vec<usize>,
    /// The entries the states after differ in from the states before:
    /// state, key, and the value there (an option).
    written: Vec<(DefId, Sx, Sx)>,
    /// Values whose type's facts are goals already (records the code
    /// built), so they hold wherever the path keeps its contract.
    typed: Vec<Sx>,
    /// Calls to another module's action, in order.
    calls: Vec<Called>,
}

/// A called action's module at the call: its states as they are there,
/// and what to put back once its contract has been read.
struct CalleeAt {
    states: Vec<DefId>,
    held: Vec<(DefId, Option<Sx>)>,
    acting: Option<ModuleId>,
    /// Names the call, so that the states after it are its own.
    name: String,
}

/// A call the code made to another module's action.
struct Called {
    def: DefId,
    args: Vec<Sx>,
    result: Sx,
    /// The error it failed with, on a path where it fails.
    failed: Option<(Sx, Ty)>,
    span: Span,
    /// Made inside `while (true)`, so trying again makes it again.
    in_loop: bool,
}

impl<'a> Run<'_, 'a> {
    fn error(&self, span: Span, msg: String) -> Diagnostic {
        Diagnostic::error(CANT_VERIFY, msg)
            .in_file(self.v.imp.file)
            .primary(span, "here")
    }

    fn fail(&mut self, span: Span, msg: impl Into<String>) -> V {
        let d = self.error(span, msg.into());
        self.diags.push(d);
        V::Undef
    }

    fn goal(&mut self, text: String, x: Sx) {
        self.goals.push((text, x));
        self.goal_marks
            .push((self.e.assert_count(), self.path.len()));
    }

    fn line(&self, span: Span) -> usize {
        line_of(self.v.source, span)
    }

    fn show(&mut self, span: Span, text: String, term: Option<Sx>) {
        let line = self.line(span);
        self.shows.push(Show {
            line,
            text,
            term,
            entries: Vec::new(),
        });
    }

    /// A variable known not to be null: its value without the option.
    fn narrow(&mut self, name: &str) {
        let Some(i) = self.vars.iter().rposition(|v| v.name == name) else {
            return;
        };
        if let V::T(x, t) = &self.vars[i].val
            && let Ty::Optional(inner) = self.e.base(t)
        {
            let t = t.clone();
            let x = x.clone();
            let v = self.e.val(&t, x);
            self.vars[i].val = V::T(v, *inner);
        }
    }

    fn lookup(&self, name: &str) -> Option<&V> {
        self.vars
            .iter()
            .rev()
            .find(|v| v.name == name)
            .map(|v| &v.val)
    }

    // ---- statements

    fn block(&mut self, stmts: &[ir::Stmt]) -> Flow {
        let mark = self.vars.len();
        for s in stmts {
            let f = self.stmt(s);
            if !matches!(f, Flow::Continue) {
                self.vars.truncate(mark);
                return f;
            }
            if !self.diags.is_empty() {
                break;
            }
        }
        self.vars.truncate(mark);
        Flow::Continue
    }

    fn stmt(&mut self, s: &ir::Stmt) -> Flow {
        match &s.kind {
            StmtKind::Let {
                name,
                ty,
                value,
                mutable,
            } => {
                let want = ty.as_ref().and_then(|t| self.resolve(t));
                let v = self.eval(value, want.as_ref(), true);
                let v = match (&v, &want) {
                    (V::T(x, t), Some(w)) => {
                        let x = self.e.coerce(x.clone(), t, w);
                        V::T(x, w.clone())
                    }
                    (V::Null, Some(w)) => {
                        let n = self.e.none(w);
                        V::T(n, w.clone())
                    }
                    _ => v,
                };
                if let V::T(x, _) = &v {
                    self.show(s.span, format!("`{name}` is"), Some(x.clone()));
                }
                self.vars.push(Var {
                    name: name.clone(),
                    val: v,
                    mutable: *mutable,
                });
                Flow::Continue
            }
            StmtKind::Assign { name, value } => {
                let Some(i) = self.vars.iter().rposition(|v| &v.name == name) else {
                    self.fail(s.span, format!("`{name}` isn't declared here"));
                    return Flow::Continue;
                };
                if !self.vars[i].mutable {
                    self.fail(s.span, format!("`{name}` is a const"));
                    return Flow::Continue;
                }
                if self.loop_mark.is_some_and(|m| i < m) {
                    self.fail(
                        s.span,
                        format!("changing `{name}`, declared outside the loop, is checked in a later version"),
                    );
                    return Flow::Continue;
                }
                let want = match &self.vars[i].val {
                    V::T(_, t) => Some(t.clone()),
                    _ => None,
                };
                let v = self.eval(value, want.as_ref(), true);
                let v = match (v, &want) {
                    (V::T(x, t), Some(w)) => V::T(self.e.coerce(x, &t, w), w.clone()),
                    (V::Null, Some(w)) => V::T(self.e.none(w), w.clone()),
                    (v, _) => v,
                };
                if let V::T(x, _) = &v {
                    self.show(s.span, format!("`{name}` becomes"), Some(x.clone()));
                }
                self.vars[i].val = v;
                Flow::Continue
            }
            StmtKind::If { cond, then, els } => {
                let c = self.eval(cond, Some(&Ty::Bool), false);
                let c = match c {
                    V::T(x, t) if matches!(self.e.base(&t), Ty::Bool) => x,
                    V::Undef => return Flow::Continue,
                    _ => {
                        self.fail(cond.span, "a condition must be a boolean (compare with `=== null` instead of testing a value)");
                        return Flow::Continue;
                    }
                };
                // a condition the code fixes (a transaction's outcome on
                // this path) takes its side without a split
                if c == a("true") || c == a("false") {
                    let go = c == a("true");
                    return if go {
                        self.block(then)
                    } else {
                        self.block(els)
                    };
                }
                let i = self.taken.len();
                let go = self.decisions.get(i).copied().unwrap_or(true);
                self.taken.push(go);
                let text = self.v.source[cond.span.range()].to_string();
                self.show(s.span, format!("`{text}` is {go}"), None);
                self.path.push(if go { c } else { not(c) });
                // `x === null` false (or `x !== null` true): from here on
                // this path knows `x` holds a value, as TypeScript does
                if let Some((name, null_if_true)) = null_test(cond)
                    && go != null_if_true
                {
                    self.narrow(&name);
                }
                if go {
                    self.block(then)
                } else {
                    self.block(els)
                }
            }
            StmtKind::Return(x) => {
                let want = self.returns.clone();
                let v = self.eval(x, want.as_ref(), true);
                match &v {
                    V::Ok(inner) => {
                        let t = match &**inner {
                            V::T(x, _) => Some(x.clone()),
                            _ => None,
                        };
                        self.show(s.span, "returns ok".into(), t);
                    }
                    V::Err(inner) => {
                        let t = match &**inner {
                            V::T(x, _) => Some(x.clone()),
                            _ => None,
                        };
                        self.show(s.span, "returns the error".into(), t);
                    }
                    _ => {}
                }
                Flow::Return(v, s.span)
            }
            StmtKind::Expr(x) => {
                let _ = self.eval(x, None, true);
                Flow::Continue
            }
            StmtKind::Loop(body) => {
                if self.loop_mark.is_some() {
                    self.fail(s.span, "a loop inside a loop is checked in a later version");
                    return Flow::Continue;
                }
                // once: every storage call reads a new step, so the next
                // time round starts like this one (nothing declared
                // outside changes), and a path that reaches the end of the
                // body is the same as one that starts it again
                self.loop_mark = Some(self.vars.len());
                let f = self.block(body);
                self.loop_mark = None;
                match f {
                    Flow::Continue => {
                        self.show(s.span, "the loop runs again".into(), None);
                        Flow::Again(s.span)
                    }
                    other => other,
                }
            }
            StmtKind::ForOf { name, iter, body } => self.for_each(name, iter, body, s.span),
            StmtKind::Throw(_) => {
                self.show(s.span, "stops with a defect".into(), None);
                Flow::Throw(s.span)
            }
        }
    }

    // ---- types as written

    fn resolve(&mut self, t: &ir::TypeRef) -> Option<Ty> {
        let base = match t.path.as_slice() {
            [ns, name] => match self.v.aliases.get(ns) {
                Some(Alias::Module(m)) => {
                    let i = self
                        .v
                        .p
                        .module(*m)
                        .defs
                        .iter()
                        .position(|d| &d.name == name);
                    i.map(|i| Ty::Named {
                        def: DefId {
                            module: *m,
                            index: i as u32,
                        },
                        args: Vec::new(),
                    })
                }
                Some(Alias::Runtime) => match name.as_str() {
                    "Id" => Some(Ty::Id),
                    "Time" => Some(Ty::Time),
                    "Duration" => Some(Ty::Duration),
                    _ => None,
                },
                None => None,
            },
            [n] => match (n.as_str(), t.args.as_slice()) {
                ("string", []) => Some(Ty::String),
                ("boolean", []) => Some(Ty::Bool),
                ("number" | "bigint", []) => Some(Ty::Int),
                ("Map" | "ReadonlyMap", [k, v]) => {
                    let (k, v) = (self.resolve(k)?, self.resolve(v)?);
                    Some(Ty::Map(Box::new(k), Box::new(v)))
                }
                ("Set" | "ReadonlySet", [e]) => {
                    let e = self.resolve(e)?;
                    Some(Ty::Set(Box::new(e)))
                }
                ("Array" | "ReadonlyArray", [e]) => {
                    let e = self.resolve(e)?;
                    Some(Ty::List(Box::new(e)))
                }
                _ => None,
            },
            _ => None,
        };
        let Some(base) = base else {
            let text = self.v.source[t.span.range()].to_string();
            self.fail(
                t.span,
                format!("the verifier doesn't know the type `{text}`"),
            );
            return None;
        };
        Some(if t.nullable {
            Ty::Optional(Box::new(base))
        } else {
            base
        })
    }

    // ---- values into contract terms

    /// A value as a term of type `want`, with a check where the code's
    /// type promises less than `want` needs.
    fn term_of(&mut self, v: V, want: &Ty, span: Span, what: &str) -> Sx {
        match v {
            V::T(x, t) => self.e.coerce(x, &t, want),
            V::Null => {
                if matches!(self.e.base(want), Ty::Optional(_)) {
                    self.e.none(want)
                } else {
                    self.fail(span, format!("{what} can't be null"));
                    a("false")
                }
            }
            V::Undef if !self.diags.is_empty() => a("false"),
            _ => {
                self.fail(span, format!("{what} isn't a contract value"));
                a("false")
            }
        }
    }

    /// Bind values for an expression the encoder evaluates.
    fn bind(&mut self, x: Sx, ty: &Ty) -> hir::Expr {
        self.fresh += 1;
        let name = format!("%v{}", self.fresh);
        self.env.bind(&name, x, ty.clone());
        hir::Expr {
            kind: hir::ExprKind::Var(name),
            ty: ty.clone(),
            span: Span::at(0),
        }
    }

    // ---- expressions

    fn eval(&mut self, x: &ir::Expr, want: Option<&Ty>, effects: bool) -> V {
        let span = x.span;
        match &x.kind {
            ExprKind::Null => V::Null,
            ExprKind::Undefined => V::Undef,
            ExprKind::Bool(b) => V::T(a(if *b { "true" } else { "false" }), Ty::Bool),
            ExprKind::Number(n) | ExprKind::BigInt(n) => {
                if let Ok(k) = n.parse::<usize>()
                    && !self.numbers.contains(&k)
                {
                    self.numbers.push(k);
                }
                let t = match want {
                    Some(w) if matches!(self.e.base(w), Ty::Int) => w.clone(),
                    _ => Ty::Int,
                };
                let lit = if let Some(rest) = n.strip_prefix('-') {
                    app("-", vec![a(rest)])
                } else {
                    a(n.clone())
                };
                V::T(lit, t)
            }
            ExprKind::String(s) => V::T(sx::string(s), Ty::String),
            ExprKind::Var(n) => {
                if n == &self.ctx {
                    return V::Ctx;
                }
                if let Some(v) = self.lookup(n) {
                    return v.clone();
                }
                if let Some(al) = self.v.aliases.get(n) {
                    return V::Ns(*al);
                }
                self.fail(span, format!("`{n}` isn't known here"))
            }
            ExprKind::Field {
                expr,
                name,
                optional,
            } => {
                let base = self.eval(expr, None, effects);
                self.field(base, name, *optional, span)
            }
            ExprKind::Index { expr, index } => {
                let base = self.eval(expr, None, effects);
                let i = self.eval(index, Some(&Ty::Int), false);
                let (V::T(x, t), V::T(i, _)) = (base, i) else {
                    return self.fail(span, "`a[i]` reads a list at a whole number");
                };
                let Ty::List(et) = self.e.base(&t) else {
                    return self.fail(span, "`a[i]` reads a list");
                };
                // a list written out, read at a written position
                if let Some(es) = sx::written_list(&x)
                    && let Some(n) = i.to_string().parse::<usize>().ok()
                    && n < es.len()
                {
                    return V::T(es[n].clone(), *et);
                }
                let text = self.v.source[span.range()].to_string();
                let line = self.line(span);
                let inside = and(vec![
                    app("<=", vec![a("0"), i.clone()]),
                    app("<", vec![i.clone(), app("seq.len", vec![x.clone()])]),
                ]);
                self.goal(
                    format!("`{text}` at line {line} reads inside the list"),
                    inside,
                );
                V::T(app("seq.nth", vec![x, i]), *et)
            }
            ExprKind::Unary { op, expr } => {
                let v = self.eval(expr, None, effects);
                match (op, v) {
                    (UnOp::Not, V::T(x, t)) if matches!(self.e.base(&t), Ty::Bool) => {
                        V::T(not(x), Ty::Bool)
                    }
                    (UnOp::Neg, V::T(x, t)) if is_num(&self.e.base(&t)) => {
                        V::T(app("-", vec![x]), Ty::Int)
                    }
                    _ => self.fail(span, "this operator works on booleans and numbers"),
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, want, effects, span),
            ExprKind::Cond { cond, then, els } => {
                let c = self.eval(cond, Some(&Ty::Bool), false);
                let t = self.eval(then, want, false);
                let f = self.eval(els, want, false);
                let V::T(c, _) = c else {
                    return self.fail(span, "a condition must be a boolean");
                };
                let ty = match (&t, &f, want) {
                    (_, _, Some(w)) => w.clone(),
                    (V::T(_, ty), _, _) => ty.clone(),
                    (_, V::T(_, ty), _) => ty.clone(),
                    _ => return self.fail(span, "`?:` needs typed values"),
                };
                let tt = self.term_of(t, &ty, span, "a branch");
                let ff = self.term_of(f, &ty, span, "a branch");
                V::T(ite(c, tt, ff), ty)
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
                ..
            } => {
                self.targs = type_args.clone();
                self.call(callee, args, want, effects, span)
            }
            ExprKind::Await(inner) => self.eval(inner, want, effects),
            ExprKind::Object(props) => self.object(props, want, span),
            ExprKind::Array(xs) if xs.is_empty() && want.is_none() => {
                V::Items(Vec::new(), ItemsKind::Of(Ty::Error), None)
            }
            ExprKind::Array(xs) => self.array(xs, want, span),
            ExprKind::New { callee, args } if matches!(&callee.kind, ExprKind::Var(n) if n == "Map") => {
                self.new_map(args, want, span)
            }
            ExprKind::New { callee, args } if matches!(&callee.kind, ExprKind::Var(n) if n == "Set") =>
            {
                let want = match want.map(|w| self.e.base(w)) {
                    Some(Ty::Set(t)) => Ty::Set(t),
                    _ => {
                        return self.fail(
                            span,
                            "a new set needs its type: declare the variable's type",
                        );
                    }
                };
                match args.first() {
                    Some(ir::Expr {
                        kind: ExprKind::Array(xs),
                        ..
                    }) => self.array(xs, Some(&want), span),
                    None => self.array(&[], Some(&want), span),
                    _ => self.fail(span, "a new set is written `new Set([a, b])`"),
                }
            }
            ExprKind::New { .. } => {
                self.fail(span, "`new` other than `new Map(..)` and `new Set(..)`")
            }
            ExprKind::Arrow { params, body } => V::Lambda(params.clone(), body.clone()),
            ExprKind::As { expr, ty } => {
                let Some(target) = self.resolve(ty) else {
                    return V::Undef;
                };
                let v = self.eval(expr, Some(&target), effects);
                match v {
                    V::T(x, from) => {
                        let x = self.e.coerce(x, &from, &target);
                        if self.e.base(&from) != from || from != target {
                            // the cast promises the target's facts
                            let inv = self.e.inv_goal(&target, x.clone(), &self.env.clone());
                            let text = self.v.source[span.range()].to_string();
                            let line = self.line(span);
                            self.goal(format!("the cast `{text}` at line {line} holds"), inv);
                        }
                        V::T(x, target)
                    }
                    other => other,
                }
            }
            ExprKind::NonNull(inner) => {
                let v = self.eval(inner, None, effects);
                self.unwrap(v, span)
            }
        }
    }

    /// The value inside an optional, which must not be null here.
    fn unwrap(&mut self, v: V, span: Span) -> V {
        match v {
            V::T(x, t) if matches!(self.e.base(&t), Ty::Optional(_)) => {
                let some = self.e.is_some(&t, x.clone());
                let line = self.line(span);
                self.goal(format!("the value at line {line} isn't null"), some);
                let inner = t.non_null().clone();
                let inner = match self.e.base(&t) {
                    Ty::Optional(i) if matches!(inner, Ty::Optional(_)) => *i,
                    _ => inner,
                };
                let val = self.e.val(&t, x);
                V::T(val, inner)
            }
            other => other,
        }
    }

    fn field(&mut self, base: V, name: &str, optional: bool, span: Span) -> V {
        match base {
            V::Ctx => {
                let m = self
                    .v
                    .p
                    .modules
                    .iter()
                    .position(|m| m.name == name)
                    .map(|i| ModuleId(i as u32));
                match m {
                    Some(m) => V::CtxMod(m),
                    None => self.fail(span, format!("`ctx` has no module `{name}`")),
                }
            }
            V::CtxMod(m) if m == self.v.def.module => {
                let d = self
                    .v
                    .p
                    .module(m)
                    .defs
                    .iter()
                    .position(|d| d.name == name && matches!(d.kind, DefKind::State(_)));
                match d {
                    Some(i) => V::Store(DefId {
                        module: m,
                        index: i as u32,
                    }),
                    None => self.fail(span, format!("the store has no state `{name}`")),
                }
            }
            V::Ok(inner) => match name {
                "ok" => V::T(a("true"), Ty::Bool),
                "value" => *inner,
                _ => self.fail(span, format!("a result has no `{name}`")),
            },
            V::Err(inner) => match name {
                "ok" => V::T(a("false"), Ty::Bool),
                "error" => *inner,
                _ => self.fail(span, format!("a failed result has no `{name}`")),
            },
            V::T(x, t) if name == "_tag" && self.variants_of(&t).is_some() => V::VariantTag(x, t),
            V::Items(items, _, binder) if name == "length" => {
                self.e.counts = true;
                if let Some((var, sort)) = binder {
                    let g = items[0].guard.clone();
                    return V::T(self.e.count_where(&var, &sort, g), Ty::Int);
                }
                let sum = count(&items, |_| a("true"));
                V::T(sum, Ty::Int)
            }
            V::T(x, t) => {
                let b = self.e.base(&t);
                if let Ty::Optional(inner) = &b {
                    let inner = (**inner).clone();
                    if optional {
                        let some = self.e.is_some(&t, x.clone());
                        let val = self.e.val(&t, x);
                        let Some((sel, fty)) = self.select(&inner, val, name, span) else {
                            return V::Undef;
                        };
                        let fopt = match self.e.base(&fty) {
                            Ty::Optional(_) => fty.clone(),
                            _ => Ty::Optional(Box::new(fty.clone())),
                        };
                        let sel = self.e.coerce(sel, &fty, &fopt);
                        let none = self.e.none(&fopt);
                        return V::T(ite(some, sel, none), fopt);
                    }
                    let V::T(val, inner) = self.unwrap(V::T(x, t), span) else {
                        return V::Undef;
                    };
                    return match self.select(&inner, val, name, span) {
                        Some((s, ft)) => V::T(s, ft),
                        None => V::Undef,
                    };
                }
                if name == "length" && matches!(b, Ty::List(_)) {
                    return V::T(app("seq.len", vec![x]), Ty::Int);
                }
                if name == "size" && matches!(b, Ty::Set(_) | Ty::Map(..)) {
                    self.e.counts = true;
                    let recv = self.bind(x, &t);
                    let c = hir::Expr {
                        kind: hir::ExprKind::Builtin {
                            op: hir::Builtin::Size,
                            receiver: Some(Box::new(recv)),
                            args: Vec::new(),
                        },
                        ty: Ty::Int,
                        span: Span::at(0),
                    };
                    let env = self.env.clone();
                    return V::T(self.e.ex(&c, &env), Ty::Int);
                }
                if name == "length" && matches!(b, Ty::String | Ty::Id) {
                    return self.fail(
                        span,
                        "`.length` counts UTF-16 units, and the contract counts code points: use `$.len(s)`",
                    );
                }
                match self.select(&t, x, name, span) {
                    Some((s, ft)) => V::T(s, ft),
                    None => V::Undef,
                }
            }
            _ => self.fail(
                span,
                format!("`.{name}` isn't something the verifier reads here"),
            ),
        }
    }

    fn select(&mut self, ty: &Ty, x: Sx, name: &str, span: Span) -> Option<(Sx, Ty)> {
        // a field of one variant: read where the value is that variant
        if let Some(def) = self.variants_of(ty)
            && let DefKind::Type(td) = &self.v.p.def(def).kind
            && let TypeBody::Variants(vs) = &td.body
            && let Some(v) = vs
                .iter()
                .find(|v| v.fields.iter().flatten().any(|f| f.name == name))
        {
            let tag = v.name.clone();
            let is = self.is_variant(x.clone(), ty, &tag)?;
            let line = self.line(span);
            self.goal(
                format!("`.{name}` at line {line} is read where the value is `{tag}`"),
                is,
            );
            let (s, fty) = self.e.select_field(ty, x, name)?;
            return Some((s, fty));
        }
        let fty = field_ty(self.v.p, &self.e.base(ty), name);
        let Some(fty) = fty else {
            self.fail(span, format!("no field `{name}` here"));
            return None;
        };
        let s = self.e.field_of(ty, x, name)?;
        Some((s, fty))
    }

    fn binary(
        &mut self,
        op: BinOp,
        lhs: &ir::Expr,
        rhs: &ir::Expr,
        want: Option<&Ty>,
        effects: bool,
        span: Span,
    ) -> V {
        let _ = effects;
        match op {
            BinOp::And | BinOp::Or => {
                let l = self.eval(lhs, Some(&Ty::Bool), false);
                let from = self.goals.len();
                let r = self.eval(rhs, Some(&Ty::Bool), false);
                // the right side runs only when the left side lets it, so
                // what it needs is needed only then
                if let V::T(l, _) = &l {
                    let runs = if op == BinOp::And {
                        l.clone()
                    } else {
                        sx::not(l.clone())
                    };
                    for g in &mut self.goals[from..] {
                        g.1 = sx::implies(runs.clone(), g.1.clone());
                    }
                }
                match (l, r) {
                    (V::T(l, lt), V::T(r, rt))
                        if matches!(self.e.base(&lt), Ty::Bool)
                            && matches!(self.e.base(&rt), Ty::Bool) =>
                    {
                        let (t, f) = (a("true"), a("false"));
                        let x = match op {
                            BinOp::And if l == t => r,
                            BinOp::And if l == f || r == f => f,
                            BinOp::And if r == t => l,
                            BinOp::And => and(vec![l, r]),
                            _ if l == t || r == t => t,
                            _ if l == f => r,
                            _ if r == f => l,
                            _ => or(vec![l, r]),
                        };
                        V::T(x, Ty::Bool)
                    }
                    _ => self.fail(span, "`&&` and `||` work on booleans here"),
                }
            }
            BinOp::Coalesce => {
                let l = self.eval(lhs, None, false);
                match l {
                    V::Null => self.eval(rhs, want, false),
                    V::T(x, t) if matches!(self.e.base(&t), Ty::Optional(_)) => {
                        let inner = match self.e.base(&t) {
                            Ty::Optional(i) => *i,
                            _ => unreachable!(),
                        };
                        let inner = match t.non_null() {
                            Ty::Optional(_) => inner,
                            other => other.clone(),
                        };
                        let r = self.eval(rhs, Some(&inner), false);
                        let some = self.e.is_some(&t, x.clone());
                        let val = self.e.val(&t, x);
                        let (rx, rt) = match r {
                            V::T(rx, rt) => (rx, rt),
                            V::Null => {
                                let n = self.e.none(&t);
                                return V::T(ite(some, self.e.some(&t, val), n), t);
                            }
                            _ => return self.fail(span, "`??` needs a value on the right"),
                        };
                        if matches!(self.e.base(&rt), Ty::Optional(_)) {
                            let s = self.e.some(&t, val);
                            let rx = self.e.coerce(rx, &rt, &t);
                            V::T(ite(some, s, rx), t)
                        } else {
                            let rx = self.e.coerce(rx, &rt, &inner);
                            V::T(ite(some, val, rx), inner)
                        }
                    }
                    other => other,
                }
            }
            BinOp::Eq | BinOp::Ne => {
                let l = self.eval(lhs, None, false);
                let r = self.eval(rhs, None, false);
                let x = match (l, r) {
                    (V::VariantTag(x, t), _) | (_, V::VariantTag(x, t)) => {
                        let lit = match (&lhs.kind, &rhs.kind) {
                            (ExprKind::String(x), _) | (_, ExprKind::String(x)) => x.clone(),
                            _ => return self.fail(span, "compare `_tag` with a string"),
                        };
                        match self.is_variant(x, &t, &lit) {
                            Some(x) => x,
                            None => {
                                return self.fail(
                                    span,
                                    format!("`{}` has no variant `{lit}`", type_name(self.v.p, &t)),
                                );
                            }
                        }
                    }
                    (V::Null, V::T(x, t)) | (V::T(x, t), V::Null) => {
                        if matches!(self.e.base(&t), Ty::Optional(_)) {
                            not(self.e.is_some(&t, x))
                        } else {
                            a("false")
                        }
                    }
                    (V::T(l, lt), V::T(r, rt)) => {
                        for t in [&lt, &rt] {
                            if !primitive(&self.e.base(t.non_null())) {
                                return self.fail(
                                    span,
                                    "`===` compares objects by identity: compare fields, or use `$.equal`",
                                );
                            }
                        }
                        let lo = matches!(self.e.base(&lt), Ty::Optional(_));
                        let ro = matches!(self.e.base(&rt), Ty::Optional(_));
                        if lo || ro {
                            let target = if lo { lt.clone() } else { rt.clone() };
                            let l = self.e.coerce(l, &lt, &target);
                            let r = self.e.coerce(r, &rt, &target);
                            eq(l, r)
                        } else {
                            eq(l, r)
                        }
                    }
                    _ => return self.fail(span, "`===` needs two values"),
                };
                V::T(if op == BinOp::Eq { x } else { not(x) }, Ty::Bool)
            }
            BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::Add
            | BinOp::Sub
            | BinOp::Mul => {
                let l = self.eval(lhs, None, false);
                let lt = match &l {
                    V::T(_, t) => Some(t.clone()),
                    _ => None,
                };
                let r = self.eval(rhs, lt.as_ref(), false);
                let (V::T(l, lt), V::T(r, rt)) = (l, r) else {
                    return self.fail(span, "this operator needs two values");
                };
                let (lb, rb) = (self.e.base(&lt), self.e.base(&rt));
                if op == BinOp::Add && matches!(lb, Ty::String) && matches!(rb, Ty::String) {
                    return V::T(app("str.++", vec![l, r]), Ty::String);
                }
                if !is_num(&lb) || !is_num(&rb) {
                    return self.fail(
                        span,
                        "this operator works on whole numbers here (compare text with `$.cmpStr`)",
                    );
                }
                let o = match op {
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    _ => "*",
                };
                let x = app(o, vec![l, r]);
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        // Time + Duration is a Time, and so on: keep the
                        // left side's type only when it is a plain number
                        V::T(x, Ty::Int)
                    }
                    _ => V::T(x, Ty::Bool),
                }
            }
            BinOp::Div => self.fail(
                span,
                "division (its rounding differs between number and bigint)",
            ),
        }
    }

    fn object(&mut self, props: &[Prop], want: Option<&Ty>, span: Span) -> V {
        let Some(want) = want.cloned() else {
            return self.fail(
                span,
                "an object literal needs its type: write `const x: Mod.Type = { ... }`",
            );
        };
        let (def, args, fields): (DefId, Vec<Ty>, Vec<(String, Ty)>) = match self.e.base(&want) {
            Ty::Named { def, args } => {
                if let DefKind::Type(t) = &self.v.p.def(def).kind
                    && let TypeBody::Variants(vs) = &t.body
                {
                    return self.variant_object(def, &args, vs, props, span);
                }
                let fields = match &self.v.p.def(def).kind {
                    DefKind::Type(t) => match &t.body {
                        TypeBody::Record { fields, .. } => fields
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.subst(&args)))
                            .collect(),
                        _ => {
                            return self
                                .fail(span, "an object literal must build a contract record");
                        }
                    },
                    _ => return self.fail(span, "an object literal must build a contract record"),
                };
                (def, args, fields)
            }
            // a name for a record written out: `type Ref = { table: Name, .. }`
            Ty::Record(fs) => match want.non_null() {
                Ty::Named { def, args } => (*def, args.clone(), fs),
                _ => return self.fail(span, "an object literal must build a contract record"),
            },
            _ => return self.fail(span, "an object literal must build a contract record"),
        };
        let mut vals: HashMap<String, Sx> = HashMap::new();
        // fields copied from a value of this very type, which has its
        // facts already
        let mut copied: Vec<String> = Vec::new();
        let mut typed: Vec<String> = Vec::new();
        for p in props {
            match p {
                Prop::Spread(x) => {
                    let v = self.eval(x, Some(&want), false);
                    let v = self.unwrap(v, x.span);
                    let V::T(term, t) = v else {
                        self.fail(x.span, "a spread needs a record");
                        continue;
                    };
                    let same = self.e.base(&t) == self.e.base(&want);
                    for (f, ft) in &fields {
                        if let Some((s, st)) = self.select(&t, term.clone(), f, x.span) {
                            let s = self.e.coerce(s, &st, ft);
                            vals.insert(f.clone(), s);
                            if same && !copied.contains(f) {
                                copied.push(f.clone());
                            }
                        }
                    }
                }
                Prop::Field { name, value } => {
                    let Some((_, ft)) = fields.iter().find(|(f, _)| f == name).cloned() else {
                        self.fail(
                            value.span,
                            format!("`{}` has no field `{name}`", type_name(self.v.p, &want)),
                        );
                        continue;
                    };
                    let v = self.eval(value, Some(&ft), false);
                    // a variable (or its field) of exactly this type has
                    // the type's facts already
                    if matches!(&v, V::T(_, t) if *t == ft) && names_a_value(value) {
                        typed.push(name.clone());
                    }
                    let x = self.term_of(v, &ft, value.span, &format!("field `{name}`"));
                    vals.insert(name.clone(), x);
                    copied.retain(|f| f != name);
                }
            }
        }
        let mut args_e = Vec::new();
        for (f, ft) in &fields {
            let Some(x) = vals.get(f).cloned() else {
                return self.fail(span, format!("field `{f}` is missing"));
            };
            args_e.push(self.bind(x, ft));
        }
        let ty = Ty::Named {
            def,
            args: args.clone(),
        };
        if !copied.is_empty() {
            return self.copy_record(def, &ty, &fields, &copied, args_e, &vals, span);
        }
        if !typed.is_empty() {
            // the other fields' facts, and the rules
            let c = hir::Expr {
                kind: hir::ExprKind::Construct {
                    def,
                    variant: None,
                    args: args_e,
                },
                ty: ty.clone(),
                span: Span::at(0),
            };
            let env = self.env.clone();
            let x = self.e.ex(&c, &env);
            let mut parts: Vec<Sx> = fields
                .iter()
                .filter(|(f, _)| !typed.contains(f))
                .map(|(f, ft)| self.e.inv_goal(ft, vals[f].clone(), &env))
                .collect();
            parts.push(self.e.record_rules(&ty, x.clone()));
            let line = self.line(span);
            self.goal(
                format!(
                    "the `{}` built at line {line} meets its type's facts and rules",
                    type_name(self.v.p, &ty)
                ),
                and(parts),
            );
            self.typed.push(x.clone());
            return V::T(x, ty);
        }
        let c = hir::Expr {
            kind: hir::ExprKind::Construct {
                def,
                variant: None,
                args: args_e,
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        let x = self.e.ex(&c, &env);
        // an interface doesn't check the record's rules: the code must
        let inv = self.e.inv_goal(&ty, x.clone(), &env);
        let line = self.line(span);
        self.goal(
            format!(
                "the `{}` built at line {line} meets its type's facts and rules",
                type_name(self.v.p, &ty)
            ),
            inv,
        );
        self.typed.push(x.clone());
        V::T(x, ty)
    }

    /// `{ ...old, f: v }`: a record of the type of `old`, so the fields
    /// copied keep their facts, and only the new fields' facts and the
    /// rules that read them are goals.
    #[allow(clippy::too_many_arguments)]
    fn copy_record(
        &mut self,
        def: DefId,
        ty: &Ty,
        fields: &[(String, Ty)],
        copied: &[String],
        args_e: Vec<hir::Expr>,
        vals: &HashMap<String, Sx>,
        span: Span,
    ) -> V {
        let c = hir::Expr {
            kind: hir::ExprKind::Construct {
                def,
                variant: None,
                args: args_e,
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        let x = self.e.ex(&c, &env);
        let changed: Vec<&(String, Ty)> =
            fields.iter().filter(|(f, _)| !copied.contains(f)).collect();
        // a rule that reads a new field is checked as a whole
        let file = self.v.p.module(def.module).file;
        let rules_read_new = match &self.v.p.def(def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Record { rules, .. } => rules.iter().any(|r| {
                    let text = (self.v.contract)(file, r.span);
                    changed.iter().any(|(f, _)| mentions_word(&text, f))
                }),
                _ => true,
            },
            _ => true,
        };
        let inv = if rules_read_new {
            self.e.inv_goal(ty, x.clone(), &env)
        } else {
            let parts: Vec<Sx> = changed
                .iter()
                .map(|(f, ft)| self.e.inv_goal(ft, vals[f].clone(), &env))
                .collect();
            and(parts)
        };
        let line = self.line(span);
        self.goal(
            format!(
                "the `{}` built at line {line} meets its type's facts and rules",
                type_name(self.v.p, ty)
            ),
            inv,
        );
        self.typed.push(x.clone());
        V::T(x, ty.clone())
    }

    /// `{ _tag: "Cancelled", reason }`: a variant of a contract type.
    fn variant_object(
        &mut self,
        def: DefId,
        args: &[Ty],
        vs: &[hir::Variant],
        props: &[Prop],
        span: Span,
    ) -> V {
        let tag = props.iter().find_map(|p| match p {
            Prop::Field { name, value } if name == "_tag" => match &value.kind {
                ExprKind::String(t) => Some(t.clone()),
                _ => None,
            },
            _ => None,
        });
        let Some(tag) = tag else {
            return self.fail(span, "a variant is built with `_tag: \"Name\"` written out");
        };
        let Some(v) = vs.iter().find(|v| v.name == tag) else {
            return self.fail(
                span,
                format!("`{}` has no variant `{tag}`", self.v.p.def(def).name),
            );
        };
        let fields: Vec<(String, Ty)> = v
            .fields
            .iter()
            .flatten()
            .map(|f| (f.name.clone(), f.ty.subst(args)))
            .collect();
        let mut vals: HashMap<String, Sx> = HashMap::new();
        for p in props {
            match p {
                Prop::Field { name, .. } if name == "_tag" => {}
                Prop::Field { name, value } => {
                    let Some((_, ft)) = fields.iter().find(|(f, _)| f == name).cloned() else {
                        self.fail(value.span, format!("`{tag}` has no field `{name}`"));
                        continue;
                    };
                    let v = self.eval(value, Some(&ft), false);
                    let x = self.term_of(v, &ft, value.span, &format!("field `{name}`"));
                    vals.insert(name.clone(), x);
                }
                Prop::Spread(x) => {
                    self.fail(
                        x.span,
                        "a spread in a variant is checked in a later version",
                    );
                }
            }
        }
        let mut args_e = Vec::new();
        for (f, ft) in &fields {
            let Some(x) = vals.get(f).cloned() else {
                return self.fail(span, format!("field `{f}` is missing"));
            };
            args_e.push(self.bind(x, ft));
        }
        let ty = Ty::Named {
            def,
            args: args.to_vec(),
        };
        let c = hir::Expr {
            kind: hir::ExprKind::Construct {
                def,
                variant: Some(tag),
                args: args_e,
            },
            ty: ty.clone(),
            span: Span::at(0),
        };
        let env = self.env.clone();
        let x = self.e.ex(&c, &env);
        let inv = self.e.inv_goal(&ty, x.clone(), &env);
        let line = self.line(span);
        self.goal(
            format!(
                "the `{}` built at line {line} meets its type's facts",
                type_name(self.v.p, &ty)
            ),
            inv,
        );
        self.typed.push(x.clone());
        V::T(x, ty)
    }

    /// The variants of a contract type, if it has them.
    fn variants_of(&mut self, t: &Ty) -> Option<DefId> {
        let Ty::Named { def, .. } = self.e.base(t) else {
            return None;
        };
        match &self.v.p.def(def).kind {
            DefKind::Type(td) if matches!(td.body, TypeBody::Variants(_)) => Some(def),
            _ => None,
        }
    }

    /// Whether `x` is the variant named `tag`.
    fn is_variant(&mut self, x: Sx, t: &Ty, tag: &str) -> Option<Sx> {
        let def = self.variants_of(t)?;
        let DefKind::Type(td) = &self.v.p.def(def).kind else {
            return None;
        };
        let TypeBody::Variants(vs) = &td.body else {
            return None;
        };
        if !vs.iter().any(|v| v.name == tag) {
            return None;
        }
        let var = self.bind(x, t);
        let e = hir::Expr {
            kind: hir::ExprKind::Is {
                expr: Box::new(var),
                ty: def,
                variant: tag.to_string(),
            },
            ty: Ty::Bool,
            span: Span::at(0),
        };
        let env = self.env.clone();
        Some(self.e.ex(&e, &env))
    }

    fn call(
        &mut self,
        callee: &ir::Expr,
        args: &[ir::Expr],
        want: Option<&Ty>,
        effects: bool,
        span: Span,
    ) -> V {
        if let ExprKind::Var(n) = &callee.kind
            && let Some(h) = self.v.imp.helpers.iter().find(|h| &h.name == n)
        {
            return self.helper(h, args, span);
        }
        if let ExprKind::Field { expr, name, .. } = &callee.kind
            && let ExprKind::Var(n) = &expr.kind
            && matches!(name.as_str(), "set" | "get" | "has")
            && let Some(i) = self.vars.iter().rposition(|v| &v.name == n)
            && let V::T(_, t) = &self.vars[i].val
            && matches!(self.e.base(t), Ty::Map(..))
        {
            return self.local_map(i, name, args, false, span);
        }
        let ExprKind::Field { expr, name, .. } = &callee.kind else {
            return self.fail(
                span,
                "calls other than `ctx.X.f(..)`, `$.f(..)`, `Module.f(..)` and the file's own functions",
            );
        };
        let recv = self.eval(expr, None, effects);
        match recv {
            V::Store(s) => self.store_op(s, name, args, effects, span),
            V::CtxMod(m) => self.contract_fn(m, name, args, span, true),
            V::Ns(Alias::Module(m)) => self.contract_fn(m, name, args, span, false),
            V::Ns(Alias::Runtime) => self.runtime(name, args, want, span),
            V::Items(items, kind, binder) => {
                self.items_method(items, kind, binder, name, args, span)
            }
            V::T(x, t) if matches!(self.e.base(&t), Ty::List(_) | Ty::Set(_)) => {
                match self.items_of_term(x, &t) {
                    Some((items, kind, binder)) => {
                        self.items_method(items, kind, binder, name, args, span)
                    }
                    None => V::Undef,
                }
            }
            _ => self.fail(
                span,
                format!("the verifier doesn't read the call `.{name}(..)` here"),
            ),
        }
    }

    fn store_op(&mut self, s: DefId, op: &str, args: &[ir::Expr], effects: bool, span: Span) -> V {
        let ty = match &self.v.p.def(s).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => Ty::Error,
        };
        let sname = self.v.p.def(s).name.clone();
        let cur = self.stores[&s].clone();
        let Ty::Map(kt, vt) = self.e.base(&ty) else {
            return self.fail(span, "only map states are read in this version");
        };
        let opt = Ty::Optional(vt.clone());
        let key = |r: &mut Self| -> Option<Sx> {
            let a0 = args.first()?;
            let v = r.eval(a0, Some(&kt), false);
            Some(r.term_of(v, &kt, a0.span, "the key"))
        };
        match op {
            "get" => {
                let Some(k) = key(self) else {
                    return self.fail(span, "`get` takes a key");
                };
                V::T(app("select", vec![cur, k]), opt)
            }
            "entries" if self.e.unbounded && self.e.entries_of(&cur).is_none() => {
                let ks = self.e.sort(&kt);
                let k = self.e.bound_var("k");
                let sel = app("select", vec![cur, k.clone()]);
                let guard = self.e.is_some(&opt, sel.clone());
                let elem = self.e.val(&opt, sel);
                V::Items(
                    vec![Item {
                        guard,
                        key: Some(k.clone()),
                        elem,
                    }],
                    ItemsKind::Entries(*kt, *vt),
                    Some((k, ks)),
                )
            }
            "entries" => {
                let es = self.e.entries_of(&cur).unwrap_or_default();
                let items = es
                    .into_iter()
                    .map(|(present, key, val)| Item {
                        guard: present,
                        key: Some(key),
                        elem: val.unwrap_or(a("true")),
                    })
                    .collect();
                V::Items(items, ItemsKind::Entries(*kt, *vt), None)
            }
            "put" | "remove" => {
                if !effects {
                    return self.fail(
                        span,
                        "a write must be its own statement: `await store.put(..)`",
                    );
                }
                let Some(k) = key(self) else {
                    return self.fail(span, format!("`{op}` takes a key"));
                };
                let new = if op == "put" {
                    let Some(a1) = args.get(1) else {
                        return self.fail(span, "`put` takes a key and a value");
                    };
                    let v = self.eval(a1, Some(&vt), false);
                    let x = self.term_of(v, &vt, a1.span, "the value");
                    self.e.some(&opt, x)
                } else {
                    self.e.none(&opt)
                };
                let after = app("store", vec![cur.clone(), k.clone(), new.clone()]);
                // a named map, so its entries can be listed
                let sort = self.e.sort(&ty);
                let named = self
                    .e
                    .fresh_const(&format!("{sname}@line{}", self.line(span)), sort.clone());
                self.e.assume(None, eq(named.clone(), after));
                if self.e.unbounded {
                    self.e
                        .register_store(named.clone(), cur.clone(), k.clone(), sort.clone());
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
                if op == "put" {
                    let v = self.e.val(&opt, new);
                    entries.push((a("true"), k.clone(), Some(v)));
                }
                self.e.register_entries(named.clone(), entries);
                self.stores.insert(s, named.clone());
                let text = if op == "put" {
                    format!("`{sname}` gets an entry")
                } else {
                    format!("`{sname}` loses the entry")
                };
                self.show(span, text, Some(k));
                V::Undef
            }
            _ => self.fail(
                span,
                format!("a map store has get, put, remove and entries, not `{op}`"),
            ),
        }
    }

    /// A contract function, through `ctx` (one that reads state) or the
    /// module's file (a pure one), or an error's constructor.
    fn contract_fn(
        &mut self,
        m: ModuleId,
        name: &str,
        args: &[ir::Expr],
        span: Span,
        via_ctx: bool,
    ) -> V {
        let p = self.v.p;
        let targs = std::mem::take(&mut self.targs);
        let Some(i) = p.module(m).defs.iter().position(|d| d.name == name) else {
            return self.fail(span, format!("`{}` has no `{name}`", p.module(m).name));
        };
        let def = DefId {
            module: m,
            index: i as u32,
        };
        match &p.def(def).kind {
            DefKind::Error(e) if !via_ctx => {
                let fields: Vec<Ty> = e.fields.iter().map(|f| f.ty.clone()).collect();
                if fields.len() != args.len() {
                    return self.fail(span, format!("`{name}` takes {} argument(s)", fields.len()));
                }
                let mut xs = Vec::new();
                for (a0, t) in args.iter().zip(&fields) {
                    let v = self.eval(a0, Some(t), false);
                    let x = self.term_of(v, t, a0.span, "an argument");
                    xs.push(self.bind(x, t));
                }
                let ty = Ty::Named {
                    def,
                    args: Vec::new(),
                };
                let c = hir::Expr {
                    kind: hir::ExprKind::Construct {
                        def,
                        variant: None,
                        args: xs,
                    },
                    ty: ty.clone(),
                    span: Span::at(0),
                };
                let env = self.env.clone();
                V::T(self.e.ex(&c, &env), ty)
            }
            DefKind::Fn(f) => {
                if f.reads_state != via_ctx && !(via_ctx && f.body.is_none()) {
                    return self.fail(
                        span,
                        if f.reads_state {
                            format!("`{name}` reads state: call it through `ctx`")
                        } else {
                            format!("`{name}` is pure: call it from the module's file")
                        },
                    );
                }
                // a function of the module's file that reaches a module
                // without a body of its own takes `ctx` first
                let args = match args.first() {
                    Some(ir::Expr {
                        kind: ExprKind::Var(n),
                        ..
                    }) if !via_ctx && n == &self.ctx && args.len() == f.params.len() + 1 => {
                        &args[1..]
                    }
                    _ => args,
                };
                if f.params.len() != args.len() {
                    return self.fail(
                        span,
                        format!("`{name}` takes {} argument(s)", f.params.len()),
                    );
                }
                // the arguments, and from them the function's type
                // parameters
                let mut bound: Vec<Option<Ty>> = vec![None; f.type_params.len()];
                for (b, t) in bound.iter_mut().zip(&targs) {
                    *b = self.resolve_quiet(t);
                }
                let mut vals = Vec::new();
                for (a0, prm) in args.iter().zip(&f.params) {
                    let hint = if has_params(&prm.ty) {
                        None
                    } else {
                        Some(&prm.ty)
                    };
                    let v = self.eval(a0, hint, false);
                    if let V::T(_, t) = &v {
                        self.unify(&prm.ty, t, &mut bound);
                    }
                    vals.push(v);
                }
                let type_args: Vec<Ty> = bound.into_iter().map(|b| b.unwrap_or(Ty::Any)).collect();
                let mut xs = Vec::new();
                for ((a0, prm), v) in args.iter().zip(&f.params).zip(vals) {
                    let t = prm.ty.subst(&type_args);
                    let x = self.term_of(v, &t, a0.span, "an argument");
                    xs.push(self.bind(x, &t));
                }
                let ret = f.ret.subst(&type_args);
                let reads = via_ctx && f.reads_state && m != self.v.def.module;
                if reads {
                    // a step: other requests may have run since the last
                    self.enter(m, span);
                    // what it reads may be on trust itself
                    let name = p.qualified_name(def);
                    for d in &p.module(m).defs {
                        if let (hir::DefKind::State(_), Some(t)) = (&d.kind, &d.trust) {
                            let st = format!("{}.{}", p.module(m).name, d.name);
                            self.v
                                .assumed
                                .borrow_mut()
                                .insert(format!("{name} reads {st}: {t}"));
                        }
                    }
                }
                if let Some(t) = &p.def(def).trust {
                    self.v
                        .assumed
                        .borrow_mut()
                        .insert(format!("{}: {t}", p.qualified_name(def)));
                }
                let c = hir::Expr {
                    kind: hir::ExprKind::Call {
                        def,
                        view: StateView::Before,
                        type_args,
                        args: xs,
                    },
                    ty: ret.clone(),
                    span: Span::at(0),
                };
                let env = self.env.clone();
                let x = self.e.ex(&c, &env);
                if reads {
                    let line = self.line(span);
                    self.shows.push(Show {
                        line,
                        text: format!("`{}.{name}()` gives", p.module(m).name),
                        term: Some(x.clone()),
                        entries: Vec::new(),
                    });
                }
                V::T(x, ret)
            }
            DefKind::Action(ca) if via_ctx && m != self.v.def.module => {
                self.call_action(def, ca, args, span)
            }
            DefKind::Action(_) => self.fail(
                span,
                "an action is called through `ctx`: `ctx.Module.action(..)`",
            ),
            _ => self.fail(span, format!("`{name}` isn't a function or an error")),
        }
    }

    /// A call to another module's action: one step, like a storage call
    /// (other requests may run around it), whose result is known by its
    /// type. Its `needs` are goals at the call.
    fn call_action(&mut self, def: DefId, ca: &hir::ActionDef, args: &[ir::Expr], span: Span) -> V {
        let p = self.v.p;
        let callee = p.qualified_name(def);
        if self.each.is_some() {
            return self.fail(span, format!("`{callee}` is called once, not in a `for`"));
        }
        if ca.params.len() != args.len() {
            return self.fail(
                span,
                format!("`{callee}` takes {} argument(s)", ca.params.len()),
            );
        }
        let mut xs = Vec::new();
        let mut cenv = usef_logic::enc::Env::new(def.module, StateView::Before);
        for (a0, prm) in args.iter().zip(&ca.params) {
            let v = self.eval(a0, Some(&prm.ty), false);
            let x = self.term_of(v, &prm.ty, a0.span, "an argument");
            cenv.bind(&prm.name, x.clone(), prm.ty.clone());
            xs.push(x);
        }
        for n in ca.needs.iter().flatten() {
            let x = self.e.ex(n, &cenv);
            let line = self.line(span);
            self.goal(
                format!("`{callee}`'s needs hold at the call at line {line}"),
                x,
            );
        }
        if let Some(t) = &p.def(def).trust {
            self.v.assumed.borrow_mut().insert(format!("{callee}: {t}"));
        }
        let before = self.enter(def.module, span);
        let own: HashMap<DefId, Sx> = self
            .stored
            .iter()
            .map(|s| (*s, self.stores[s].clone()))
            .collect();
        let (taken, conds) = (self.taken.clone(), self.path.len());
        let promises = self.callee_states(def);
        // A callee that can fail: one path where it gives its result, and
        // one for each of its errors, each as its contract says: an error
        // where the first `fails` line that fires gives it, a result where
        // none fires.
        let mut failed = None;
        if !ca.errors.is_empty() {
            let i = self.taken.len();
            let passes = self.decisions.get(i).copied().unwrap_or(true);
            self.taken.push(passes);
            if !passes {
                // which error: the last one needs no choice
                for (n, &err) in ca.errors.iter().enumerate() {
                    let this = n + 1 == ca.errors.len() || {
                        let j = self.taken.len();
                        let this = self.decisions.get(j).copied().unwrap_or(true);
                        self.taken.push(this);
                        this
                    };
                    if this {
                        failed = Some(err);
                        break;
                    }
                }
            }
        }
        if let Some(err) = failed {
            let ty = Ty::Named {
                def: err,
                args: Vec::new(),
            };
            let x = self
                .e
                .fresh_value(&format!("{}.failed", p.def(def).name), &ty);
            let env = self.env.clone();
            let inv = self.e.inv(&ty, x.clone(), &env);
            self.e.assume(None, inv);
            if promises.is_some() {
                self.callee_failed(def, ca, &cenv, err, &x);
            }
            self.callee_done(promises);
            // a failed action changes nothing
            self.acts.push(steps::Act {
                def,
                span,
                before: before.clone(),
                after: before,
                own,
                env: cenv,
                result: None,
                taken,
                conds,
            });
            self.calls.push(Called {
                def,
                args: xs,
                result: a("true"),
                failed: Some((x.clone(), ty.clone())),
                span,
                in_loop: self.loop_mark.is_some(),
            });
            self.show(span, format!("`{callee}` fails with"), Some(x.clone()));
            return V::Err(Box::new(V::T(x, ty)));
        }
        let (rty, x) = match &ca.result {
            Some(r) => {
                let x = self
                    .e
                    .fresh_value(&format!("{}.{}", p.def(def).name, r.name), &r.ty);
                let env = self.env.clone();
                let inv = self.e.inv(&r.ty, x.clone(), &env);
                self.e.assume(None, inv);
                (Some(r.ty.clone()), x)
            }
            None => (None, a("true")),
        };
        if let Some(at) = &promises {
            self.callee_gave(def, ca, &cenv, &x, at, span);
        }
        let line = self.line(span);
        let after: Vec<(DefId, Sx)> = steps::module_states(p, def.module)
            .into_iter()
            .map(|s| {
                let t = if promises.is_some() {
                    self.e.state(s, StateView::After)
                } else {
                    // a contract that can't be read at a call says
                    // nothing about its states after
                    self.e.fresh_state(s, &format!("after{line}"))
                };
                (s, t)
            })
            .collect();
        self.callee_done(promises);
        self.rules_after(def.module, &after, line);
        self.acts.push(steps::Act {
            def,
            span,
            before,
            after,
            own,
            env: cenv.clone(),
            result: rty.clone().map(|t| (x.clone(), t)),
            taken,
            conds,
        });
        self.calls.push(Called {
            def,
            args: xs,
            result: x.clone(),
            failed: None,
            span,
            in_loop: self.loop_mark.is_some(),
        });
        self.show(span, format!("`{callee}` gives"), Some(x.clone()));
        match rty {
            Some(t) => V::Ok(Box::new(V::T(x, t))),
            None => V::Ok(Box::new(V::Undef)),
        }
    }

    /// Ready to read the callee's contract at the call: its states
    /// before are set (see [`steps`]), its states after are its own.
    /// `None` when the contract can't be read at a call (its own locals
    /// call another action), so that only the result's type is known.
    fn callee_states(&mut self, def: DefId) -> Option<CalleeAt> {
        let p = self.v.p;
        let DefKind::Action(ca) = &p.def(def).kind else {
            return None;
        };
        if ca.locals.iter().any(|l| l.calls.is_some()) {
            return None;
        }
        let states = steps::module_states(p, def.module);
        let held = states
            .iter()
            .map(|s| (*s, self.e.swap_state(*s, StateView::After, None)))
            .collect();
        let acting = self.e.acting;
        self.e.acting = Some(def.module);
        self.fresh += 1;
        Some(CalleeAt {
            states,
            held,
            acting,
            name: format!("!call{}", self.fresh),
        })
    }

    /// Back to the states the rest of the path reads.
    fn callee_done(&mut self, at: Option<CalleeAt>) {
        let Some(at) = at else { return };
        for (s, after) in at.held {
            self.e.swap_state(s, StateView::After, after);
        }
        self.e.acting = at.acting;
    }

    /// The callee's parameters and its own locals, at the call.
    fn callee_env(&mut self, ca: &hir::ActionDef, cenv: &Env) -> Env {
        let mut env = cenv.clone();
        for l in &ca.locals {
            let x = self.e.ex_as(&l.expr, &l.ty, &env);
            env.bind(&l.name, x, l.ty.clone());
        }
        env
    }

    /// The call gave its result: none of the callee's `fails` lines
    /// fired, its states changed only where its `changes` says, and its
    /// `then` lines hold. This is what its contract promises a caller.
    fn callee_gave(
        &mut self,
        def: DefId,
        ca: &hir::ActionDef,
        cenv: &Env,
        result: &Sx,
        at: &CalleeAt,
        span: Span,
    ) {
        let p = self.v.p;
        let callee = p.qualified_name(def);
        let line = self.line(span);
        let mut env = self.callee_env(ca, cenv);
        for f in ca.fails.iter().flatten() {
            let x = self.e.ex(f, &env);
            let fires = self.e.is_some(&f.ty, x);
            let l = self.e.label(
                def,
                format!("`{callee}` gave a result at line {line}, so this `fails` line of its didn't fire"),
            );
            self.e.assume(Some(l), not(fires));
        }
        if let Some(r) = &ca.result {
            env.bind(&r.name, result.clone(), r.ty.clone());
        }
        usef_logic::frame_at(&mut self.e, p, def, ca, &at.states, &env, &at.name);
        let mut after = env.clone();
        after.view = StateView::After;
        for t in ca.then.iter().flatten() {
            let x = self.e.ex(t, &after);
            let l = self.e.label(
                def,
                format!("`{callee}`'s `then`, after the call at line {line}"),
            );
            self.e.assume(Some(l), x);
        }
    }

    /// The call failed with `err`: the first of the callee's `fails`
    /// lines that fires gives that error, with that value. A callee whose
    /// contract has no line for the error says nothing about when.
    fn callee_failed(
        &mut self,
        def: DefId,
        ca: &hir::ActionDef,
        cenv: &Env,
        err: DefId,
        value: &Sx,
    ) {
        let env = self.callee_env(ca, cenv);
        let mut earlier = Vec::new();
        let mut ways = Vec::new();
        for f in ca.fails.iter().flatten() {
            let x = self.e.ex(f, &env);
            let fires = self.e.is_some(&f.ty, x.clone());
            if matches!(self.e.base(f.ty.non_null()), Ty::Named { def: d, .. } if d == err) {
                let given = self.e.val(&f.ty, x);
                let mut all = earlier.clone();
                all.push(fires.clone());
                all.push(eq(value.clone(), given));
                ways.push(and(all));
            }
            earlier.push(not(fires));
        }
        if !ways.is_empty() {
            let callee = self.v.p.qualified_name(def);
            let l = self.e.label(
                def,
                format!("`{callee}` failed, so a `fails` line of its fired first with that error"),
            );
            self.e.assume(Some(l), or(ways));
        }
    }

    fn runtime(&mut self, name: &str, args: &[ir::Expr], want: Option<&Ty>, span: Span) -> V {
        match name {
            "ok" | "err" => {
                let v = match args.first() {
                    Some(a0) => self.eval(a0, want, false),
                    None => V::Undef,
                };
                if name == "ok" {
                    V::Ok(Box::new(v))
                } else {
                    V::Err(Box::new(v))
                }
            }
            "equal" => {
                let (Some(l), Some(r)) = (args.first(), args.get(1)) else {
                    return self.fail(span, "`$.equal` takes two values");
                };
                let l = self.eval(l, None, false);
                let lt = match &l {
                    V::T(_, t) => Some(t.clone()),
                    _ => None,
                };
                let r = self.eval(r, lt.as_ref(), false);
                match (l, r) {
                    (V::T(l, lt), V::T(r, rt)) => {
                        let lo = matches!(self.e.base(&lt), Ty::Optional(_));
                        let target = if lo { lt.clone() } else { rt.clone() };
                        let l = self.e.coerce(l, &lt, &target);
                        let r = self.e.coerce(r, &rt, &target);
                        V::T(eq(l, r), Ty::Bool)
                    }
                    (V::T(x, t), V::Null) | (V::Null, V::T(x, t)) => {
                        if matches!(self.e.base(&t), Ty::Optional(_)) {
                            V::T(not(self.e.is_some(&t, x)), Ty::Bool)
                        } else {
                            V::T(a("false"), Ty::Bool)
                        }
                    }
                    (V::Null, V::Null) => V::T(a("true"), Ty::Bool),
                    _ => self.fail(span, "`$.equal` compares two contract values"),
                }
            }
            "put" => {
                // a map in a variable, set at a key found by value
                let [m, k, v] = args else {
                    return self.fail(span, "`$.put` takes a map, a key and a value");
                };
                let at = match &m.kind {
                    ExprKind::Var(n) => self.vars.iter().rposition(|v| &v.name == n),
                    _ => None,
                };
                match at {
                    Some(i) if matches!(&self.vars[i].val, V::T(_, t) if matches!(self.e.base(t), Ty::Map(..))) => {
                        self.local_map(i, "set", &[k.clone(), v.clone()], true, span)
                    }
                    _ => self.fail(span, "`$.put` sets a map held in a variable"),
                }
            }
            "get" | "has" => {
                let (Some(m), Some(k)) = (args.first(), args.get(1)) else {
                    return self.fail(span, format!("`$.{name}` takes a map and a key"));
                };
                match self.eval(m, None, false) {
                    V::T(cur, t) if matches!(self.e.base(&t), Ty::Map(..)) => {
                        self.map_read(cur, &t, name, k)
                    }
                    _ => self.fail(
                        span,
                        format!("`$.{name}` reads a map the verifier knows here"),
                    ),
                }
            }
            "toList" | "toSet" | "map" | "filter" | "find" => {
                let Some(c) = args.first() else {
                    return self.fail(span, format!("`$.{name}` takes a collection"));
                };
                let listing = match self.eval(c, None, false) {
                    V::Items(items, kind, binder) => Some((items, kind, binder)),
                    V::T(x, t) if matches!(self.e.base(&t), Ty::List(_) | Ty::Set(_)) => {
                        self.items_of_term(x, &t)
                    }
                    _ => None,
                };
                let Some((items, kind, binder)) = listing else {
                    return self.fail(
                        span,
                        format!("`$.{name}` reads a list or a set the verifier knows here"),
                    );
                };
                match name {
                    "toList" | "toSet" => V::Items(items, kind, binder),
                    _ => self.items_method(items, kind, binder, name, &args[1..], span),
                }
            }
            "count" | "any" | "all" => {
                let (Some(c), Some(f)) = (args.first(), args.get(1)) else {
                    return self.fail(
                        span,
                        format!("`$.{name}` takes a collection and a function"),
                    );
                };
                let c = match self.eval(c, None, false) {
                    V::T(x, t) if matches!(self.e.base(&t), Ty::List(_) | Ty::Set(_)) => {
                        match self.items_of_term(x.clone(), &t) {
                            Some((items, kind, binder)) => V::Items(items, kind, binder),
                            None => V::T(x, t),
                        }
                    }
                    c => c,
                };
                let f = self.eval(f, None, false);
                let V::Items(items, kind, binder) = c else {
                    return self.fail(
                        span,
                        format!("`$.{name}` reads a collection the verifier knows here"),
                    );
                };
                let preds = match self.apply_each(&items, &kind, binder.as_ref(), &f, span) {
                    Some(x) => x,
                    None => return V::Undef,
                };
                if let Some((var, sort)) = &binder {
                    let g = items[0].guard.clone();
                    let p0 = preds[0].clone();
                    return match name {
                        "count" => {
                            let c = and(vec![g, p0]);
                            V::T(self.e.count_where(var, sort, c), Ty::Int)
                        }
                        "any" => V::T(self.e.exists(var, sort, and(vec![g, p0])), Ty::Bool),
                        _ => V::T(self.e.forall(var, sort, sx::implies(g, p0)), Ty::Bool),
                    };
                }
                match name {
                    "count" => {
                        self.e.counts = true;
                        let terms: Vec<Sx> = items
                            .iter()
                            .zip(&preds)
                            .map(|(it, p)| {
                                ite(and(vec![it.guard.clone(), p.clone()]), a("1"), a("0"))
                            })
                            .collect();
                        let n = sum(terms);
                        if !self.e.in_scope() {
                            self.show(span, "`$.count(..)` gives".into(), Some(n.clone()));
                        }
                        V::T(n, Ty::Int)
                    }
                    "any" => V::T(
                        or(items
                            .iter()
                            .zip(&preds)
                            .map(|(it, p)| and(vec![it.guard.clone(), p.clone()]))
                            .collect()),
                        Ty::Bool,
                    ),
                    _ => V::T(
                        and(items
                            .iter()
                            .zip(&preds)
                            .map(|(it, p)| sx::implies(it.guard.clone(), p.clone()))
                            .collect()),
                        Ty::Bool,
                    ),
                }
            }
            _ => self.fail(span, format!("the verifier doesn't read `$.{name}` yet")),
        }
    }

    fn items_method(
        &mut self,
        items: Vec<Item>,
        kind: ItemsKind,
        binder: Option<(Sx, Sx)>,
        name: &str,
        args: &[ir::Expr],
        span: Span,
    ) -> V {
        let Some(f) = args.first() else {
            return self.fail(span, format!("`.{name}` takes a function"));
        };
        let f = self.eval(f, None, false);
        match name {
            "filter" | "some" | "every" => {
                let Some(preds) = self.apply_each(&items, &kind, binder.as_ref(), &f, span) else {
                    return V::Undef;
                };
                if let (Some((var, sort)), "some" | "every") = (&binder, name) {
                    let g = items[0].guard.clone();
                    let p0 = preds[0].clone();
                    return if name == "some" {
                        V::T(self.e.exists(var, sort, and(vec![g, p0])), Ty::Bool)
                    } else {
                        V::T(self.e.forall(var, sort, sx::implies(g, p0)), Ty::Bool)
                    };
                }
                match name {
                    "filter" => V::Items(
                        items
                            .into_iter()
                            .zip(preds)
                            .map(|(it, p)| Item {
                                guard: and(vec![it.guard, p]),
                                key: it.key,
                                elem: it.elem,
                            })
                            .collect(),
                        kind,
                        binder,
                    ),
                    "some" => V::T(
                        or(items
                            .iter()
                            .zip(&preds)
                            .map(|(it, p)| and(vec![it.guard.clone(), p.clone()]))
                            .collect()),
                        Ty::Bool,
                    ),
                    _ => V::T(
                        and(items
                            .iter()
                            .zip(&preds)
                            .map(|(it, p)| sx::implies(it.guard.clone(), p.clone()))
                            .collect()),
                        Ty::Bool,
                    ),
                }
            }
            "find" => {
                let ItemsKind::Of(t) = kind.clone() else {
                    return self.fail(span, "`.find` on entries is checked in a later version");
                };
                let Some(preds) = self.apply_each(&items, &kind, binder.as_ref(), &f, span) else {
                    return V::Undef;
                };
                let opt = Ty::Optional(Box::new(t));
                match &binder {
                    None => {
                        // the first in order that matches
                        let mut acc = self.e.none(&opt);
                        for (it, p) in items.iter().zip(&preds).rev() {
                            let some = self.e.some(&opt, it.elem.clone());
                            acc = ite(and(vec![it.guard.clone(), p.clone()]), some, acc);
                        }
                        V::T(acc, opt)
                    }
                    Some((var, sort)) => self.find_unbounded(&items[0], &preds[0], var, sort, opt),
                }
            }
            "map" => {
                let Some(vals) = self.apply_values(&items, &kind, binder.as_ref(), &f, span) else {
                    return V::Undef;
                };
                let ty = vals.first().map(|(_, t)| t.clone()).unwrap_or(Ty::Error);
                let items = items
                    .into_iter()
                    .zip(vals)
                    .map(|(it, (x, _))| Item {
                        guard: it.guard,
                        key: None,
                        elem: x,
                    })
                    .collect();
                V::Items(items, ItemsKind::Of(ty), binder)
            }
            _ => self.fail(
                span,
                format!("the verifier doesn't read `.{name}` on a collection yet"),
            ),
        }
    }

    /// `.find` with no bound: a value that is none when no element
    /// matches, and otherwise the element at the first index that does.
    fn find_unbounded(&mut self, it: &Item, p: &Sx, var: &Sx, sort: &Sx, opt: Ty) -> V {
        let r = self.e.fresh_value("find", &opt);
        let hit = and(vec![it.guard.clone(), p.clone()]);
        let hit_all = hit.clone();
        let any = self.e.exists(var, sort, hit.clone());
        let some = self.e.is_some(&opt, r.clone());
        self.e.assume(None, eq(some.clone(), any));
        if *sort == a("Int") {
            let j = self.e.bound_var("j");
            let hit_j = read::replace_atom(&hit, var, &j);
            let earlier = and(vec![
                app("<=", vec![a("0"), j.clone()]),
                app("<", vec![j.clone(), var.clone()]),
            ]);
            let none_before = self.e.forall(&j, sort, sx::implies(earlier, not(hit_j)));
            let val = self.e.val(&opt, r.clone());
            let at = self.e.exists(
                var,
                sort,
                and(vec![hit, eq(it.elem.clone(), val), none_before]),
            );
            self.e.assume(None, sx::implies(some, at));
            self.e
                .register_find(r.clone(), &opt, var, hit_all, it.elem.clone());
        } else {
            let val = self.e.val(&opt, r.clone());
            let at = self
                .e
                .exists(var, sort, and(vec![hit, eq(it.elem.clone(), val)]));
            self.e.assume(None, sx::implies(some, at));
        }
        V::T(r, opt)
    }

    /// A one-parameter function applied to each item, as values.
    fn apply_values(
        &mut self,
        items: &[Item],
        kind: &ItemsKind,
        binder: Option<&(Sx, Sx)>,
        f: &V,
        span: Span,
    ) -> Option<Vec<(Sx, Ty)>> {
        let V::Lambda(params, body) = f else {
            self.fail(span, "pass an arrow function here");
            return None;
        };
        let [param] = params.as_slice() else {
            self.fail(span, "the function takes one parameter");
            return None;
        };
        let mut out = Vec::new();
        for it in items {
            let mark = self.vars.len();
            if !self.bind_param(param, kind, it, span) {
                return None;
            }
            let scope = binder.map(|(v, s)| self.e.enter(v.clone(), s.clone()));
            let raised = self.goals.len();
            let v = self.eval(body, None, false);
            if let Some(m) = scope {
                self.e.leave(m);
            }
            self.close_goals(raised, binder, &it.guard);
            self.vars.truncate(mark);
            match v {
                V::T(x, t) => out.push((x, t)),
                _ => {
                    self.fail(span, "the function must give a contract value");
                    return None;
                }
            }
        }
        Some(out)
    }

    /// The goals raised since `from`, while a function ran for any one
    /// element of a collection: each must hold for every element. For a
    /// listed element, which may be a place nothing is held at, each must
    /// hold when something is.
    fn close_goals(&mut self, from: usize, binder: Option<&(Sx, Sx)>, guard: &Sx) {
        let Some((var, sort)) = binder else {
            if guard.to_string() != "true" {
                for g in &mut self.goals[from..] {
                    g.1 = sx::implies(guard.clone(), g.1.clone());
                }
            }
            return;
        };
        for i in from..self.goals.len() {
            let x = self.goals[i].1.clone();
            let all = self.e.forall(var, sort, sx::implies(guard.clone(), x));
            self.goals[i].1 = all;
            self.goals[i].0 = format!("{}, for every element", self.goals[i].0);
        }
    }

    fn bind_param(&mut self, param: &Pattern, kind: &ItemsKind, it: &Item, span: Span) -> bool {
        match (param, kind) {
            (Pattern::Tuple(names), ItemsKind::Entries(kt, vt)) => {
                let vals = [
                    V::T(it.key.clone().unwrap_or(a("true")), kt.clone()),
                    V::T(it.elem.clone(), vt.clone()),
                ];
                for (n, v) in names.iter().zip(vals) {
                    if let Some(n) = n {
                        self.vars.push(Var {
                            name: n.clone(),
                            val: v,
                            mutable: false,
                        });
                    }
                }
                true
            }
            (Pattern::Name(n), ItemsKind::Of(t)) => {
                self.vars.push(Var {
                    name: n.clone(),
                    val: V::T(it.elem.clone(), t.clone()),
                    mutable: false,
                });
                true
            }
            _ => {
                self.fail(
                    span,
                    "entries come as `[key, value]`: write `([k, v]) => ..`",
                );
                false
            }
        }
    }

    /// A one-parameter function applied to each item, as booleans.
    fn apply_each(
        &mut self,
        items: &[Item],
        kind: &ItemsKind,
        binder: Option<&(Sx, Sx)>,
        f: &V,
        span: Span,
    ) -> Option<Vec<Sx>> {
        let V::Lambda(params, body) = f else {
            self.fail(span, "pass an arrow function here");
            return None;
        };
        let [param] = params.as_slice() else {
            self.fail(span, "the function takes one parameter");
            return None;
        };
        let mut out = Vec::new();
        for it in items {
            let mark = self.vars.len();
            if !self.bind_param(param, kind, it, span) {
                return None;
            }
            let scope = binder.map(|(v, s)| self.e.enter(v.clone(), s.clone()));
            let raised = self.goals.len();
            let v = self.eval(body, Some(&Ty::Bool), false);
            if let Some(m) = scope {
                self.e.leave(m);
            }
            self.close_goals(raised, binder, &it.guard);
            self.vars.truncate(mark);
            match v {
                V::T(x, t) if matches!(self.e.base(&t), Ty::Bool) => out.push(x),
                _ => {
                    self.fail(span, "the function must give a boolean");
                    return None;
                }
            }
        }
        Some(out)
    }

    /// Whether `now` changed `s` only where `changes` allows, as a fact;
    /// `None` when `changes` names all of it.
    fn frame(&mut self, act: &hir::ActionDef, s: DefId, now: &Sx, env: &Env) -> Option<Sx> {
        let ty = match &self.v.p.def(s).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => return None,
        };
        let before = self.e.state(s, StateView::Before);
        let mut keyed: Vec<(Sx, Option<Vec<String>>)> = Vec::new();
        for c in act.changes.iter().flatten() {
            let (root, steps) = location(c)?;
            if root != s {
                continue;
            }
            match steps.as_slice() {
                [] => return None,
                [Step::Key(k)] | [Step::Key(k), Step::Field(_)] => {
                    let Ty::Map(kt, _) = self.e.base(&ty) else {
                        return None;
                    };
                    let k = self.e.ex_as(k, &kt, env);
                    let field = match steps.as_slice() {
                        [_, Step::Field(f)] => Some(f.to_string()),
                        _ => None,
                    };
                    match keyed.iter_mut().find(|(x, _)| *x == k) {
                        Some((_, fs)) => match (fs.as_mut(), field) {
                            (Some(fs), Some(f)) => fs.push(f),
                            _ => *fs = None,
                        },
                        None => keyed.push((k, field.map(|f| vec![f]))),
                    }
                }
                _ => return None,
            }
        }
        let Ty::Map(_, vt) = self.e.base(&ty) else {
            return Some(eq(now.clone(), before));
        };
        let opt = Ty::Optional(vt.clone());
        let mut expected = before.clone();
        for (k, fields) in keyed {
            let old = app("select", vec![before.clone(), k.clone()]);
            let cur = app("select", vec![now.clone(), k.clone()]);
            let v = match fields {
                None => cur,
                Some(fs) => {
                    // the entry keeps its presence and its other fields
                    let Ty::Named { def, args } = self.e.base(&vt) else {
                        return None;
                    };
                    let all: Vec<(String, Ty)> = match &self.v.p.def(def).kind {
                        DefKind::Type(t) => match &t.body {
                            TypeBody::Record { fields, .. } => fields
                                .iter()
                                .map(|f| (f.name.clone(), f.ty.subst(&args)))
                                .collect(),
                            _ => return None,
                        },
                        _ => return None,
                    };
                    let oldv = self.e.val(&opt, old.clone());
                    let curv = self.e.val(&opt, cur.clone());
                    let mut xs = Vec::new();
                    for (f, ft) in &all {
                        let from = if fs.contains(f) {
                            curv.clone()
                        } else {
                            oldv.clone()
                        };
                        let x = self.e.field_of(&vt, from, f)?;
                        xs.push(self.bind(x, ft));
                    }
                    let c = hir::Expr {
                        kind: hir::ExprKind::Construct {
                            def,
                            variant: None,
                            args: xs,
                        },
                        ty: (*vt).clone(),
                        span: Span::at(0),
                    };
                    let env2 = self.env.clone();
                    let rebuilt = self.e.ex(&c, &env2);
                    let has = self.e.is_some(&opt, old.clone());
                    let some = self.e.some(&opt, rebuilt);
                    ite(has, some, old)
                }
            };
            expected = app("store", vec![expected, k, v]);
        }
        Some(eq(now.clone(), expected))
    }
}

/// A place `changes` names, as steps from a state.
enum Step<'h> {
    Key(&'h hir::Expr),
    Field(&'h str),
}

fn location(e: &hir::Expr) -> Option<(DefId, Vec<Step<'_>>)> {
    match &e.kind {
        hir::ExprKind::State { def, .. } => Some((*def, Vec::new())),
        hir::ExprKind::Index { expr, key } => {
            let (d, mut s) = location(expr)?;
            s.push(Step::Key(key));
            Some((d, s))
        }
        hir::ExprKind::Field { expr, name, .. } => {
            let (d, mut s) = location(expr)?;
            s.push(Step::Field(name));
            Some((d, s))
        }
        _ => None,
    }
}

fn field_ty(p: &Program, ty: &Ty, name: &str) -> Option<Ty> {
    match ty {
        Ty::Named { def, args } => match &p.def(*def).kind {
            DefKind::Type(t) => match &t.body {
                TypeBody::Record { fields, .. } => fields
                    .iter()
                    .find(|f| f.name == name)
                    .map(|f| f.ty.subst(args)),
                _ => None,
            },
            DefKind::Error(e) => e
                .fields
                .iter()
                .find(|f| f.name == name)
                .map(|f| f.ty.clone()),
            _ => None,
        },
        Ty::Record(fs) => fs.iter().find(|(n, _)| n == name).map(|(_, t)| t.clone()),
        _ => None,
    }
}

/// A function of another (non-Std) module that reads its state, called in
/// `e`: its qualified name.
fn reads_outside(p: &Program, m: ModuleId, e: &hir::Expr) -> Option<String> {
    let mut found = None;
    visit(e, &mut |x| {
        if let hir::ExprKind::Call { def, .. } = &x.kind
            && def.module != m
            && !p.module(def.module).is_std
            && let DefKind::Fn(f) = &p.def(*def).kind
            && (f.reads_state || f.body.is_none())
            && found.is_none()
        {
            found = Some(p.qualified_name(*def));
        }
    });
    found
}

fn mentions_eventually(e: &hir::Expr) -> bool {
    let mut found = false;
    visit(e, &mut |x| {
        if matches!(x.kind, hir::ExprKind::Eventually { .. }) {
            found = true;
        }
    });
    found
}

fn visit(e: &hir::Expr, f: &mut impl FnMut(&hir::Expr)) {
    use hir::ExprKind as K;
    f(e);
    match &e.kind {
        K::Unary { expr, .. } | K::Field { expr, .. } => visit(expr, f),
        K::Binary { lhs, rhs, .. } => {
            visit(lhs, f);
            visit(rhs, f);
        }
        K::Is { expr, .. } => visit(expr, f),
        K::If { cond, then, els } => {
            visit(cond, f);
            visit(then, f);
            visit(els, f);
        }
        K::When { error, cond } => {
            visit(error, f);
            visit(cond, f);
        }
        K::Index { expr, key } => {
            visit(expr, f);
            visit(key, f);
        }
        K::Call { args, .. } | K::Construct { args, .. } => args.iter().for_each(|a| visit(a, f)),
        K::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                visit(r, f);
            }
            args.iter().for_each(|a| visit(a, f));
        }
        K::Lambda { body, .. } => visit(body, f),
        _ => {}
    }
}

/// `x === null` or `x == null` (true: null when the test holds), and
/// `!==`/`!=` (false), on a plain variable.
/// Whether an expression names a value the code holds: a variable, or a
/// field of one.
fn names_a_value(e: &ir::Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Field {
            expr,
            optional: false,
            ..
        } => names_a_value(expr),
        _ => false,
    }
}

/// Whether `text` has `word` as a whole word.
fn mentions_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        let ok = |c: Option<char>| !c.is_some_and(|c| c.is_alphanumeric() || c == '_');
        ok(text[..i].chars().next_back()) && ok(text[i + word.len()..].chars().next())
    })
}

fn null_test(e: &ir::Expr) -> Option<(String, bool)> {
    let ExprKind::Binary { op, lhs, rhs } = &e.kind else {
        return None;
    };
    let is_null = |x: &ir::Expr| matches!(x.kind, ExprKind::Null | ExprKind::Undefined);
    let name = match (&lhs.kind, &rhs.kind) {
        (ExprKind::Var(n), _) if is_null(rhs) => n.clone(),
        (_, ExprKind::Var(n)) if is_null(lhs) => n.clone(),
        _ => return None,
    };
    match op {
        BinOp::Eq => Some((name, true)),
        BinOp::Ne => Some((name, false)),
        _ => None,
    }
}

fn is_num(t: &Ty) -> bool {
    matches!(t, Ty::Int | Ty::Time | Ty::Duration)
}

/// Types `===` compares by value in JavaScript.
fn primitive(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Int | Ty::Time | Ty::Duration | Ty::String | Ty::Id | Ty::Bool
    )
}

fn sum(terms: Vec<Sx>) -> Sx {
    match terms.len() {
        0 => a("0"),
        1 => terms.into_iter().next().unwrap(),
        _ => app("+", terms),
    }
}

fn count(items: &[Item], pred: impl Fn(&Item) -> Sx) -> Sx {
    sum(items
        .iter()
        .map(|it| ite(and(vec![it.guard.clone(), pred(it)]), a("1"), a("0")))
        .collect())
}

// ---- asking the solver

enum Answer {
    Holds,
    /// No state within the bound takes this path.
    Unreachable,
    Breaks {
        broken: Vec<String>,
        trace: Vec<String>,
    },
    Unknown(String),
}

/// What the questions about one path settled.
enum Checked {
    /// It holds for collections of every size.
    Proven,
    /// The bounded check's answer, and the size of state the example
    /// without a bound needed, when it gave one.
    Answered {
        size: Option<usize>,
        answer: Answer,
        /// A check the proof for every size couldn't decide, in words.
        undecided: Option<String>,
    },
}

/// Ask every path's questions, several paths at once. Each path asks
/// without a bound first; when that hasn't answered within a second, the
/// bounded check starts beside it, and is stopped if the first proves the
/// path. The answers are those that asking one by one gives.
fn check_paths(
    solver: &usef_solver::Solver,
    paths: &[PathResult],
    unbounded: &[Option<PathResult>],
    retries: bool,
    progress: &(dyn Fn(usize) + Sync),
) -> Result<Vec<Checked>, usef_solver::NotFound> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<Result<Checked, usef_solver::NotFound>>>> =
        paths.iter().map(|_| Mutex::new(None)).collect();
    let workers = usef_solver::slots::count().min(paths.len()).max(1);
    progress(0);
    std::thread::scope(|sc| {
        for _ in 0..workers {
            sc.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= paths.len() {
                        break;
                    }
                    let c = check_path(solver, &paths[i], unbounded[i].as_ref(), retries);
                    *results[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(c);
                    progress(done.fetch_add(1, Ordering::Relaxed) + 1);
                }
            });
        }
    });
    results
        .into_iter()
        .map(|m| {
            m.into_inner()
                .unwrap_or_else(|e| e.into_inner())
                .expect("every path checked")
        })
        .collect()
}

fn check_path(
    solver: &usef_solver::Solver,
    r: &PathResult,
    u: Option<&PathResult>,
    retries: bool,
) -> Result<Checked, usef_solver::NotFound> {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc::RecvTimeoutError;
    let Some(u) = u else {
        return Ok(Checked::Answered {
            size: None,
            answer: solve(solver, r)?,
            undecided: None,
        });
    };
    std::thread::scope(|sc| {
        let (tx, rx) = std::sync::mpsc::channel();
        sc.spawn(move || {
            let _ = tx.send(prove_unbounded(solver, u, retries));
        });
        let first = match rx.recv_timeout(std::time::Duration::from_secs(1)) {
            Ok(x) => Some(x?),
            Err(RecvTimeoutError::Timeout) => None,
            Err(RecvTimeoutError::Disconnected) => unreachable!("the sender answers"),
        };
        if let Some(found) = first {
            return Ok(match found {
                None => Checked::Proven,
                Some((size, undecided)) => Checked::Answered {
                    size,
                    answer: solve(solver, r)?,
                    undecided,
                },
            });
        }
        let stop = Arc::new(AtomicBool::new(false));
        // The proof isn't there yet, so an example is looked for beside
        // it, in the background: when the proof comes, that work was for
        // nothing, and it must not have slowed the proof down.
        let bounded_solver = solver.with_cancel(stop.clone()).in_background();
        let (btx, brx) = std::sync::mpsc::channel();
        sc.spawn(move || {
            let _ = btx.send(solve(&bounded_solver, r));
        });
        let found = rx.recv().expect("the sender answers")?;
        match found {
            None => {
                stop.store(true, Ordering::Relaxed);
                Ok(Checked::Proven)
            }
            Some((size, undecided)) => Ok(Checked::Answered {
                size,
                answer: brx.recv().expect("the sender answers")?,
                undecided,
            }),
        }
    })
}

fn solve(solver: &usef_solver::Solver, r: &PathResult) -> Result<Answer, usef_solver::NotFound> {
    use usef_solver::Answer as A;
    // a path no state reaches keeps everything; say so when the bound
    // may be why
    let t0 = std::time::Instant::now();
    let quick = solver.with_timeout(solver.timeout().min(std::time::Duration::from_secs(5)));
    let mut extra = String::new();
    if !r.lazy.is_empty() {
        let ids: Vec<String> = r
            .lazy
            .iter()
            .flat_map(|(ok, x)| [ok.to_string(), x.to_string()])
            .collect();
        extra.push_str(&format!(
            "(echo \"--ids--\")\n(get-value ({}))\n",
            ids.join(" ")
        ));
    }
    extra.push_str(&value_queries(r));
    // Plain names first, which give readable counterexamples (only a
    // counterexample counts there: the names restrict the search); then
    // the relaxation, whose "holds" is final; then everything in full.
    #[derive(PartialEq)]
    enum Try {
        Pooled,
        Relaxed,
        Full,
    }
    let attempts: Vec<(Try, &String)> = if r.lazy.is_empty() {
        vec![(Try::Full, &r.script_full)]
    } else {
        vec![
            (Try::Pooled, &r.script_pooled),
            (Try::Relaxed, &r.script_relaxed),
            (Try::Full, &r.script_full),
        ]
    };
    let mut last = String::from("the solver couldn't decide");
    let debug = |i: usize, script: &str, text: &str| {
        if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
            let _ = std::fs::write(
                std::env::temp_dir()
                    .join(format!("usef-verify-{}-{i}.smt2", r.what.replace(' ', "_"))),
                format!("{script}{extra}"),
            );
            eprintln!(
                "{}: attempt {i}: {} ({:?})",
                r.what,
                text.lines().next().unwrap_or(""),
                t0.elapsed()
            );
        }
    };
    // what one attempt's answer settles: `None` to go on to the next
    let judge = |kind: &Try,
                 script: &str,
                 text: &str,
                 last: &mut String|
     -> Result<Option<Answer>, usef_solver::NotFound> {
        Ok(match usef_solver::parse_answer(text) {
            A::Unsat { .. } if *kind == Try::Pooled => None,
            A::Unsat { .. } => Some(Answer::Holds),
            A::Sat => {
                if !r.lazy.is_empty() && !ids_ok(text, r.lazy.len()) {
                    if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
                        eprintln!("{}: ids don't fit ({} flags)", r.what, r.lazy.len());
                    }
                    return Ok(None);
                }
                // loose only in `.scale`: an example whose numbers have at
                // most 12 places is a real one
                if r.approx.len() == 1
                    && r.approx[0] == usef_logic::enc::SCALE_LOOSE
                    && let Some(exact) = &r.exact_scales
                {
                    let at = script.rfind("(check-sat)").unwrap_or(script.len());
                    let again = format!("{}{exact}{}{extra}", &script[..at], &script[at..]);
                    let text = solver.run(&again)?;
                    if usef_solver::parse_answer(&text) == A::Sat
                        && (r.lazy.is_empty() || ids_ok(&text, r.lazy.len()))
                    {
                        return Ok(Some(breaks(r, &values_after(&text))));
                    }
                }
                if !r.approx.is_empty() {
                    return Ok(Some(Answer::Unknown(format!(
                        "a counterexample may exist, but it leans on parts encoded loosely: {}",
                        r.approx.join("; ")
                    ))));
                }
                Some(breaks(r, &values_after(text)))
            }
            A::Unknown { reason } => {
                *last = reason;
                None
            }
        })
    };
    // Everything side by side: the two reach checks and the attempts. The
    // answer is the one asking them in turn gives, only sooner.
    //
    // Reach first: the path is reached unless the first check says "sat"
    // or, failing that, the second says "unsat". A path no state reaches
    // keeps everything; say so (when the bound may be why) and nothing
    // else counts.
    //
    // Then the attempts: an attempt's answer is taken once every attempt
    // before it has answered without settling the path. A full "unsat"
    // settles it at once: then no model of the others fits its ids, so none
    // of them can settle it otherwise.
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    let jobs: Vec<(&usef_solver::Solver, String)> = [
        (&quick, r.reach_script.0.clone()),
        (&quick, r.reach_script.1.clone()),
    ]
    .into_iter()
    .chain(attempts.iter().map(|(kind, script)| {
        // plain names are only worth a quick look
        let base = if *kind == Try::Pooled { &quick } else { solver };
        (base, format!("{script}{extra}"))
    }))
    .collect();
    let stops: Vec<Arc<AtomicBool>> = jobs
        .iter()
        .map(|_| Arc::new(AtomicBool::new(false)))
        .collect();
    let stop_all = || {
        for s in &stops {
            s.store(true, Ordering::Relaxed);
        }
    };
    let unreached = || {
        if r.counts {
            Answer::Unreachable
        } else {
            Answer::Holds
        }
    };
    std::thread::scope(|sc| {
        let (tx, rx) = std::sync::mpsc::channel();
        for (i, (base, input)) in jobs.iter().enumerate() {
            let tx = tx.clone();
            let s = base.with_cancel(stops[i].clone());
            sc.spawn(move || {
                let _ = tx.send((i, s.run(input)));
            });
        }
        drop(tx);
        // the threads are joined when the scope ends: stop them first
        let answer = (|| {
            let mut reach: [Option<A>; 2] = [None, None];
            // per attempt: not answered yet, or what its answer settles
            let mut settled: Vec<Option<Option<Answer>>> = attempts.iter().map(|_| None).collect();
            // what the attempts settle, once they do
            let mut found: Option<Answer> = None;
            while let Ok((i, text)) = rx.recv() {
                let text = text?;
                if i < 2 {
                    reach[i] = Some(usef_solver::parse_answer(&text));
                } else {
                    let (kind, script) = &attempts[i - 2];
                    debug(i - 2, script, &text);
                    if *kind == Try::Full
                        && matches!(usef_solver::parse_answer(&text), A::Unsat { .. })
                    {
                        found = Some(Answer::Holds);
                    } else if found.is_none() {
                        settled[i - 2] = Some(judge(kind, script, &text, &mut last)?);
                        let first = settled
                            .iter()
                            .position(|s| !matches!(s, Some(None)))
                            .filter(|&j| settled[j].is_some());
                        if let Some(Some(Some(a))) = first.map(|j| settled[j].take()) {
                            found = Some(a);
                        }
                        if settled.iter().all(|s| matches!(s, Some(None))) {
                            found = Some(Answer::Unknown(last.clone()));
                        }
                    }
                }
                let reached = match &reach {
                    [Some(A::Sat), _] => Some(true),
                    [Some(_), Some(second)] => Some(!matches!(second, A::Unsat { .. })),
                    _ => None,
                };
                match reached {
                    Some(false) => {
                        if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
                            eprintln!("{}: not reached ({:?})", r.what, t0.elapsed());
                        }
                        return Ok(unreached());
                    }
                    Some(true) if found.is_some() => return Ok(found.take().unwrap()),
                    _ => {}
                }
            }
            Ok(found.unwrap_or(Answer::Unknown(last)))
        })();
        stop_all();
        answer
    })
    .and_then(|answer| match answer {
        Answer::Unknown(_) => Ok(example(solver, r)?.unwrap_or(answer)),
        _ => Ok(answer),
    })
}

/// How long the second solver may look for an example, and how long it
/// may take to check the one it found.
const EXAMPLE_TIME: std::time::Duration = std::time::Duration::from_secs(300);
const SECOND_LOOK: std::time::Duration = std::time::Duration::from_secs(60);

/// An example for a path Z3 couldn't decide, from cvc5 when it is
/// installed. `None` when there is no second solver or it settles nothing.
///
/// Z3 is asked the question with its trusted facts as "for every"; on
/// states held in an outside module it then finds neither a proof nor an
/// example. Here every such fact is stated for each value in the question
/// it applies to ([`usef_logic::ground`]), which says less than the
/// question, never more. So "no example" is final. An example is only a
/// candidate, since a fact may apply to a value nothing stated it for:
/// its values go back into the question as asked, facts in full, and one
/// the solver refutes there is thrown away.
fn example(
    solver: &usef_solver::Solver,
    r: &PathResult,
) -> Result<Option<Answer>, usef_solver::NotFound> {
    use usef_solver::Answer as A;
    let debug = std::env::var_os("USEF_DEBUG_VERIFY").is_some();
    let Some(cvc5) = solver.cvc5(EXAMPLE_TIME) else {
        return Ok(None);
    };
    // The question to find an example of. When it is loose only in
    // `.scale`, numbers are kept to 12 places, where `.scale` is exact:
    // an example is then a real one, and "no example" says nothing of
    // longer numbers.
    let at = r
        .script_full
        .rfind("(check-sat)")
        .unwrap_or(r.script_full.len());
    let (question, narrowed) = match (&r.approx[..], &r.exact_scales) {
        ([], _) => (r.script_full[..at].to_string(), false),
        ([only], Some(exact)) if only == usef_logic::enc::SCALE_LOOSE => {
            (format!("{}{exact}", &r.script_full[..at]), true)
        }
        _ => {
            if debug {
                eprintln!("{}: example: not looked for, loose: {:?}", r.what, r.approx);
            }
            return Ok(None);
        }
    };
    let t0 = std::time::Instant::now();
    let Some(g) = usef_logic::ground::ground(&format!("{question}(check-sat)\n")) else {
        if debug {
            eprintln!("{}: example: the facts can't be stated by value", r.what);
        }
        return Ok(None);
    };
    // values that can be written back: not maps, and no value of a type
    // the question only names
    let pins: Vec<&str> = g
        .consts
        .iter()
        .filter(|(_, sort)| !matches!(sort, Sx::L(xs) if xs.first() == Some(&sx::a("Array"))))
        .map(|(n, _)| n.as_str())
        .collect();
    let mut script = format!("{}(check-sat)\n", g.before_check);
    if !r.lazy.is_empty() {
        let ids: Vec<String> = r
            .lazy
            .iter()
            .flat_map(|(ok, x)| [ok.to_string(), x.to_string()])
            .collect();
        script.push_str(&format!(
            "(echo \"--ids--\")\n(get-value ({}))\n",
            ids.join(" ")
        ));
    }
    let terms = value_terms(r);
    script.push_str(&format!(
        "(echo \"--values--\")\n(get-value ({}))\n(echo \"--pins--\")\n(get-value ({}))\n",
        terms.join(" "),
        pins.join(" ")
    ));
    let text = cvc5.run(&script)?;
    if debug {
        let _ = std::fs::write(
            std::env::temp_dir().join(format!(
                "usef-verify-{}-example.smt2",
                r.what.replace(' ', "_")
            )),
            &script,
        );
        eprintln!(
            "{}: example ({} facts by value): {} ({:?})",
            r.what,
            g.instances,
            text.lines().next().unwrap_or(""),
            t0.elapsed()
        );
    }
    match usef_solver::parse_answer(&text) {
        A::Unsat { .. } if !narrowed => return Ok(Some(Answer::Holds)),
        A::Unsat { .. } | A::Unknown { .. } => return Ok(None),
        A::Sat => {}
    }
    if !r.lazy.is_empty() && !ids_ok(&text, r.lazy.len()) {
        return Ok(None);
    }
    let (Some(values), Some(pinned)) = (
        answers(&text, "--values--", &terms),
        answers(&text, "--pins--", &pins),
    ) else {
        return Ok(None);
    };
    // the second look: the question as asked, at the example's values
    let mut again = question;
    for (name, value) in &pinned {
        if !writable(value) {
            continue;
        }
        again.push_str(&format!("(assert (= {name} {value}))\n"));
    }
    again.push_str("(check-sat)\n");
    let t1 = std::time::Instant::now();
    let second = usef_solver::parse_answer(&cvc5.with_timeout(SECOND_LOOK).run(&again)?);
    if debug {
        eprintln!("{}: second look: {second:?} ({:?})", r.what, t1.elapsed());
    }
    match second {
        A::Unsat { .. } => return Ok(None),
        // a question the solver won't read checks nothing
        A::Unknown { reason } if reason.contains("rejected") => return Ok(None),
        _ => {}
    }
    Ok(Some(breaks(r, &values)))
}

/// The values printed after `marker`, one per term asked, under the
/// terms as they were asked (a solver may print a name another way).
fn answers<T: AsRef<str>>(text: &str, marker: &str, asked: &[T]) -> Option<Vec<(Sx, Sx)>> {
    let body: String = text
        .lines()
        .skip_while(|l| !l.contains(marker))
        .skip(1)
        .take_while(|l| !l.trim_start().starts_with("\"--") && !l.trim_start().starts_with("--"))
        .collect::<Vec<_>>()
        .join("\n");
    let Sx::L(pairs) = sx::parse(body.trim())? else {
        return None;
    };
    if pairs.len() != asked.len() {
        return None;
    }
    asked
        .iter()
        .zip(pairs)
        .map(|(t, p)| match p {
            Sx::L(mut kv) if kv.len() == 2 => Some((Sx::A(t.as_ref().to_string()), kv.pop()?)),
            _ => None,
        })
        .collect()
}

/// Whether a model value can be written into a script: no value the
/// solver made up for a type the script only names (`@Cell_4`).
fn writable(v: &Sx) -> bool {
    match v {
        Sx::A(s) => !s.trim_start_matches('|').starts_with('@'),
        Sx::L(xs) => xs.iter().all(writable),
    }
}

/// What is known of a path that wasn't proven for every size: the size
/// of state its example needs, when there is one, and the first check
/// that wasn't decided, in words, when one is known.
type Unproven = (Option<usize>, Option<String>);

/// Whether a path holds for collections of every size. Only "no
/// example" counts: examples from quantified facts may be partial.
///
/// `None` when it holds; otherwise the size of state its example needs
/// (the biggest count in it) and the check that wasn't decided.
fn prove_unbounded(
    solver: &usef_solver::Solver,
    r: &PathResult,
    retries: bool,
) -> Result<Option<Unproven>, usef_solver::NotFound> {
    let t0 = std::time::Instant::now();
    let s = solver.with_timeout(solver.timeout().min(std::time::Duration::from_secs(10)));
    let mut script = r.script_relaxed.clone();
    if !r.ground_counts.is_empty() {
        let ts: Vec<String> = r.ground_counts.iter().map(|t| t.to_string()).collect();
        script.push_str(&format!(
            "(echo \"--values--\")\n(get-value ({}))\n",
            ts.join(" ")
        ));
    }
    if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
        let _ = std::fs::write(
            std::env::temp_dir().join(format!(
                "usef-verify-{}-unbounded.smt2",
                r.what.replace(' ', "_")
            )),
            &r.script_relaxed,
        );
    }
    // Two ways to the same proof, side by side: every goal in one
    // question, which is answered at once or not at all, and every goal
    // on its own (the path holds when each of them does; a question with
    // one goal in it is far easier than one with all). The first proof
    // stops the other way.
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    enum Way {
        Whole(Result<String, usef_solver::NotFound>),
        Each(Result<Option<Option<String>>, usef_solver::NotFound>),
    }
    let (stop_whole, stop_each) = (
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    );
    let whole_solver = s.with_cancel(stop_whole.clone());
    let each_solver = solver.with_cancel(stop_each.clone());
    let (script, whole_solver, each_solver) = (&script, &whole_solver, &each_solver);
    let (text, undecided) = std::thread::scope(|sc| {
        let (tx, rx) = std::sync::mpsc::channel();
        let tx2 = tx.clone();
        sc.spawn(move || {
            let _ = tx.send(Way::Whole(whole_solver.run(script)));
        });
        sc.spawn(move || {
            let _ = tx2.send(Way::Each(each_goal(each_solver, r, retries)));
        });
        let (mut text, mut each) = (None, None);
        let stop = || {
            stop_whole.store(true, Ordering::Relaxed);
            stop_each.store(true, Ordering::Relaxed);
        };
        while text.is_none() || each.is_none() {
            match rx.recv().expect("both ways answer") {
                Way::Whole(t) => {
                    let t = match t {
                        Ok(t) => t,
                        Err(e) => {
                            stop();
                            return Err(e);
                        }
                    };
                    if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
                        eprintln!(
                            "{}: unbounded: {} ({:?})",
                            r.what,
                            t.lines().next().unwrap_or(""),
                            t0.elapsed()
                        );
                    }
                    if let usef_solver::Answer::Unsat { .. } = usef_solver::parse_answer(&t) {
                        stop();
                        return Ok(None);
                    }
                    text = Some(t);
                }
                Way::Each(found) => match found {
                    Err(e) => {
                        stop();
                        return Err(e);
                    }
                    Ok(None) => {
                        stop();
                        return Ok(None);
                    }
                    Ok(Some(undecided)) => each = Some(undecided),
                },
            }
        }
        Ok(Some((text.unwrap_or_default(), each.unwrap_or_default())))
    })?
    .map_or((String::new(), None), |(t, u)| (t, Some(u)));
    let Some(undecided) = undecided else {
        return Ok(None);
    };
    let size = values_after(&text)
        .iter()
        .filter_map(|(_, v)| v.to_string().parse::<usize>().ok())
        .max();
    Ok(Some((size, undecided)))
}

/// Whether every goal of a path holds for collections of every size,
/// each asked alone: the same facts, and only that goal's definition.
fn each_goal(
    solver: &usef_solver::Solver,
    r: &PathResult,
    retries: bool,
) -> Result<Option<Option<String>>, usef_solver::NotFound> {
    let lines: Vec<&str> = r.script_relaxed.lines().collect();
    let define = |l: &str| -> Option<String> {
        let rest = l.strip_prefix("(assert (= |goal!")?;
        Some(rest[..rest.find('|')?].to_string())
    };
    let goals: Vec<String> = lines.iter().filter_map(|l| define(l)).collect();
    // how many facts were known when each goal was raised, and how many
    // there are: the facts are the first asserted lines, in that order
    let marks: Vec<(usize, Vec<usize>)> = lines
        .iter()
        .filter_map(|l| {
            let rest = l.strip_prefix("; @")?;
            let (facts, conds) = rest.split(' ').next()?.split_once(':')?;
            let conds = conds
                .split(',')
                .filter_map(|n| n.parse::<usize>().ok())
                .collect();
            Some((facts.parse::<usize>().ok()?, conds))
        })
        .collect();
    let total: Option<usize> = lines
        .iter()
        .find_map(|l| l.strip_prefix("; @asserts ")?.trim().parse().ok());
    let all = lines
        .iter()
        .filter(|l| {
            l.starts_with("(assert (not (and |goal!") || l.starts_with("(assert (not |goal!")
        })
        .count();
    if goals.is_empty() || all != 1 {
        return Ok(Some(None));
    }
    let t0 = std::time::Instant::now();
    let s = solver.with_timeout(solver.timeout().min(std::time::Duration::from_secs(30)));
    let failed = std::sync::atomic::AtomicBool::new(false);
    let undecided: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
    let missing = std::sync::Mutex::new(None);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let workers = usef_solver::slots::count().min(goals.len()).max(1);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    if i >= goals.len() || failed.load(std::sync::atomic::Ordering::SeqCst) {
                        return;
                    }
                    let g = &goals[i];
                    // the facts that pair two counts or two finds help
                    // the goals about them and slow the others, so a
                    // goal that isn't decided with them is asked again
                    // without (fewer facts: a proof is still a proof)
                    let paired = |l: &str| {
                        l.starts_with("(assert ")
                            && (l.contains("|sent!") || l.contains("|differs!"))
                    };
                    let mark = match (marks.get(i), total) {
                        (Some((m, conds)), Some(t)) if marks.len() == goals.len() && *m < t => {
                            Some((*m, t, conds))
                        }
                        _ => None,
                    };
                    let build = |all: bool, early: bool, part: Option<&str>| -> String {
                        let mut script = String::new();
                        let mut fact = 0usize;
                        for l in &lines {
                            // only what was known when the goal was
                            // raised: the later facts are left out
                            if l.starts_with("(assert ")
                                && let Some((m, t, conds)) = mark
                            {
                                let at = fact;
                                fact += 1;
                                if early && at >= m && at < t && !conds.contains(&at) {
                                    continue;
                                }
                            }
                            // (the option that asks for cores stays: with
                            // it the solver keeps the facts apart, and
                            // proves far more of these)
                            if l.starts_with("(get-") || l.starts_with("(echo ") {
                                continue;
                            }
                            if !all && paired(l) {
                                continue;
                            }
                            match define(l) {
                                Some(other) if other != *g => continue,
                                Some(_) if part.is_some() => {
                                    let part = part.unwrap_or_default();
                                    script.push_str(&format!("(assert (= |goal!{g}| {part}))\n"));
                                    continue;
                                }
                                _ => {}
                            }
                            if l.starts_with("(assert (not (and |goal!")
                                || l.starts_with("(assert (not |goal!")
                            {
                                script.push_str(&format!("(assert (not |goal!{g}|))\n"));
                            } else {
                                script.push_str(l);
                                script.push('\n');
                            }
                        }
                        script
                    };
                    let has_paired = lines.iter().any(|l| paired(l));
                    let parts = lines
                        .iter()
                        .find(|l| define(l).as_deref() == Some(g.as_str()))
                        .map(|l| conjuncts(l, g))
                        .unwrap_or_default();
                    // one question: no example means the goal (or the
                    // part of it) holds
                    let ask = |s: &usef_solver::Solver,
                               all: bool,
                               early: bool,
                               part: Option<&str>,
                               seed: u32|
                     -> bool {
                        if (early && mark.is_none()) || (!all && !has_paired) {
                            return false;
                        }
                        if missing.lock().unwrap().is_some() {
                            return false;
                        }
                        let mut script = build(all, early, part);
                        if seed != 0 {
                            script
                                .insert_str(0, &format!("(set-option :smt.random_seed {seed})\n"));
                        }
                        let kind = if early {
                            "-early"
                        } else if all {
                            ""
                        } else {
                            "-unpaired"
                        };
                        let debug = std::env::var_os("USEF_DEBUG_VERIFY").is_some();
                        if debug && part.is_none() && seed == 0 {
                            let _ = std::fs::write(
                                std::env::temp_dir().join(format!(
                                    "usef-verify-{}-goal{g}{kind}.smt2",
                                    r.what.replace(' ', "_"),
                                )),
                                &script,
                            );
                        }
                        let t1 = std::time::Instant::now();
                        match s.run(&script) {
                            Ok(text) => {
                                let ok = matches!(
                                    usef_solver::parse_answer(&text),
                                    usef_solver::Answer::Unsat { .. }
                                );
                                if debug {
                                    eprintln!(
                                        "{}: goal {g}{}{kind} seed {seed}: {} ({:?})",
                                        r.what,
                                        if part.is_some() {
                                            " (a part)"
                                        } else {
                                            " alone"
                                        },
                                        text.lines().next().unwrap_or(""),
                                        t1.elapsed()
                                    );
                                }
                                ok
                            }
                            Err(e) => {
                                *missing.lock().unwrap() = Some(e);
                                false
                            }
                        }
                    };
                    // Three ways: from what was known when the code
                    // reached the goal, from everything on the path, and
                    // that without the facts that pair counts. Which of
                    // the first two finds the proof can't be told ahead
                    // (fewer facts are a shorter search, unless the one
                    // that was needed is among those left out), so they
                    // are asked side by side and the first proof stops
                    // the other.
                    let either = |part: Option<&str>, seed: u32| -> bool {
                        use std::sync::Arc;
                        use std::sync::atomic::{AtomicBool, Ordering};
                        // (with another seed, only from everything)
                        let ways: &[bool] = if seed == 0 && mark.is_some() {
                            &[true, false]
                        } else {
                            &[false]
                        };
                        let stop = Arc::new(AtomicBool::new(false));
                        let solver = s.with_cancel(stop.clone());
                        let (solver, ask, stop) = (&solver, &ask, &stop);
                        let proven = std::thread::scope(|sc| {
                            let asked: Vec<_> = ways
                                .iter()
                                .map(|&early| {
                                    sc.spawn(move || {
                                        let ok = ask(solver, true, early, part, seed);
                                        if ok {
                                            stop.store(true, Ordering::Relaxed);
                                        }
                                        ok
                                    })
                                })
                                .collect();
                            asked
                                .into_iter()
                                .map(|h| h.join().unwrap_or(false))
                                .collect::<Vec<bool>>()
                                .contains(&true)
                        });
                        proven || ask(&s, false, false, part, seed)
                    };
                    // A goal the solver can't decide is asked again part
                    // by part when it says several things at once, and
                    // then with other seeds: the solver's search for a
                    // proof takes many arbitrary turns, a seed changes
                    // them, and a proof found with any seed is a proof.
                    let mut ok = false;
                    let seeds: &[u32] = if retries { &[0, 7, 3, 1] } else { &[0] };
                    for &seed in seeds {
                        ok = either(None, seed)
                            || (parts.len() > 1
                                && parts.iter().all(|part| either(Some(part), seed)));
                        if ok || missing.lock().unwrap().is_some() {
                            break;
                        }
                    }
                    if !ok {
                        failed.store(true, std::sync::atomic::Ordering::SeqCst);
                        let said = g.parse::<usize>().ok().and_then(|n| r.goals.get(n));
                        if let Some((_, text)) = said {
                            undecided
                                .lock()
                                .unwrap_or_else(|e| e.into_inner())
                                .get_or_insert_with(|| text.clone());
                        }
                    }
                }
            });
        }
    });
    if let Some(e) = missing.into_inner().unwrap() {
        return Err(e);
    }
    let ok = !failed.load(std::sync::atomic::Ordering::SeqCst);
    if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
        eprintln!(
            "{}: unbounded, each of {} goals alone: {} ({:?})",
            r.what,
            goals.len(),
            if ok { "all hold" } else { "not all" },
            t0.elapsed()
        );
    }
    Ok(if ok {
        None
    } else {
        Some(undecided.into_inner().unwrap_or_else(|e| e.into_inner()))
    })
}

/// The things a goal's definition line says, when it is an `and` of
/// several: each as its own term.
fn conjuncts(line: &str, g: &str) -> Vec<String> {
    let head = format!("(assert (= |goal!{g}| (and ");
    let Some(rest) = line.strip_prefix(&head) else {
        return Vec::new();
    };
    // without the three closing brackets of `(assert (= .. (and ..)))`
    let Some(body) = rest.strip_suffix(")))") else {
        return Vec::new();
    };
    let mut parts = Vec::new();
    let (mut depth, mut quoted, mut barred, mut start) = (0usize, false, false, None);
    for (i, ch) in body.char_indices() {
        if quoted {
            quoted = ch != '"';
        } else if barred {
            barred = ch != '|';
        } else {
            match ch {
                '"' => quoted = true,
                '|' => barred = true,
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        if start.is_none() && !ch.is_whitespace() {
            start = Some(i);
        }
        if depth == 0
            && !quoted
            && !barred
            && let Some(from) = start
        {
            let next = body[i + ch.len_utf8()..].chars().next();
            if next.is_none_or(char::is_whitespace) {
                parts.push(body[from..i + ch.len_utf8()].to_string());
                start = None;
            }
        }
    }
    parts
}

/// Replay a path on a pinned state: everything is exact there, so an
/// example is a real counterexample.
fn replay(
    solver: &usef_solver::Solver,
    r: &PathResult,
) -> Result<Option<Answer>, usef_solver::NotFound> {
    if !r.approx.is_empty() || !r.lazy.is_empty() {
        if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
            eprintln!(
                "{}: no replay: {:?}, {} ids",
                r.what,
                r.approx,
                r.lazy.len()
            );
        }
        return Ok(None);
    }
    let t0 = std::time::Instant::now();
    let script = format!("{}{}", r.script_relaxed, value_queries(r));
    let text = solver.run(&script)?;
    if std::env::var_os("USEF_DEBUG_VERIFY").is_some() {
        let _ = std::fs::write(
            std::env::temp_dir().join(format!(
                "usef-verify-{}-replay.smt2",
                r.what.replace(' ', "_")
            )),
            &script,
        );
        eprintln!(
            "{}: replay: {} ({:?})",
            r.what,
            text.lines().next().unwrap_or(""),
            t0.elapsed()
        );
    }
    Ok(match usef_solver::parse_answer(&text) {
        usef_solver::Answer::Sat => Some(breaks(r, &values_after(&text))),
        _ => None,
    })
}

/// Sizes worth a replay when the check without a bound gave none: the
/// whole numbers the code writes, past the bound (at most three).
fn size_hints(r: &PathResult, bound: usize) -> Vec<usize> {
    let mut out: Vec<usize> = r
        .numbers
        .iter()
        .copied()
        .filter(|n| *n > bound && *n <= MAX_REPLAY)
        .collect();
    out.sort_unstable();
    out.dedup();
    out.truncate(3);
    out
}

/// What to print after a check to show a counterexample.
fn value_queries(r: &PathResult) -> String {
    format!(
        "(echo \"--values--\")\n(get-value ({}))\n",
        value_terms(r).join(" ")
    )
}

/// The terms whose values show a counterexample, in the order asked.
fn value_terms(r: &PathResult) -> Vec<String> {
    let mut terms = Vec::new();
    for (g, _) in &r.goals {
        terms.push(g.clone());
    }
    for s in &r.shows {
        if let Some(t) = &s.term {
            terms.push(t.to_string());
        }
        for (p, k, v) in &s.entries {
            terms.extend([p.to_string(), k.to_string(), v.to_string()]);
        }
    }
    terms
}

/// The `(get-value ..)` pairs printed after the marker.
fn values_after(text: &str) -> Vec<(Sx, Sx)> {
    let Some(at) = text.find("--values--") else {
        return Vec::new();
    };
    let rest = &text[at + "--values--".len()..];
    let Some(Sx::L(pairs)) = sx::parse(rest.trim()) else {
        return Vec::new();
    };
    pairs
        .into_iter()
        .filter_map(|p| match p {
            Sx::L(mut kv) if kv.len() == 2 => {
                let v = kv.pop()?;
                let k = kv.pop()?;
                Some((k, v))
            }
            _ => None,
        })
        .collect()
}

/// Whether each lazy Id flag in a relaxed model matches its string.
fn ids_ok(text: &str, lazy: usize) -> bool {
    let values: String = text
        .lines()
        .skip_while(|l| !l.contains("--ids--"))
        .skip(1)
        .take_while(|l| !l.contains("--values--"))
        .filter(|l| !l.trim_start().starts_with("(error"))
        .collect::<Vec<_>>()
        .join("\n");
    let Some(Sx::L(pairs)) = sx::parse(&values) else {
        return false;
    };
    if pairs.len() != lazy * 2 {
        return false;
    }
    pairs.chunks(2).all(|pair| {
        let value = |x: &Sx| match x {
            Sx::L(p) if p.len() == 2 => match &p[1] {
                Sx::A(v) => Some(v.clone()),
                _ => None,
            },
            _ => None,
        };
        let (Some(flag), Some(lit)) = (value(&pair[0]), value(&pair[1])) else {
            return false;
        };
        let Some(text) = sx::unquote(&lit) else {
            return false;
        };
        (flag == "true") == usef_logic::enc::is_id_chars(&text)
    })
}

fn breaks(r: &PathResult, values: &[(Sx, Sx)]) -> Answer {
    let lookup = |t: &str| -> Option<String> {
        values
            .iter()
            .find(|(k, _)| k.to_string() == t)
            .map(|(_, v)| pretty(v))
    };
    let broken = r
        .goals
        .iter()
        .filter(|(g, _)| lookup(g).as_deref() == Some("false"))
        .map(|(_, text)| text.clone())
        .collect();
    let mut trace = Vec::new();
    for s in &r.shows {
        let at = if s.line == 0 {
            String::new()
        } else {
            format!("line {}: ", s.line)
        };
        if !s.entries.is_empty() {
            let mut shown: Vec<String> = s
                .entries
                .iter()
                .filter(|(p, _, _)| {
                    p.to_string() == "true" || lookup(&p.to_string()).as_deref() == Some("true")
                })
                .map(|(_, k, v)| {
                    let k = lookup(&k.to_string()).unwrap_or_else(|| pretty(k));
                    match lookup(&v.to_string()) {
                        Some(v) if v != "true" => format!("{k}: {v}"),
                        _ => k,
                    }
                })
                .collect();
            // a big state: the first few entries, and how many more
            if shown.len() > 4 {
                let more = shown.len() - 3;
                shown.truncate(3);
                shown.push(format!("… and {more} more"));
                trace.push(format!(
                    "{at}{} ({} entries) {{{}}}",
                    s.text,
                    more + 3,
                    shown.join(", ")
                ));
                continue;
            }
            trace.push(format!("{at}{} {{{}}}", s.text, shown.join(", ")));
            continue;
        }
        match &s.term {
            Some(t) => {
                let v = lookup(&t.to_string()).unwrap_or_else(|| "?".into());
                trace.push(format!("{at}{} {v}", s.text));
            }
            None => trace.push(format!("{at}{}", s.text)),
        }
    }
    Answer::Breaks {
        broken,
        trace: shorten_texts(trace),
    }
}

/// Long strings in a model (Z3 likes 128 dashes) are shown as `‹text N›`,
/// the same string always by the same name. Only equality between them
/// matters to the trace, and that survives.
fn shorten_texts(lines: Vec<String>) -> Vec<String> {
    const LONG: usize = 24;
    let mut names: Vec<String> = Vec::new();
    lines
        .into_iter()
        .map(|line| {
            let mut out = String::new();
            let mut rest = line.as_str();
            while let Some(start) = rest.find('"') {
                out.push_str(&rest[..start]);
                let body = &rest[start + 1..];
                let Some(end) = body.find('"') else {
                    out.push_str(&rest[start..]);
                    rest = "";
                    break;
                };
                let text = &body[..end];
                if text.chars().count() > LONG {
                    let n = match names.iter().position(|t| t == text) {
                        Some(i) => i + 1,
                        None => {
                            names.push(text.to_string());
                            names.len()
                        }
                    };
                    out.push_str(&format!("‹text {n}›"));
                } else {
                    out.push('"');
                    out.push_str(text);
                    out.push('"');
                }
                rest = &body[end + 1..];
            }
            out.push_str(rest);
            out
        })
        .collect()
}

/// A model value, made readable: `|some Int|` wrappers dropped, `none`
/// as null, constructors by their type's name.
fn pretty(v: &Sx) -> String {
    match v {
        Sx::A(s) => {
            let s = s.trim_matches('|');
            if let Some((_, n)) = s.rsplit_once("!val!")
                && n.chars().all(|c| c.is_ascii_digit())
            {
                return opaque(s);
            }
            if s.starts_with("none ") {
                "null".into()
            } else if let Some(name) = ctor_name(s) {
                name
            } else {
                s.to_string()
            }
        }
        Sx::L(xs) => {
            let Some(Sx::A(head)) = xs.first() else {
                return v.to_string();
            };
            let h = head.trim_matches('|');
            if h == "-" && xs.len() == 2 {
                return format!("-{}", pretty(&xs[1]));
            }
            // a list, as either solver writes one
            if let Some(items) = list_items(v) {
                let items: Vec<String> = items.iter().map(|x| pretty(x)).collect();
                return format!("[{}]", items.join(", "));
            }
            // a value of a type the contract only names: cvc5 writes
            // `(as @Cell_4 Cell)`
            if h == "as"
                && xs.len() == 3
                && let Sx::A(name) = &xs[1]
                && let Some(made) = name.trim_matches('|').strip_prefix('@')
            {
                return opaque(made);
            }
            // a record without a name of its own: `{a:T,b:U}.mk`
            if let Some(fields) = h.strip_suffix("}.mk").and_then(|r| r.strip_prefix('{')) {
                let names = field_names(fields);
                if names.len() == xs.len() - 1 {
                    let parts: Vec<String> = names
                        .iter()
                        .zip(&xs[1..])
                        .map(|(n, x)| format!("{n}: {}", pretty(x)))
                        .collect();
                    return format!("{{{}}}", parts.join(", "));
                }
            }
            if h.starts_with("some ") && xs.len() == 2 {
                return pretty(&xs[1]);
            }
            if let Some(name) = ctor_name(h) {
                let args: Vec<String> = xs[1..].iter().map(pretty).collect();
                return format!("{name}({})", args.join(", "));
            }
            if h == "store" || h == "as" || matches!(&xs[0], Sx::L(_)) {
                return map_pretty(v).unwrap_or_else(|| v.to_string());
            }
            v.to_string()
        }
    }
}

/// The items of a written-out list: `seq.unit`s joined by `seq.++`, or
/// the empty list.
fn list_items(v: &Sx) -> Option<Vec<&Sx>> {
    let Sx::L(xs) = v else { return None };
    match xs.first()? {
        Sx::A(h) if h == "seq.unit" && xs.len() == 2 => Some(vec![&xs[1]]),
        Sx::A(h) if h == "seq.++" => {
            let mut out = Vec::new();
            for x in &xs[1..] {
                out.extend(list_items(x)?);
            }
            Some(out)
        }
        Sx::A(h) if h == "as" && xs.get(1) == Some(&sx::a("seq.empty")) => Some(Vec::new()),
        _ => None,
    }
}

/// A made-up value of a type the contract only names, such as a stored
/// cell: `Postgres.Cell_4` (cvc5) or `Postgres.Cell!val!4` (Z3) is shown
/// as `‹Cell 4›`. Only whether two of them are the same matters.
fn opaque(made: &str) -> String {
    let (ty, n) = match made.rsplit_once("!val!") {
        Some(x) => x,
        None => match made.rsplit_once('_') {
            Some(x) => x,
            None => return format!("‹{made}›"),
        },
    };
    let ty = ty.rsplit('.').next().unwrap_or(ty);
    format!("‹{ty} {n}›")
}

/// The field names of `a:T,b:(Seq {c:U,d:V}),e:W`: those outside every
/// bracket.
fn field_names(fields: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut depth = 0usize;
    let mut start = Some(0);
    for (i, c) in fields.char_indices() {
        match c {
            '{' | '(' => depth += 1,
            '}' | ')' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => {
                if let Some(s) = start.take() {
                    names.push(fields[s..i].to_string());
                }
            }
            ',' if depth == 0 => start = Some(i + 1),
            _ => {}
        }
    }
    names
}

fn ctor_name(s: &str) -> Option<String> {
    // `Mod.Type.mk` or `Mod.Type.Variant`
    let parts: Vec<&str> = s.split('.').collect();
    if parts.len() == 3 && parts[0].chars().next()?.is_ascii_uppercase() {
        if parts[2] == "mk" {
            return Some(parts[1].to_string());
        }
        return Some(parts[2].to_string());
    }
    None
}

/// An array model as `{k: v, ..}`: `(store (store base k v) ..)`.
fn map_pretty(v: &Sx) -> Option<String> {
    let mut entries = Vec::new();
    let mut cur = v;
    loop {
        match cur {
            Sx::L(xs) if matches!(xs.first(), Some(Sx::A(h)) if h == "store") && xs.len() == 4 => {
                entries.push((pretty(&xs[2]), pretty(&xs[3])));
                cur = &xs[1];
            }
            _ => break,
        }
    }
    entries.reverse();
    let shown: Vec<String> = entries
        .into_iter()
        .filter(|(_, v)| v != "null" && v != "false")
        .map(|(k, v)| if v == "true" { k } else { format!("{k}: {v}") })
        .collect();
    Some(format!("{{{}}}", shown.join(", ")))
}

/// Whether an expression names a variable.
fn uses_var(e: &hir::Expr, name: &str) -> bool {
    let mut found = false;
    usef_logic::walk(e, &mut |x| {
        if matches!(&x.kind, hir::ExprKind::Var(n) if n == name) {
            found = true;
        }
    });
    found
}
