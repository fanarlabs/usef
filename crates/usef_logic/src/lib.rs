//! The logic core: checked contracts as solver queries.
//!
//! [`consistency`] builds one query per question worth asking of a
//! contract on its own, before any implementation exists:
//!
//! - can every module's rules hold together?
//! - can every action succeed at all?
//! - can every `fails` line fire?
//! - does every lemma without `trust` follow from the contract?
//!
//! Each query is a self-contained SMT-LIB script. A satisfying model is a
//! concrete example (an example state, inputs and outcome); an
//! unsatisfiable query comes with the contract lines that clash.
//!
//! Collections are bounded: every map, set and list holds at most
//! [`Options::bound`] entries, which keeps every query free of
//! quantifiers and every collection operation exact. "No example" thus
//! means "no example with up to that many entries in each collection".
//! See `enc.rs` for the encoding of each operation.

pub mod builtin;
pub mod enc;
pub mod ground;
mod regex;
pub mod sx;

use usef_hir::{self as hir, DefId, DefKind, ExprKind, ModuleId, Program, StateView, Ty, TypeBody};
use usef_span::Span;

pub use enc::Label;
use enc::{Enc, Env, Mode};
use sx::*;

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// The most entries in each collection.
    pub bound: usize,
}

impl Default for Options {
    fn default() -> Self {
        Options { bound: 3 }
    }
}

/// What a query asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Question {
    /// Can the module's rules hold together, in some state?
    RulesHold(ModuleId),
    /// Can the action run to the end without failing?
    ActionSucceeds(DefId),
    /// Can this `fails` line be the one that fires?
    FailsLineFires(DefId, usize),
    /// Can this lemma (one without `trust`) be false? A lemma is a fact
    /// that follows from the contract, so it must not: an example is a
    /// counterexample, and only [`Verdict::Proven`] proves it.
    LemmaFalse(DefId),
    /// Can what this exposed function returns hold more than this many
    /// elements? Only a proof settles it: a size bound is never assumed.
    SizeAbove(DefId, u64),
    /// Can two different states be stored as the same value? A store
    /// line loses nothing, so they must not: only [`Verdict::Proven`]
    /// proves it.
    StoreLoses(DefId),
    /// Can the stored value be one its place can't hold? Only
    /// [`Verdict::Proven`] proves it can't.
    StoreMisfits(DefId),
}

/// One question as a solver script.
#[derive(Clone, Debug)]
pub struct Query {
    pub question: Question,
    /// The contract part the answer is about.
    pub module: ModuleId,
    pub span: Span,
    /// The script, with the `Id` character checks left as free flags.
    pub script: String,
    /// The same with every Id drawn from a few plain names, for when an
    /// example of the first breaks a check.
    pub pooled_script: String,
    /// The same with the checks spelled out, the last resort.
    pub full_script: String,
    /// How many flags, each printed with its string by `(get-value ..)`.
    lazy: usize,
    /// Whether "no example" can depend on the bound (a count, size or
    /// sum of a bounded collection was used).
    pub counts: bool,
    pub bound: usize,
    /// What the assertion named `aN` is, by N.
    pub labels: Vec<Label>,
    /// Parts encoded loosely. When a query that used any is satisfiable,
    /// the example may not be real, so the answer is "unknown".
    pub approx: Vec<String>,
    /// The plain lemmas the question uses as hints. A "no example" or
    /// "proven" answer holds only if each of them is proven; see
    /// [`settle`].
    pub hints: Vec<DefId>,
    /// The same question about collections of any size (see
    /// `enc/unbounded.rs`), asked first; "no" settles it for every state.
    pub proof_script: Option<String>,
    /// For a lemma about any string: the case `""` and the step from `t`
    /// to `c + t` with `c` one character. When every one is "no", the
    /// lemma holds for every string.
    pub induction: Vec<String>,
    /// The question cut into smaller ones, for collections of any size.
    /// When every one is "no", so is the whole question.
    pub parts: Vec<String>,
    /// When `.scale` is the only loose part: facts that keep every scaled
    /// number to 12 decimal places, where `.scale` is exact. An example
    /// that also meets them is a real one.
    pub exact_scales: Option<String>,
}

impl Query {
    /// The contract lines an unsat core names.
    pub fn explain(&self, core: &[String]) -> Vec<&Label> {
        core.iter()
            .filter_map(|n| n.strip_prefix('a')?.parse::<usize>().ok())
            .filter_map(|i| self.labels.get(i))
            .collect()
    }
}

/// The answer to a question.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The solver found an example, checked against every definition.
    Example,
    /// No example exists (with up to `bound` entries per collection);
    /// these contract parts clash.
    NoExample { core: Vec<Label> },
    /// Neither could be settled.
    Unknown { reason: String },
    /// No example exists, whatever the size of each collection.
    Proven,
}

impl Query {
    /// The same question without the hints from these lemmas.
    pub fn without(&self, lemmas: &[DefId]) -> Query {
        let marks: Vec<String> = lemmas.iter().map(|d| enc::hint_mark(*d)).collect();
        let cut = |script: &str| -> String {
            let mut out = String::with_capacity(script.len());
            let mut skip = false;
            for line in script.split_inclusive('\n') {
                if skip {
                    skip = false;
                    continue;
                }
                if marks.iter().any(|m| m == line) {
                    skip = true;
                    continue;
                }
                out.push_str(line);
            }
            out
        };
        let mut q = self.clone();
        q.script = cut(&self.script);
        q.pooled_script = cut(&self.pooled_script);
        q.full_script = cut(&self.full_script);
        q.proof_script = self.proof_script.as_deref().map(cut);
        q.induction = self.induction.iter().map(|s| cut(s)).collect();
        q.parts = self.parts.iter().map(|s| cut(s)).collect();
        q.hints.retain(|d| !lemmas.contains(d));
        q
    }

    /// Ask the solver. An example is only reported when nothing in it was
    /// encoded loosely. The `Id` checks are hard for the solver, so the
    /// question is asked first with every Id one of a few plain names
    /// (an example is then real), then with each check a free flag (so
    /// "no example" is final, and an example counts if its strings pass
    /// the checks), and last with the checks in full.
    pub fn solve(&self, solver: &usef_solver::Solver) -> Result<Verdict, usef_solver::NotFound> {
        if let Some(proof) = &self.proof_script
            && let Some(dir) = std::env::var_os("USEF_DEBUG_PROOF")
        {
            let n = std::fs::read_dir(&dir).map(|d| d.count()).unwrap_or(0);
            let _ = std::fs::write(
                std::path::Path::new(&dir).join(format!("proof-{n}.smt2")),
                proof,
            );
        }
        if let Some(proof) = &self.proof_script
            && matches!(solver.check(proof)?, usef_solver::Answer::Unsat { .. })
        {
            return Ok(Verdict::Proven);
        }
        if !self.parts.is_empty() {
            let mut all = true;
            for s in &self.parts {
                if !matches!(solver.check(s)?, usef_solver::Answer::Unsat { .. }) {
                    all = false;
                    break;
                }
            }
            if all {
                return Ok(Verdict::Proven);
            }
        }
        if !self.induction.is_empty() {
            let mut all = true;
            for s in &self.induction {
                if !matches!(solver.check(s)?, usef_solver::Answer::Unsat { .. }) {
                    all = false;
                    break;
                }
            }
            if all {
                return Ok(Verdict::Proven);
            }
        }
        use usef_solver::Answer;
        let (answer, script) = self.ask(solver)?;
        Ok(match answer {
            Answer::Sat if self.approx.is_empty() => Verdict::Example,
            Answer::Sat if self.exact_at_12_places(solver, script)? => Verdict::Example,
            Answer::Sat => Verdict::Unknown {
                reason: format!(
                    "an example exists, but it leans on parts this version encodes loosely: {}",
                    self.approx.join("; ")
                ),
            },
            Answer::Unsat { core } => {
                let core = self.minimize(solver, script, core)?;
                let labels: Vec<Label> = self.explain(&core).into_iter().cloned().collect();
                if labels.iter().any(|l| l.counts) {
                    Verdict::Unknown {
                        reason: format!(
                            "no example with up to {} entries in each collection, but the clash counts entries, so a bigger example may exist",
                            self.bound
                        ),
                    }
                } else {
                    Verdict::NoExample { core: labels }
                }
            }
            Answer::Unknown { reason } => Verdict::Unknown { reason },
        })
    }

    /// Whether the example survives with every scaled number kept to 12
    /// decimal places, when `.scale` is all that was loose.
    fn exact_at_12_places(
        &self,
        solver: &usef_solver::Solver,
        script: &str,
    ) -> Result<bool, usef_solver::NotFound> {
        let Some(exact) = &self.exact_scales else {
            return Ok(false);
        };
        if self.approx.len() != 1 || self.approx[0] != enc::SCALE_LOOSE {
            return Ok(false);
        }
        let at = script.rfind("(check-sat)").unwrap_or(script.len());
        let again = format!("{}{exact}{}", &script[..at], &script[at..]);
        let text = solver.run(&again)?;
        Ok(usef_solver::parse_answer(&text) == usef_solver::Answer::Sat
            && (!std::ptr::eq(script, self.script.as_str()) || self.examples_ok(&text)))
    }

    /// The answer, and the script that gave it.
    fn ask(
        &self,
        solver: &usef_solver::Solver,
    ) -> Result<(usef_solver::Answer, &str), usef_solver::NotFound> {
        use usef_solver::Answer;
        if self.lazy == 0 {
            return Ok((solver.check(&self.full_script)?, &self.full_script));
        }
        // most contracts are consistent, and plain names find most
        // examples fastest
        let quick = solver.with_timeout(solver.timeout().min(std::time::Duration::from_secs(2)));
        if quick.check(&self.pooled_script)? == Answer::Sat {
            return Ok((Answer::Sat, &self.pooled_script));
        }
        let text = solver.run(&self.script)?;
        Ok(match usef_solver::parse_answer(&text) {
            Answer::Sat if self.examples_ok(&text) => (Answer::Sat, &self.script),
            a @ Answer::Unsat { .. } => (a, &self.script),
            _ => (solver.check(&self.full_script)?, &self.full_script),
        })
    }

    /// Drop each fact of an unsat core that isn't needed for the clash,
    /// so the report names only the lines that matter.
    fn minimize(
        &self,
        solver: &usef_solver::Solver,
        script: &str,
        core: Vec<String>,
    ) -> Result<Vec<String>, usef_solver::NotFound> {
        use usef_solver::Answer;
        // the label a line asserts, if any
        fn named(line: &str) -> Option<&str> {
            let rest = line.strip_suffix("))")?;
            let at = rest.rfind(":named ")?;
            Some(&rest[at + 7..])
        }
        // a trial that runs long keeps its fact, which is only less tidy
        let solver = solver.with_timeout(solver.timeout().min(std::time::Duration::from_secs(2)));
        let mut keep = core;
        let mut i = 0;
        while i < keep.len() && keep.len() > 1 {
            let trial: Vec<&str> = keep
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, n)| n.as_str())
                .collect();
            let text: String = script
                .lines()
                .filter(|line| named(line).is_none_or(|n| trial.contains(&n)))
                .collect::<Vec<_>>()
                .join("\n");
            match solver.check(&text)? {
                Answer::Unsat { core } => {
                    keep = core;
                    i = 0;
                }
                _ => i += 1,
            }
        }
        Ok(keep)
    }

    /// Whether each `Id` flag in the example matches its string.
    fn examples_ok(&self, text: &str) -> bool {
        let values: String = text
            .lines()
            .skip_while(|l| l.trim() != "sat")
            .skip(1)
            .filter(|l| !l.trim_start().starts_with("(error"))
            .collect::<Vec<_>>()
            .join("\n");
        let Some(Sx::L(pairs)) = sx::parse(&values) else {
            return false;
        };
        if pairs.len() != self.lazy * 2 {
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
            (flag == "true") == enc::is_id_chars(&text)
        })
    }
}

/// Every consistency question of the program's own modules.
pub fn consistency(p: &Program, opts: Options) -> Vec<Query> {
    let mut out = Vec::new();
    for mi in 0..p.modules.len() {
        let mid = ModuleId(mi as u32);
        let states: Vec<DefId> = defs(p, mid)
            .filter(|(_, d)| matches!(d.kind, DefKind::State(_)))
            .map(|(id, _)| id)
            .collect();
        let has_rules = defs(p, mid).any(|(_, d)| matches!(d.kind, DefKind::Rule(_)));
        if !states.is_empty() && has_rules {
            let mut e = Enc::new(p, opts.bound);
            for s in &states {
                e.state(*s, StateView::Before);
            }
            let span = p.def(states[0]).span;
            out.push(finish(e, Question::RulesHold(mid), mid, span));
        }
        for (id, d) in defs(p, mid) {
            if let DefKind::Lemma(l) = &d.kind
                && d.trust.is_none()
            {
                out.push(lemma_query(p, opts, id, l));
            }
            if let DefKind::Store(st) = &d.kind
                && matches!(p.def(st.state).kind, DefKind::State(_))
            {
                out.push(store_query(p, opts, id, st, true));
                out.push(store_query(p, opts, id, st, false));
            }
            let DefKind::Action(a) = &d.kind else {
                continue;
            };
            out.push(action_query(p, opts, id, a, None));
            for i in 0..a.fails.as_ref().map_or(0, |f| f.len()) {
                out.push(action_query(p, opts, id, a, Some(i)));
            }
        }
    }
    for g in &p.size_goals {
        for n in size_candidates(p, g.def.module) {
            out.push(size_query(p, opts, g, n));
        }
    }
    out
}

/// The bounds worth trying for a module's results: each number a rule
/// compares a count or a size with, smallest first.
fn size_candidates(p: &Program, m: ModuleId) -> Vec<u64> {
    fn counts(p: &Program, e: &hir::Expr, seen: &mut Vec<DefId>) -> bool {
        let mut found = false;
        walk(e, &mut |x| match &x.kind {
            ExprKind::Builtin {
                op: hir::Builtin::Count | hir::Builtin::Size,
                ..
            } => found = true,
            ExprKind::Call { def, .. } if !seen.contains(def) => {
                seen.push(*def);
                if let DefKind::Fn(f) = &p.def(*def).kind
                    && let Some(b) = &f.body
                    && counts(p, b, seen)
                {
                    found = true;
                }
            }
            _ => {}
        });
        found
    }
    fn number(e: &hir::Expr) -> Option<u64> {
        match &e.kind {
            ExprKind::Int(s) => s.replace('_', "").parse().ok(),
            _ => None,
        }
    }
    let mut out = Vec::new();
    for (_, d) in defs(p, m) {
        let DefKind::Rule(r) = &d.kind else { continue };
        walk(&r.expr, &mut |x| {
            let ExprKind::Binary { op, lhs, rhs } = &x.kind else {
                return;
            };
            let n = match op {
                hir::BinaryOp::Le => number(rhs).filter(|_| counts(p, lhs, &mut Vec::new())),
                hir::BinaryOp::Lt => number(rhs)
                    .filter(|_| counts(p, lhs, &mut Vec::new()))
                    .map(|n| n.saturating_sub(1)),
                hir::BinaryOp::Ge => number(lhs).filter(|_| counts(p, rhs, &mut Vec::new())),
                hir::BinaryOp::Gt => number(lhs)
                    .filter(|_| counts(p, rhs, &mut Vec::new()))
                    .map(|n| n.saturating_sub(1)),
                _ => None,
            };
            out.extend(n);
        });
    }
    out.sort();
    out.dedup();
    out
}

/// Every expression in `e`, outermost first.
pub fn walk(e: &hir::Expr, f: &mut dyn FnMut(&hir::Expr)) {
    f(e);
    let mut go = |x: &hir::Expr| walk(x, f);
    match &e.kind {
        ExprKind::Duration { count, .. } => go(count),
        ExprKind::Unary { expr, .. } | ExprKind::Is { expr, .. } | ExprKind::Field { expr, .. } => {
            go(expr)
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            go(lhs);
            go(rhs);
        }
        ExprKind::If { cond, then, els } => {
            go(cond);
            go(then);
            go(els);
        }
        ExprKind::When { error, cond } => {
            go(error);
            go(cond);
        }
        ExprKind::Index { expr, key } => {
            go(expr);
            go(key);
        }
        ExprKind::Call { args, .. } | ExprKind::Construct { args, .. } => args.iter().for_each(go),
        ExprKind::Builtin { receiver, args, .. } => {
            if let Some(r) = receiver {
                go(r);
            }
            args.iter().for_each(go);
        }
        ExprKind::Lambda { body, .. } => go(body),
        ExprKind::Eventually { cond, within } => {
            go(cond);
            go(within);
        }
        _ => {}
    }
}

/// Can the function's result hold more than `n` elements, for some
/// arguments, in a state where the rules hold? Asked of collections of
/// any size; with a bounded state it would say nothing.
fn size_query(p: &Program, opts: Options, g: &hir::SizeGoal, n: u64) -> Query {
    let d = p.def(g.def);
    let question = Question::SizeAbove(g.def, n);
    let DefKind::Fn(f) = &d.kind else {
        let mut e = Enc::new(p, opts.bound);
        e.approx
            .insert("a size bound on what an action returns".into());
        return finish(e, question, g.def.module, g.span);
    };
    let script = |e: &mut Enc| {
        let mut env = Env::new(g.def.module, StateView::Before);
        let mut args = Vec::new();
        for prm in &f.params {
            let x = e.declare_value(&format!("{}.{}", d.name, prm.name), &prm.ty);
            let inv = e.inv(&prm.ty, x.clone(), &env);
            e.assume(
                label(p, g.def, prm.span, format!("the type of `{}`", prm.name)),
                inv,
            );
            env.bind(&prm.name, x, prm.ty.clone());
            args.push(hir::Expr {
                kind: ExprKind::Var(prm.name.clone()),
                ty: prm.ty.clone(),
                span: prm.span,
            });
        }
        let call = hir::Expr {
            kind: ExprKind::Call {
                def: g.def,
                view: StateView::Current,
                type_args: Vec::new(),
                args,
            },
            ty: f.ret.clone(),
            span: g.span,
        };
        let size = hir::Expr {
            kind: ExprKind::Builtin {
                op: hir::Builtin::Size,
                receiver: Some(Box::new(call)),
                args: Vec::new(),
            },
            ty: Ty::Int,
            span: g.span,
        };
        let x = e.ex(&size, &env);
        e.assume(
            label(
                p,
                g.def,
                g.span,
                format!("what `{}` returns holds more than {n}", d.name),
            ),
            app(">", vec![x, int(n as i64)]),
        );
    };
    let mut proof = Enc::new_unbounded(p);
    script(&mut proof);
    proof.close();
    let proof_script = proof.script(Mode::Relaxed).0;
    let proof_hints = proof.hints();
    let mut e = Enc::new(p, opts.bound);
    script(&mut e);
    let mut q = finish(e, question, g.def.module, g.span);
    q.proof_script = Some(proof_script);
    lean(&mut q.hints, proof_hints);
    q
}

fn defs(p: &Program, m: ModuleId) -> impl Iterator<Item = (DefId, &hir::Def)> {
    p.module(m).defs.iter().enumerate().map(move |(i, d)| {
        (
            DefId {
                module: m,
                index: i as u32,
            },
            d,
        )
    })
}

fn lean(hints: &mut Vec<DefId>, more: Vec<DefId>) {
    for d in more {
        if !hints.contains(&d) {
            hints.push(d);
        }
    }
}

/// The answer to every question. A question that used a lemma as a hint
/// is asked again without it when the lemma turns out not to be proven:
/// a hint is only as good as its own proof.
pub fn solve_all(
    queries: &[Query],
    solver: &usef_solver::Solver,
) -> Result<Vec<Verdict>, usef_solver::NotFound> {
    let mut answers = Vec::new();
    for q in queries {
        answers.push(q.solve(solver)?);
    }
    reask(queries, &mut answers, solver)?;
    Ok(answers)
}

/// Given a first answer to every question: ask again, without the hint,
/// each question whose "no" used a lemma that is not proven.
pub fn reask(
    queries: &[Query],
    answers: &mut [Verdict],
    solver: &usef_solver::Solver,
) -> Result<(), usef_solver::NotFound> {
    let mut asked: Vec<Query> = queries.to_vec();
    loop {
        let unproven: Vec<DefId> = asked
            .iter()
            .zip(answers.iter())
            .filter_map(|(q, v)| match (&q.question, v) {
                (Question::LemmaFalse(l), v) if !matches!(v, Verdict::Proven) => Some(*l),
                _ => None,
            })
            .collect();
        let mut changed = false;
        for (q, v) in asked.iter_mut().zip(answers.iter_mut()) {
            if !matches!(v, Verdict::Proven | Verdict::NoExample { .. })
                || !q.hints.iter().any(|l| unproven.contains(l))
            {
                continue;
            }
            *q = q.without(&unproven);
            *v = q.solve(solver)?;
            changed = true;
        }
        if !changed {
            return Ok(());
        }
    }
}

fn finish(mut e: Enc, question: Question, module: ModuleId, span: Span) -> Query {
    e.close();
    let exact_scales = e
        .exact_scales()
        .map(|xs| xs.iter().map(|x| format!("(assert {x})\n")).collect());
    let (script, labels) = e.script(Mode::Relaxed);
    let (pooled_script, _) = e.script(Mode::Pooled);
    let (full_script, _) = e.script(Mode::Full);
    Query {
        question,
        module,
        span,
        script,
        pooled_script,
        full_script,
        lazy: e.lazy.len(),
        counts: e.counts,
        bound: e.bound,
        labels,
        approx: e.loose(),
        hints: e.hints(),
        proof_script: None,
        induction: Vec::new(),
        parts: Vec::new(),
        exact_scales,
    }
}

/// Can the lemma be false? Its parameters are any values of their types,
/// in any state where the rules hold.
fn lemma_query(p: &Program, opts: Options, id: DefId, l: &hir::LemmaDef) -> Query {
    let d = p.def(id);
    if !l.type_params.is_empty() {
        let mut e = Enc::new(p, opts.bound);
        e.approx
            .insert("a lemma with type parameters, which isn't proven yet".into());
        return finish(e, Question::LemmaFalse(id), id.module, d.span);
    }
    let mut proof = Enc::new_unbounded(p);
    proof.proving = Some(id);
    lemma_negated(&mut proof, p, id, l, None);
    proof.close();
    let proof_script = proof.script(Mode::Relaxed).0;
    let proof_hints = proof.hints();
    let mut e = Enc::new(p, opts.bound);
    e.proving = Some(id);
    lemma_negated(&mut e, p, id, l, None);
    let mut q = finish(e, Question::LemmaFalse(id), id.module, d.span);
    q.proof_script = Some(proof_script);
    lean(&mut q.hints, proof_hints);
    // induction on the first parameter that is any string
    if let Some(at) = l.params.iter().position(|prm| prm.ty == Ty::String) {
        for case in [Case::Empty, Case::Step] {
            let mut e = Enc::new_unbounded(p);
            e.proving = Some(id);
            lemma_negated(&mut e, p, id, l, Some((at, case)));
            e.close();
            lean(&mut q.hints, e.hints());
            q.induction.push(e.script(Mode::Relaxed).0);
        }
    }
    q
}

/// A case of an induction on a string parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Case {
    /// The parameter is `""`.
    Empty,
    /// The parameter is `c + t`, `c` one character, and the lemma holds
    /// for `t` (with the other parameters the same).
    Step,
}

fn lemma_negated(
    e: &mut Enc,
    p: &Program,
    id: DefId,
    l: &hir::LemmaDef,
    induction: Option<(usize, Case)>,
) {
    let d = p.def(id);
    let mut env = Env::new(id.module, StateView::Before);
    let mut smaller = None;
    for (i, prm) in l.params.iter().enumerate() {
        let name = format!("{}.{}", d.name, prm.name);
        let x = match induction {
            Some((at, Case::Empty)) if at == i => sx::string(""),
            Some((at, Case::Step)) if at == i => {
                let c = e.declare_value(&format!("{name}.first"), &Ty::String);
                let t = e.declare_value(&format!("{name}.rest"), &Ty::String);
                e.assume(
                    label(
                        p,
                        id,
                        prm.span,
                        format!("`{}` starts with one character", prm.name),
                    ),
                    eq(app("str.len", vec![c.clone()]), int(1)),
                );
                smaller = Some((prm, t.clone()));
                app("str.++", vec![c, t])
            }
            _ => {
                let x = e.declare_value(&name, &prm.ty);
                let inv = e.inv(&prm.ty, x.clone(), &env);
                e.assume(
                    label(p, id, prm.span, format!("the type of `{}`", prm.name)),
                    inv,
                );
                x
            }
        };
        env.bind(&prm.name, x, prm.ty.clone());
    }
    if let Some((prm, t)) = smaller {
        let mut before = env.clone();
        before.bind(&prm.name, t, prm.ty.clone());
        let held = e.ex(&l.body, &before);
        e.assume(
            label(
                p,
                id,
                d.span,
                format!("lemma `{}` holds for the rest", d.name),
            ),
            held,
        );
    }
    let body = e.ex(&l.body, &env);
    e.assume(
        label(p, id, d.span, format!("lemma `{}` is false", d.name)),
        not(body),
    );
}

fn label(p: &Program, def: DefId, span: Span, text: String) -> Option<Label> {
    let _ = p;
    Some(Label {
        text,
        module: def.module,
        span,
        counts: false,
    })
}

/// A question about a store line `store P = E`. With `loses`: can two
/// states where the rules hold, and that differ, give the same `E`?
/// Without: can `E` break what the type of `P` asks of it?
fn store_query(p: &Program, opts: Options, id: DefId, st: &hir::StoreDef, loses: bool) -> Query {
    let m = id.module;
    let span = p.def(id).span;
    let name = p.def(st.state).name.clone();
    let count = std::cell::Cell::new(0usize);
    let script = |e: &mut Enc, part: Option<usize>| {
        e.acting = Some(m);
        let before = e.state(st.state, StateView::Before);
        let env = Env::new(m, StateView::Before);
        if loses {
            let after = e.state(st.state, StateView::After);
            let one = e.ex(&st.value, &env);
            let other = e.ex(&st.value, &Env::new(m, StateView::After));
            e.assume(
                label(p, id, span, format!("two different values of `{name}`")),
                not(eq(before, after)),
            );
            e.assume(
                label(p, id, span, "both are stored as the same value".into()),
                eq(one, other),
            );
        } else {
            let value = e.ex_as(&st.value, &st.place.ty, &env);
            let fits = e.inv_open(&st.place.ty, value, &env);
            let all = sx::conjuncts(&fits);
            count.set(all.len());
            let fits = match part {
                Some(i) => all.get(i).cloned().unwrap_or_else(sx::tru),
                None => fits,
            };
            e.assume(
                label(p, id, span, "the stored value doesn't fit its place".into()),
                not(fits),
            );
        }
    };
    let mut proof = Enc::new_unbounded(p);
    script(&mut proof, None);
    proof.close();
    let proof_script = proof.script(Mode::Relaxed).0;
    let proof_hints = proof.hints();
    // what the place asks is asked one fact at a time: each is a small
    // question, where all of them at once can be too much for the solver
    let mut parts = Vec::new();
    let mut part_hints = Vec::new();
    for n in 0..count.get() {
        let mut proof = Enc::new_unbounded(p);
        script(&mut proof, Some(n));
        proof.close();
        parts.push(proof.script(Mode::Relaxed).0);
        lean(&mut part_hints, proof.hints());
    }
    let mut e = Enc::new(p, opts.bound);
    script(&mut e, None);
    let question = if loses {
        Question::StoreLoses(id)
    } else {
        Question::StoreMisfits(id)
    };
    let mut q = finish(e, question, m, span);
    if parts.len() > 1 {
        q.parts = parts;
        lean(&mut q.hints, part_hints);
    } else {
        q.proof_script = Some(proof_script);
        lean(&mut q.hints, proof_hints);
    }
    q
}

/// The action from before to after: inputs, locals, `needs`, the `fails`
/// lines, the frame of `changes`, and `then`. With `line`, the question
/// is whether that `fails` line fires (earlier ones don't); without, the
/// question is whether it succeeds (no line fires).
fn action_query(
    p: &Program,
    opts: Options,
    id: DefId,
    a: &hir::ActionDef,
    line: Option<usize>,
) -> Query {
    let name = &p.def(id).name;
    let m = id.module;
    let mut e = Enc::new(p, opts.bound);
    e.acting = Some(m);
    let mut env = Env::new(m, StateView::Before);

    // every state of the module, before
    let states: Vec<DefId> = defs(p, m)
        .filter(|(_, d)| matches!(d.kind, DefKind::State(_)))
        .map(|(id, _)| id)
        .collect();
    for s in &states {
        e.state(*s, StateView::Before);
    }

    for prm in &a.params {
        let x = e.declare_value(&format!("{name}.{}", prm.name), &prm.ty);
        let inv = e.inv(&prm.ty, x.clone(), &env);
        e.assume(
            label(p, id, prm.span, format!("the type of `{}`", prm.name)),
            inv,
        );
        env.bind(&prm.name, x, prm.ty.clone());
    }
    for l in &a.locals {
        let x = match l.calls {
            Some(c) => {
                // the result of calling another module's action: its type,
                // and the callee's own contract about it
                let x = e.declare_value(&format!("{name}.{}", l.name), &l.ty);
                let inv = e.inv(&l.ty, x.clone(), &env);
                e.assume(
                    label(p, id, l.span, format!("the type of `{}`", l.name)),
                    inv,
                );
                if !call_contract(&mut e, p, id, c, l, x.clone(), &env) {
                    e.approx
                        .insert(format!("the result of the call in `{}`", l.name));
                }
                x
            }
            None => {
                let v = e.ex_as(&l.expr, &l.ty, &env);
                let x = e.declare_value(&format!("{name}.{}", l.name), &l.ty);
                e.assume(
                    label(p, id, l.span, format!("`{}`", l.name)),
                    eq(x.clone(), v),
                );
                x
            }
        };
        env.bind(&l.name, x, l.ty.clone());
    }
    if let Some(auto) = &a.auto {
        for c in &auto.on {
            let x = e.ex(c, &env);
            e.assume(label(p, id, c.span, "an `on` line".into()), x);
        }
    }
    for c in a.needs.iter().flatten() {
        let x = e.ex(c, &env);
        e.assume(label(p, id, c.span, "a `needs` line".into()), x);
    }
    let fails = a.fails.as_deref().unwrap_or(&[]);
    let upto = line.unwrap_or(fails.len());
    for f in &fails[..upto] {
        let x = e.ex(f, &env);
        let some = e.is_some(&f.ty, x);
        e.assume(
            label(p, id, f.span, "a `fails` line doesn't fire".into()),
            not(some),
        );
    }
    let (question, span) = match line {
        Some(i) => {
            let f = &fails[i];
            let x = e.ex(f, &env);
            let some = e.is_some(&f.ty, x);
            e.assume(label(p, id, f.span, "this `fails` line fires".into()), some);
            (Question::FailsLineFires(id, i), f.span)
        }
        None => {
            if let Some(r) = &a.result {
                let x = e.declare_value(&format!("{name}.{}", r.name), &r.ty);
                let inv = e.inv(&r.ty, x.clone(), &env);
                e.assume(
                    label(p, id, r.span, format!("the type of `{}`", r.name)),
                    inv,
                );
                env.bind(&r.name, x, r.ty.clone());
            }
            frame(&mut e, p, id, a, &states, &env);
            let mut aenv = env.clone();
            aenv.view = StateView::After;
            for t in a.then.iter().flatten() {
                let x = e.ex(t, &aenv);
                e.assume(label(p, id, t.span, "a `then` line".into()), x);
            }
            (Question::ActionSucceeds(id), p.def(id).span)
        }
    };
    finish(e, question, m, span)
}

/// A place `changes` names, as steps from a state.
enum Step<'a> {
    Key(&'a hir::Expr),
    Field(&'a str),
}

fn location(e: &hir::Expr) -> Option<(DefId, Vec<Step<'_>>)> {
    match &e.kind {
        ExprKind::State { def, .. } => Some((*def, Vec::new())),
        ExprKind::Index { expr, key } => {
            let (d, mut s) = location(expr)?;
            s.push(Step::Key(key));
            Some((d, s))
        }
        ExprKind::Field { expr, name, .. } => {
            let (d, mut s) = location(expr)?;
            s.push(Step::Field(name));
            Some((d, s))
        }
        _ => None,
    }
}

fn each_root(e: &hir::Expr) -> Option<DefId> {
    match &e.kind {
        ExprKind::State { def, .. } => Some(*def),
        ExprKind::Index { expr, .. } | ExprKind::Field { expr, .. } => each_root(expr),
        ExprKind::Builtin {
            receiver: Some(r), ..
        } => each_root(r),
        _ => None,
    }
}

/// The after state of every state of the acting module: unchanged where
/// `changes` doesn't name it, otherwise changed only at the places it
/// names. Then its type and the module's rules hold after.
/// What the callee's contract says about a call local: its state after
/// (its `changes` and `then`), with its parameters bound to the call's
/// arguments and its result to `x`, where the callee doesn't fail. `false`
/// when this version can't say it (a call that isn't a plain one).
fn call_contract(
    e: &mut Enc,
    p: &Program,
    caller: DefId,
    c: DefId,
    l: &hir::Local,
    x: Sx,
    env: &Env,
) -> bool {
    let DefKind::Action(ca) = &p.def(c).kind else {
        return false;
    };
    let ExprKind::Call { args, .. } = &l.expr.kind else {
        return false;
    };
    if args.len() != ca.params.len() {
        return false;
    }
    let mut cenv = Env::new(c.module, StateView::Before);
    for (prm, a0) in ca.params.iter().zip(args) {
        let v = e.ex_as(a0, &prm.ty, env);
        cenv.bind(&prm.name, v, prm.ty.clone());
    }
    if let Some(r) = &ca.result {
        cenv.bind(&r.name, x, r.ty.clone());
    }
    let saved = e.acting;
    e.acting = Some(c.module);
    let states: Vec<DefId> = defs(p, c.module)
        .filter(|(_, d)| matches!(d.kind, DefKind::State(_)))
        .map(|(id, _)| id)
        .collect();
    for s in &states {
        e.state(*s, StateView::Before);
    }
    for n in ca.needs.iter().flatten() {
        let v = e.ex(n, &cenv);
        e.assume(
            label(
                p,
                caller,
                l.span,
                format!("`{}`'s needs", p.qualified_name(c)),
            ),
            v,
        );
    }
    // the questions about the caller are asked where the call gave its
    // result: where it fails, the caller fails with the same error
    for f in ca.fails.iter().flatten() {
        let v = e.ex(f, &cenv);
        let fires = e.is_some(&f.ty, v);
        e.assume(
            label(
                p,
                caller,
                l.span,
                format!("`{}` doesn't fail", p.qualified_name(c)),
            ),
            not(fires),
        );
    }
    frame(e, p, c, ca, &states, &cenv);
    let mut aenv = cenv.clone();
    aenv.view = StateView::After;
    for t in ca.then.iter().flatten() {
        let v = e.ex(t, &aenv);
        e.assume(
            label(
                p,
                caller,
                l.span,
                format!("`{}`'s then", p.qualified_name(c)),
            ),
            v,
        );
    }
    e.acting = saved;
    true
}

pub fn frame(e: &mut Enc, p: &Program, id: DefId, a: &hir::ActionDef, states: &[DefId], env: &Env) {
    frame_at(e, p, id, a, states, env, "");
}

/// [`frame`] for one call among several: `at` names the call, so that the
/// states after it are its own.
pub fn frame_at(
    e: &mut Enc,
    p: &Program,
    id: DefId,
    a: &hir::ActionDef,
    states: &[DefId],
    env: &Env,
    at: &str,
) {
    let name = &p.def(id).name;
    let changes = a.changes.as_deref().unwrap_or(&[]);
    for &s in states {
        let sname = p.def(s).name.clone();
        let ty = match &p.def(s).kind {
            DefKind::State(d) => d.ty.clone(),
            _ => continue,
        };
        let before = e.state(s, StateView::Before);
        let mut whole = false;
        let mut loose = false;
        // the new values at the changed keys, and the fields changed there
        let mut changed: Option<Vec<(Sx, Option<Vec<String>>)>> = None;
        // entries changed whole, and entries changed field by field
        let mut keyed: Vec<(Sx, Option<Vec<String>>)> = Vec::new();
        for c in changes {
            if let ExprKind::Builtin {
                op: hir::Builtin::Each,
                ..
            } = &c.kind
            {
                if each_root(c) == Some(s) {
                    whole = true;
                    loose = true;
                }
                continue;
            }
            let Some((root, steps)) = location(c) else {
                continue;
            };
            if root != s {
                continue;
            }
            let is_map = matches!(e.base(&ty), Ty::Map(..));
            match steps.as_slice() {
                [] => whole = true,
                [Step::Key(k)] if is_map => {
                    let kt = match e.base(&ty) {
                        Ty::Map(k, _) => *k,
                        _ => Ty::Error,
                    };
                    let k = e.ex_as(k, &kt, env);
                    match keyed.iter_mut().find(|(x, _)| *x == k) {
                        Some(entry) => entry.1 = None,
                        None => keyed.push((k, None)),
                    }
                }
                [Step::Key(k), Step::Field(f)] if is_map => {
                    let kt = match e.base(&ty) {
                        Ty::Map(k, _) => *k,
                        _ => Ty::Error,
                    };
                    let k = e.ex_as(k, &kt, env);
                    match keyed.iter_mut().find(|(x, _)| *x == k) {
                        Some((_, Some(fs))) => fs.push(f.to_string()),
                        Some((_, None)) => {}
                        None => keyed.push((k, Some(vec![f.to_string()]))),
                    }
                }
                _ => {
                    whole = true;
                    loose = true;
                }
            }
        }
        let after = if whole {
            if loose {
                e.approx.insert(format!(
                    "the change to `{sname}`, taken as a change to all of it"
                ));
            }
            e.declare_value(&format!("{}@after{at}", p.qualified_name(s)), &ty)
        } else if keyed.is_empty() {
            before.clone()
        } else {
            let fields_of: Vec<Option<Vec<String>>> =
                keyed.iter().map(|(_, f)| f.clone()).collect();
            let (after, news) =
                keyed_after(e, &ty, &before, keyed, &format!("{name}.{sname}"), env);
            changed = Some(
                news.into_iter()
                    .zip(fields_of)
                    .map(|((_, n), f)| (n, f))
                    .collect(),
            );
            after
        };
        e.set_state(s, StateView::After, after.clone());
        if after != before {
            // the before entries had their type; a changed entry needs it
            // again only where it changed: its changed fields' types and
            // its type's rules
            let inv = match (&changed, e.base(&ty)) {
                (Some(news), Ty::Map(_, vty)) => {
                    let opt = Ty::Optional(vty.clone());
                    let mut parts = Vec::new();
                    for (new, fields) in news {
                        match fields {
                            None => parts.push(e.inv(&opt, new.clone(), env)),
                            Some(fs) => {
                                let has = e.is_some(&opt, new.clone());
                                let v = e.val(&opt, new.clone());
                                let mut inner = Vec::new();
                                for f in fs {
                                    if let Some((x, ft)) = e.select_field(&vty, v.clone(), f) {
                                        inner.push(e.inv(&ft, x, env));
                                    }
                                }
                                inner.push(e.record_rules(&vty, v));
                                parts.push(implies(has, and(inner)));
                            }
                        }
                    }
                    and(parts)
                }
                _ => e.inv(&ty, after, env),
            };
            let l = Label {
                text: format!("the type of `{sname}` (after)"),
                module: s.module,
                span: p.def(s).span,
                counts: false,
            };
            e.assume(Some(l), inv);
        }
    }
    e.rules_for.insert((id.module, true));
}

/// A map after changing some entries: `store` of each changed key over
/// the before map. A whole entry gets any value (or none); a changed
/// field keeps the entry's presence and its other fields.
fn keyed_after(
    e: &mut Enc,
    ty: &Ty,
    before: &Sx,
    keyed: Vec<(Sx, Option<Vec<String>>)>,
    hint: &str,
    env: &Env,
) -> (Sx, Vec<(Sx, Sx)>) {
    let Ty::Map(kty, vty) = e.base(ty) else {
        return (before.clone(), Vec::new());
    };
    let opt = Ty::Optional(vty.clone());
    let mut after = before.clone();
    let mut new_vals = Vec::new();
    for (k, fields) in &keyed {
        let old = app("select", vec![before.clone(), k.clone()]);
        let new = match fields {
            None => e.fresh_value(&format!("{hint}.new"), &opt),
            Some(fs) => {
                let has = e.is_some(&opt, old.clone());
                let oldv = e.val(&opt, old.clone());
                match e.rebuild(&vty, oldv, fs, hint) {
                    Some(v) => {
                        let s = e.some(&opt, v);
                        ite(has, s, old.clone())
                    }
                    None => e.fresh_value(&format!("{hint}.new"), &opt),
                }
            }
        };
        after = app("store", vec![after, k.clone(), new.clone()]);
        new_vals.push((k.clone(), new));
    }
    // a fresh name for the after map, so its entries can be listed
    let sort = e.sort(ty);
    let name = e.fresh_const(&format!("{hint}@after"), sort);
    e.assume(None, eq(name.clone(), after));
    // its entries: the before entries at their after values, then the
    // changed keys that weren't there before
    let mut entries = Vec::new();
    let old = e.entries_of(before).unwrap_or_default();
    for (present, key, _) in &old {
        let cur = app("select", vec![name.clone(), key.clone()]);
        let has = e.is_some(&opt, cur.clone());
        let v = e.val(&opt, cur);
        entries.push((and(vec![present.clone(), has]), key.clone(), Some(v)));
    }
    for (i, (k, _)) in new_vals.iter().enumerate() {
        let cur = app("select", vec![name.clone(), k.clone()]);
        let has = e.is_some(&opt, cur.clone());
        let v = e.val(&opt, cur);
        let mut fresh = vec![has];
        for (present, key, _) in &old {
            fresh.push(not(and(vec![present.clone(), eq(key.clone(), k.clone())])));
        }
        for (k2, _) in &new_vals[..i] {
            fresh.push(not(eq(k2.clone(), k.clone())));
        }
        entries.push((and(fresh), k.clone(), Some(v)));
    }
    let _ = (kty, env);
    e.register_entries(name.clone(), entries);
    (name, new_vals)
}

impl Enc<'_> {
    /// A record value with some fields fresh and the rest from `old`.
    fn rebuild(&mut self, ty: &Ty, old: Sx, fields: &[String], hint: &str) -> Option<Sx> {
        let (def, args) = match self.base(ty) {
            Ty::Named { def, args } => (def, args),
            _ => return None,
        };
        let DefKind::Type(t) = &self.p.def(def).kind else {
            return None;
        };
        let TypeBody::Record { fields: fs, .. } = &t.body else {
            return None;
        };
        let fs: Vec<(String, Ty)> = fs
            .iter()
            .map(|f| (f.name.clone(), f.ty.subst(&args)))
            .collect();
        let mut xs = Vec::new();
        for (f, fty) in &fs {
            if fields.contains(f) {
                xs.push(self.fresh_value(&format!("{hint}.{f}"), fty));
            } else {
                xs.push(self.field_of(ty, old.clone(), f)?);
            }
        }
        let key = self.p.qualified_name(def);
        let key = if args.is_empty() {
            key
        } else {
            let a: Vec<String> = args.iter().map(|t| self.sort(t).to_string()).collect();
            format!("{key}<{}>", a.join(","))
        };
        Some(call(&sym(&format!("{key}.mk")), xs))
    }
}

#[cfg(test)]
mod tests;
