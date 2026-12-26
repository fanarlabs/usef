//! The todo implementation is proven, other requests running between its
//! calls included. A planted bug in it is never a pass: the verifier
//! gives a counterexample, or says which check it couldn't decide, and
//! that check is the one the bug breaks. These run Z3, and are skipped
//! when it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/todo/impl/todos.ts");

fn solver() -> Option<usef_solver::Solver> {
    let s = usef_solver::Solver::z3(Duration::from_secs(20));
    match s.version() {
        Ok(_) => Some(s),
        Err(e) => {
            assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
            eprintln!("z3 not installed; skipping");
            None
        }
    }
}

/// Each operation's name and verdict.
fn verify(code: &str) -> Option<Vec<(String, Verdict)>> {
    verify_with(code, Options::default())
}

fn verify_with(code: &str, opts: Options) -> Option<Vec<(String, Verdict)>> {
    Some(
        reports_with(code, opts)?
            .into_iter()
            .map(|r| (r.name, r.verdict))
            .collect(),
    )
}

fn reports_with(code: &str, opts: Options) -> Option<Vec<usef_verify::Report>> {
    let solver = solver()?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let (project, diags) = usef_project::Project::load(&dir);
    assert!(diags.iter().all(|d| !d.is_error()));
    let checked = usef_check::check(&project);
    assert!(checked.diagnostics.iter().all(|d| !d.is_error()));
    let (imp, diags) = usef_verify_ts::parse(FileId(0), code);
    assert!(diags.is_empty(), "{diags:?}");
    let contract = |f: FileId, s: usef_span::Span| project.files.get(f).slice(s).to_string();
    let (reports, diags) = usef_verify::verify(
        &checked.program,
        &imp.unwrap(),
        code,
        &contract,
        &solver,
        opts,
    )
    .unwrap();
    assert!(diags.is_empty(), "{diags:?}");
    Some(reports)
}

fn verdict<'a>(all: &'a [(String, Verdict)], name: &str) -> &'a Verdict {
    &all.iter().find(|(n, _)| n == name).unwrap().1
}

/// Plant a bug: replace text that occurs exactly once.
fn plant(from: &str, to: &str) -> String {
    assert_eq!(IMPL.matches(from).count(), 1, "{from}");
    IMPL.replace(from, to)
}

/// The code is not proven: the verifier shows a counterexample that
/// breaks one of `what`, or says that one of them is the check it
/// couldn't decide. Only `op` is verified, and an undecided check isn't
/// asked again with other solver seeds (that would only take longer to
/// say the same).
fn check(code: &str, op: &'static str, what: &[&str], example: bool) {
    let Some(all) = verify_with(code, only(op)) else {
        return;
    };
    let named = |text: &str| what.iter().any(|w| text.contains(w));
    match verdict(&all, op) {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| named(b)), "{op}: {broken:?}");
        }
        // which of the checks a mistake leaves undecided is found first
        // depends on the solver's timing: any of them is the answer
        Verdict::Unknown { reason } => {
            assert!(reason.contains("couldn't decide"), "{op}: {reason}");
            assert!(
                !(example && examples()),
                "{op}: expected a counterexample: {reason}"
            );
        }
        other => panic!("{op}: expected a counterexample or an undecided check, got {other:?}"),
    }
}

fn breaks(code: &str, op: &'static str, what: &str) {
    let what: Vec<&str> = what.split('|').collect();
    check(code, op, &what, true);
}

/// The same for a bug whose example the solvers don't find yet (it needs
/// a fuller state, such as 100 todos): "couldn't decide" is the answer
/// for now, and a counterexample is welcome.
fn stuck(code: &str, op: &'static str, what: &[&str]) {
    check(code, op, what, false);
}

/// Whether cvc5 is installed: the second solver, which finds the example
/// for wrong code.
fn examples() -> bool {
    let z3 = usef_solver::Solver::z3(Duration::from_secs(1));
    let found = z3.cvc5(Duration::from_secs(1)).is_some();
    assert!(
        found || std::env::var_os("USEF_REQUIRE_CVC5").is_none(),
        "cvc5 not found"
    );
    found
}

/// Verify one operation, without asking an undecided check again.
fn only(op: &'static str) -> Options {
    Options {
        only: op.split('.').next_back(),
        retries: false,
        ..Options::default()
    }
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

#[test]
fn the_todo_implementation_is_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    // `TooMany` included: it needs 100 todos, which only the proof for
    // every size reaches
    for op in ["mine", "add", "complete", "remove", "purge", "restore"] {
        let v = verdict(&all, &format!("Todos.{op}"));
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
}

// ---- reads: `mine` returns exactly the todos the definition says, at
// one moment, though other requests run between its calls

/// The check on a write: what the place holds after is what the store
/// line says of the state the contract promises.
const STORE: &str = "the place of `todos` holds exactly what its store line says";
/// The check on a step that must not write.
const LEFT: &str = "leaves what this module stores as it was";
const MINE_RESULT: &str = "the result holds exactly the values `mine` says";

#[test]
fn a_read_that_returns_other_users_todos_is_caught() {
    let code = plant("(t) => t.owner === user);", "(t) => true);");
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_that_drops_todos_is_caught() {
    let code = plant(
        "(t) => t.owner === user);",
        "(t) => t.owner === user && !t.done);",
    );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_that_filters_on_the_wrong_field_is_caught() {
    // the open todos of everyone: some of them aren't the user's, and
    // the user's done ones are missing
    let code = plant("(t) => t.owner === user);", "(t) => !t.done);");
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_of_another_table_is_caught() {
    // `mine` reads the whole table in one call, so there is no check to
    // leave out; reading another table is a mistake of the same kind
    let code = plant(
        "const rows = await ctx.Postgres.table(\"todos\" as Postgres.Name);",
        "const rows = await ctx.Postgres.table(\"done\" as Postgres.Name);",
    );
    breaks(
        &code,
        "Todos.mine",
        &format!("{MINE_RESULT}|isn't null|reads inside the list"),
    );
}

#[test]
fn a_read_built_some_other_way_is_never_a_pass() {
    // rows pushed into an array inside a loop, then filtered: the
    // verifier can't read it, and says so instead of passing it
    let start = IMPL.find("  async mine(ctx) {").unwrap();
    let end = IMPL.find("  async add(ctx, title) {").unwrap();
    let old = "  async mine(ctx) {
    const user = await ctx.Session.user();
    const rows = [];
    for (const r of await ctx.Postgres.search(\"todos\" as Postgres.Name, null)) {
      const row = await ctx.Postgres.get(r);
      if (row !== null) rows.push(todoOf(ctx, row));
    }
    return rows.filter((t) => t.owner === user);
  },

";
    let code = format!("{}{old}{}", &IMPL[..start], &IMPL[end..]);
    let Some(solver) = solver() else { return };
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let (project, _) = usef_project::Project::load(&dir);
    let checked = usef_check::check(&project);
    let (imp, _) = usef_verify_ts::parse(FileId(0), &code);
    let contract = |f: FileId, s: usef_span::Span| project.files.get(f).slice(s).to_string();
    let (reports, diags) = usef_verify::verify(
        &checked.program,
        &imp.unwrap(),
        &code,
        &contract,
        &solver,
        only("Todos.mine"),
    )
    .unwrap();
    assert!(!diags.is_empty());
    assert!(reports.iter().all(|r| r.name != "Todos.mine"));
}

#[test]
fn what_is_taken_on_trust_is_reported() {
    let of = |op: &'static str| -> Option<Vec<String>> {
        let opts = Options {
            only: Some(op),
            ..Options::default()
        };
        Some(reports_with(IMPL, opts)?.remove(0).assumes)
    };
    // every trust line of a function or action the path calls
    let Some(add) = of("add") else { return };
    for called in ["Clock.now", "Session.user", "Postgres.transaction"] {
        assert!(add.iter().any(|a| a.contains(called)), "{called}: {add:?}");
    }
    // purge asks for no user
    let Some(purge) = of("purge") else { return };
    assert!(!purge.iter().any(|a| a.contains("Session")), "{purge:?}");
}

/// The check on small states alone (3 entries in each collection) used
/// to prove the actions "up to 3 entries". With a row as an ordinary
/// list of fields, the solver doesn't settle those questions in time, so
/// on its own it decides nothing: never a pass.
#[test]
fn the_bounded_check_alone_decides_nothing_yet() {
    let opts = Options {
        unbounded: false,
        ..only("Todos.complete")
    };
    let Some(all) = verify_with(IMPL, opts) else {
        return;
    };
    let v = verdict(&all, "Todos.complete");
    // when this is proven up to 3 entries again, say so here
    assert!(matches!(v, Verdict::Unknown { .. }), "{v:?}");
}

#[test]
fn an_off_by_one_limit_is_caught() {
    // the 101st todo gets through
    let code = plant("found.size >= 100", "found.size > 100");
    stuck(&code, "Todos.add", &["TooMany(100)", "limitPerUser"]);
}

#[test]
fn counting_the_wrong_todos_is_caught() {
    // 100 finished todos: the code counts only unfinished ones
    let code = plant(
        "      col: \"owner_id\" as Postgres.Name,\n      value: ctx.Postgres.write(Postgres.id(\"owner_id\" as Postgres.Name), user),\n    };\n    while (true) {",
        "      col: \"done\" as Postgres.Name,\n      value: ctx.Postgres.write(Postgres.bool(\"done\" as Postgres.Name), false),\n    };\n    while (true) {",
    );
    stuck(&code, "Todos.add", &["TooMany(100)", "limitPerUser"]);
}

// ---- requests that overlap

#[test]
fn a_count_without_its_scan_lets_a_101st_todo_in() {
    // another request adds the 100th todo between the search and the
    // commit: without the scan, the transaction doesn't notice
    let code = plant(
        "[{ table: \"todos\" as Postgres.Name, filter: mine, found }]",
        "[]",
    );
    stuck(&code, "Todos.add", &["limitPerUser", "TooMany(100)"]);
}

#[test]
fn a_write_that_doesnt_read_what_it_checked_is_caught() {
    // another request removes the todo between the get and the commit,
    // and complete brings it back
    let code = IMPL.replacen(
        "new Map([[at, r]]),\n        [],\n        new Map([[at, row(ctx, { ...todo, done: true, completedAt })]]),",
        "new Map(),\n        [],\n        new Map([[at, row(ctx, { ...todo, done: true, completedAt })]]),",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.complete", "NotFound(id)");
}

#[test]
fn a_conflict_is_not_a_success() {
    // on a conflict nothing changed, so returning ok breaks `then`
    let code = IMPL.replacen(
        "      if (t.ok && t.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async remove",
        "      return $.ok(undefined);\n    }\n  },\n\n  async remove",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(
        &code,
        "Todos.complete",
        &format!("{}|{}", "after.todos[id].done == true", STORE),
    );
}

#[test]
fn an_unknown_outcome_is_never_retried() {
    let code = IMPL.replacen(
        "      if (r.ok && r.value._tag === \"Committed\") return $.ok(todo);\n      if (r.ok && r.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n",
        "      if (r.ok && r.value._tag === \"Committed\") return $.ok(todo);\n",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(
        &code,
        "Todos.add",
        &format!("{}|{}", "the request stops instead of trying again", LEFT),
    );
}

#[test]
fn an_automatic_action_checks_on_again_in_its_transaction() {
    // purge deletes a todo finished a moment ago
    let code = plant(
        "      if ((await ctx.Clock.now()) - completedAt < 30 * 24 * 60 * 60 * 1000) return $.ok(undefined);\n",
        "",
    );
    breaks(
        &code,
        "Todos.purge",
        "the `on` facts hold where the transaction commits|the `on` facts hold where the action changes its state",
    );
}

// ---- one request's own mistakes

#[test]
fn a_wrong_value_breaks_then() {
    // a todo finished before gets a new completion time
    breaks(
        &plant(
            "const completedAt = todo.completedAt ?? (await ctx.Clock.now());",
            "const completedAt = await ctx.Clock.now();",
        ),
        "Todos.complete",
        &format!(
            "{}|{}",
            "after.todos[id].completedAt == (todo.completedAt ?: Clock.now())", STORE
        ),
    );
}

#[test]
fn a_wrong_time_breaks_then() {
    breaks(
        &plant(
            "createdAt: await ctx.Clock.now(),",
            "createdAt: 0 as $.Time,",
        ),
        "Todos.add",
        "todo.createdAt == Clock.now()",
    );
}

const REMOVE_CHECK: &str = "      if (todo.owner !== user) return $.err(Todos.NotYours(id));\n      const t = await ctx.Postgres.transaction(new Map([[at, r]]), [], new Map([[at, null]]));";

#[test]
fn a_missing_check_lets_a_fails_line_through() {
    let code = plant(
        REMOVE_CHECK,
        "      const t = await ctx.Postgres.transaction(new Map([[at, r]]), [], new Map([[at, null]]));",
    );
    breaks(
        &code,
        "Todos.remove",
        "NotYours(id) when todo.owner != Session.user()",
    );
}

#[test]
fn the_wrong_error_is_caught() {
    let code = plant(
        REMOVE_CHECK,
        &REMOVE_CHECK.replace("NotYours(id)", "NotFound(id)"),
    );
    breaks(&code, "Todos.remove", "the error of the first `fails` line");
}

#[test]
fn a_write_under_the_wrong_key_breaks_the_frame_and_rules() {
    let code = plant(
        "new Map([[at, row(ctx, todo)]]),\n",
        "new Map([[ref(ctx, user), row(ctx, { ...todo, id: user })]]),\n",
    );
    breaks(
        &code,
        "Todos.add",
        &format!("{}|{}", "changes only where `changes` says", STORE),
    );
}

#[test]
fn a_row_under_another_ref_is_caught() {
    let code = plant(
        "new Map([[at, row(ctx, todo)]]),\n",
        "new Map([[at, row(ctx, { ...todo, id: user })]]),\n",
    );
    stuck(&code, "Todos.add", &[STORE]);
}

#[test]
fn a_forgotten_write_breaks_then() {
    let code = plant(
        "new Map([[at, r]]), [], new Map([[at, null]]));\n      if (t.ok && t.value._tag === \"Committed\") return $.ok(undefined);\n      if (t.ok && t.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async purge",
        "new Map([[at, r]]), [], new Map());\n      if (t.ok && t.value._tag === \"Committed\") return $.ok(undefined);\n      if (t.ok && t.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async purge",
    );
    breaks(
        &code,
        "Todos.remove",
        &format!("{}|{}", "id !in after.todos", STORE),
    );
}

#[test]
fn a_broken_record_rule_is_caught_where_the_record_is_built() {
    breaks(
        &plant(
            "done: true, completedAt }",
            "done: true, completedAt: null }",
        ),
        "Todos.complete",
        "the `Todo` built at line",
    );
}

#[test]
fn a_failed_action_must_not_write() {
    let code = plant(
        "      if (todo.owner !== user) return $.err(Todos.NotYours(id));\n      const completedAt",
        "      if (todo.owner !== user) {\n        const gone = await ctx.Postgres.transaction(new Map([[at, r]]), [], new Map([[at, null]]));\n        if (gone.ok && gone.value._tag === \"Unknown\") throw new $.Defect(\"lost\");\n        return $.err(Todos.NotYours(id));\n      }\n      const completedAt",
    );
    // the write can also meet a conflict: the answer is then given at
    // that moment, when another request may have made the todo the
    // user's, and `NotYours` is no longer the error that fires
    breaks(
        &code,
        "Todos.complete",
        &format!(
            "{}|{}|{}",
            "a failed action leaves `todos` unchanged",
            LEFT,
            "`NotYours` is the error of the first `fails` line that fires"
        ),
    );
}

#[test]
fn a_wrong_cast_is_caught() {
    // a time before 1970 isn't a Time
    breaks(
        &plant(
            "done: true, completedAt }",
            "done: true, completedAt: -1 as $.Time }",
        ),
        "Todos.complete",
        "the cast `-1 as $.Time`",
    );
}

#[test]
fn a_rule_that_reads_the_clock_is_not_verified() {
    // time moves while nobody acts, so no action can keep this rule
    let Some(solver) = solver() else { return };
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let dir = std::env::temp_dir().join(format!("usef-clock-rule-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(&src).unwrap() {
        let e = e.unwrap();
        std::fs::copy(e.path(), dir.join(e.file_name())).unwrap();
    }
    let todos = dir.join("todos.usef");
    let mut text = std::fs::read_to_string(&todos).unwrap();
    text.push_str("\nrule recent = todos.values.all { Clock.now() - it.createdAt <= 365.days }\n");
    std::fs::write(&todos, text).unwrap();
    let (project, diags) = usef_project::Project::load(&dir);
    assert!(diags.iter().all(|d| !d.is_error()), "{diags:?}");
    let checked = usef_check::check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
    let (imp, _) = usef_verify_ts::parse(FileId(0), IMPL);
    let contract = |f: FileId, s: usef_span::Span| project.files.get(f).slice(s).to_string();
    let (reports, diags) = usef_verify::verify(
        &checked.program,
        &imp.unwrap(),
        IMPL,
        &contract,
        &solver,
        only("Todos.add"),
    )
    .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(diags.is_empty(), "{diags:?}");
    let add = reports.iter().find(|r| r.name == "Todos.add").unwrap();
    match &add.verdict {
        Verdict::NotVerified { reason } => {
            assert!(
                reason.contains("rule `recent`") && reason.contains("Clock.now"),
                "{reason}"
            );
        }
        other => panic!("expected not verified, got {other:?}"),
    }
}
