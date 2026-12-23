//! The todo implementation is proven, other requests running between its
//! calls included, and each planted bug in it is caught with a
//! counterexample that names what it breaks. These run Z3, and are
//! skipped when it isn't installed.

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

/// Plant a bug in `add` only: replace the first match after its start.
fn plant_in_add(from: &str, to: &str) -> String {
    let at = IMPL.find("  async add(ctx, title) {").unwrap();
    let i = at + IMPL[at..].find(from).expect(from);
    format!("{}{to}{}", &IMPL[..i], &IMPL[i + from.len()..])
}

/// The operation has a counterexample breaking something that mentions
/// `what`.
fn breaks(code: &str, op: &str, what: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, op) {
        Verdict::Counterexample { broken, trace } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{op}: {broken:?}");
            // the trace starts from the inputs, or from what a read saw
            assert!(
                trace
                    .iter()
                    .any(|t| t.starts_with("input") || t.contains("gives")),
                "{trace:?}"
            );
        }
        other => panic!("{op}: expected a counterexample, got {other:?}"),
    }
    // the other operations are untouched
    for (n, v) in &all {
        if n != op {
            assert!(
                matches!(v, Verdict::Proven { .. } | Verdict::NotVerified { .. }),
                "{n}: {v:?}"
            );
        }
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

const MINE_RESULT: &str = "the result holds exactly the values `mine` says";

#[test]
fn a_read_that_returns_other_users_todos_is_caught() {
    // searching every row (and checking that search) hands back every
    // user's todos
    // `mine` comes first in the file
    let code = IMPL
        .replacen(
            "const found = await ctx.Postgres.search(s.place.name, mine);",
            "const found = await ctx.Postgres.search(s.place.name, null);",
            1,
        )
        .replacen(
            "filter: mine, found }], new Map());",
            "filter: null, found }], new Map());",
            1,
        );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_that_drops_todos_is_caught() {
    let code = plant(
        "return s.values(rows);",
        "return s.values(rows).filter((t) => !t.done);",
    );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_that_searches_the_wrong_column_is_caught() {
    // the open todos of everyone: some of them aren't the user's, and
    // the user's done ones are missing
    let code = IMPL.replacen(
        "const mine = s.where.owner(user);",
        "const mine = s.where.done(false);",
        1,
    );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_without_its_check_mixes_moments() {
    // each get may see another moment: without the read-only transaction
    // the rows read needn't be the todos at any one moment
    let code = plant(
        "      const t = await ctx.Postgres.transaction(rows, [{ table: s.place.name, filter: mine, found }], new Map());\n      if (t.ok && t.value._tag === \"Committed\") return s.values(rows);",
        "      return s.values(rows);",
    );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_that_checks_only_the_search_is_caught() {
    // the search is checked, but not the rows read: one may have changed
    let code = plant(
        "await ctx.Postgres.transaction(rows, [",
        "await ctx.Postgres.transaction(new Map(), [",
    );
    breaks(&code, "Todos.mine", MINE_RESULT);
}

#[test]
fn a_read_built_some_other_way_is_never_a_pass() {
    // the old `mine`: rows pushed into an array, then filtered; the
    // verifier can't read it, and says so instead of passing it
    let start = IMPL.find("  async mine(ctx) {").unwrap();
    let end = IMPL.find("  async add(ctx, title) {").unwrap();
    let old = "  async mine(ctx) {
    const user = await ctx.Session.user();
    const s = Todos.todosStore(ctx.Postgres);
    const rows = [];
    for (const r of await ctx.Postgres.search(s.place.name, null)) {
      const row = await ctx.Postgres.get(r);
      if (row !== null) rows.push(s.value(row));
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
        Options::default(),
    )
    .unwrap();
    assert!(!diags.is_empty());
    assert!(reports.iter().all(|r| r.name != "Todos.mine"));
}

#[test]
fn what_is_taken_on_trust_is_reported() {
    let Some(reports) = reports_with(IMPL, Options::default()) else {
        return;
    };
    let of = |name: &str| &reports.iter().find(|r| r.name == name).unwrap().assumes;
    let add = of("Todos.add");
    assert!(add.iter().any(|a| a.contains("`$.newId()`")), "{add:?}");
    assert!(add.iter().any(|a| a.contains("`Clock.now()`")), "{add:?}");
    assert!(
        add.iter().any(|a| a.contains("`Session.user()`")),
        "{add:?}"
    );
    // other requests are modelled, so nothing says they aren't
    assert!(!add.iter().any(|a| a.contains("one at a time")), "{add:?}");
    // purge makes no id and asks for no user
    let purge = of("Todos.purge");
    assert!(
        !purge
            .iter()
            .any(|a| a.contains("newId") || a.contains("Session")),
        "{purge:?}"
    );
}

#[test]
fn the_bounded_check_alone_cant_reach_too_many() {
    let opts = Options {
        unbounded: false,
        ..Options::default()
    };
    let Some(all) = verify_with(IMPL, opts) else {
        return;
    };
    for op in ["add", "complete", "remove", "purge", "restore"] {
        let v = verdict(&all, &format!("Todos.{op}"));
        assert!(
            matches!(v, Verdict::Proven { bound: 3, unexamined, .. } if op == "add" || unexamined.is_empty()),
            "{op}: {v:?}"
        );
    }
    let Verdict::Proven { unexamined, .. } = verdict(&all, "Todos.add") else {
        unreachable!()
    };
    assert_eq!(unexamined.len(), 1, "{unexamined:?}");
}

#[test]
fn an_off_by_one_limit_is_caught_with_100_todos() {
    // the 101st todo gets through: no state with 3 entries shows it; a
    // replay on 100 real todos confirms it before it is reported
    let code = plant("found.size >= 100", "found.size > 100");
    let Some(all) = verify(&code) else { return };
    match verdict(&all, "Todos.add") {
        Verdict::Counterexample { broken, trace } => {
            assert!(
                broken.iter().any(|b| b.contains("TooMany(100)")),
                "{broken:?}"
            );
            assert!(
                trace.iter().any(|t| t.contains("(100 entries)")),
                "{trace:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
}

#[test]
fn counting_the_wrong_todos_is_caught_with_100_todos() {
    // 100 finished todos: the code counts only unfinished ones
    let code = plant_in_add("s.where.owner(user)", "s.where.done(false)");
    let Some(all) = verify(&code) else { return };
    match verdict(&all, "Todos.add") {
        Verdict::Counterexample { trace, .. } => {
            assert!(
                trace.iter().any(|t| t.contains("(100 entries)")),
                "{trace:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
}

// ---- requests that overlap

#[test]
fn a_count_without_its_scan_lets_a_101st_todo_in() {
    // another request adds the 100th todo between the search and the
    // commit: without the scan, the transaction doesn't notice
    let code = plant_in_add("[{ table: s.place.name, filter: mine, found }]", "[]");
    let Some(all) = verify(&code) else { return };
    match verdict(&all, "Todos.add") {
        Verdict::Counterexample { broken, trace } => {
            assert!(
                broken.iter().any(|b| b.contains("rule `limitPerUser`")),
                "{broken:?}"
            );
            assert!(
                trace
                    .iter()
                    .any(|t| t.contains("as other requests left it (100 entries)")),
                "{trace:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
}

#[test]
fn a_write_that_doesnt_read_what_it_checked_is_caught() {
    // another request removes the todo between the get and the commit,
    // and complete brings it back
    let code = IMPL.replacen(
        "new Map([[ref, row]]),\n        [],\n        new Map([[ref, s.row(id, { ...todo, done: true, completedAt })]]),",
        "new Map(),\n        [],\n        new Map([[ref, s.row(id, { ...todo, done: true, completedAt })]]),",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.complete", "NotFound(id)");
}

#[test]
fn a_conflict_is_not_a_success() {
    // on a conflict nothing changed, so returning ok breaks `then`
    let code = IMPL.replacen(
        "      if (r.ok && r.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async remove",
        "      return $.ok(undefined);\n    }\n  },\n\n  async remove",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.complete", "after.todos[id].done == true");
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
        "the request stops instead of trying again",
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
        "the `on` facts hold where the transaction commits",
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
        "after.todos[id].completedAt == (todo.completedAt ?: Clock.now())",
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

const REMOVE_CHECK: &str = "      if (todo.owner !== user) return $.err(Todos.NotYours(id));\n      const r = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));";

#[test]
fn a_missing_check_lets_a_fails_line_through() {
    let code = plant(
        REMOVE_CHECK,
        "      const r = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));",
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
        "new Map([[ref, s.row(todo.id, todo)]]),",
        "new Map([[s.ref(user), s.row(user, todo)]]),",
    );
    breaks(&code, "Todos.add", "changes only where `changes` says");
}

#[test]
fn a_row_under_another_ref_is_caught() {
    let code = plant(
        "new Map([[ref, s.row(todo.id, todo)]]),",
        "new Map([[ref, s.row(user, todo)]]),",
    );
    breaks(&code, "Todos.add", "is for its ref's key");
}

#[test]
fn a_forgotten_write_breaks_then() {
    let code = plant(
        "new Map([[ref, row]]), [], new Map([[ref, null]]));\n      if (r.ok && r.value._tag === \"Committed\") return $.ok(undefined);\n      if (r.ok && r.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async purge",
        "new Map([[ref, row]]), [], new Map());\n      if (r.ok && r.value._tag === \"Committed\") return $.ok(undefined);\n      if (r.ok && r.value._tag === \"Unknown\") throw new $.Defect(\"Postgres lost the connection during COMMIT\");\n    }\n  },\n\n  async purge",
    );
    breaks(&code, "Todos.remove", "id !in after.todos");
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
        "      if (todo.owner !== user) {\n        const gone = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));\n        if (gone.ok && gone.value._tag === \"Unknown\") throw new $.Defect(\"lost\");\n        return $.err(Todos.NotYours(id));\n      }\n      const completedAt",
    );
    breaks(
        &code,
        "Todos.complete",
        "a failed action leaves `todos` unchanged",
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
        Options::default(),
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
