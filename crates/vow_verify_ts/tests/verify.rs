//! The todo implementation is proven, and each planted bug in it is
//! caught with a counterexample that names what it breaks. These run Z3,
//! and are skipped when it isn't installed.

use std::path::Path;
use std::time::Duration;

use vow_span::FileId;
use vow_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/todo/impl/todos.ts");

fn solver() -> Option<vow_solver::Solver> {
    let s = vow_solver::Solver::z3(Duration::from_secs(20));
    match s.version() {
        Ok(_) => Some(s),
        Err(e) => {
            assert!(std::env::var_os("VOW_REQUIRE_Z3").is_none(), "{e}");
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

fn reports_with(code: &str, opts: Options) -> Option<Vec<vow_verify::Report>> {
    let solver = solver()?;
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let (project, diags) = vow_project::Project::load(&dir);
    assert!(diags.iter().all(|d| !d.is_error()));
    let checked = vow_check::check(&project);
    assert!(checked.diagnostics.iter().all(|d| !d.is_error()));
    let (imp, diags) = vow_verify_ts::parse(FileId(0), code);
    assert!(diags.is_empty(), "{diags:?}");
    let contract = |f: FileId, s: vow_span::Span| project.files.get(f).slice(s).to_string();
    let (reports, diags) = vow_verify::verify(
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

/// The operation has a counterexample breaking something that mentions
/// `what`.
fn breaks(code: &str, op: &str, what: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, op) {
        Verdict::Counterexample { broken, trace } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{op}: {broken:?}");
            assert!(trace.iter().any(|t| t.starts_with("input")), "{trace:?}");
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
    for op in ["add", "complete", "remove", "purge", "restore"] {
        let v = verdict(&all, &format!("Todos.{op}"));
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
    assert!(matches!(
        verdict(&all, "Todos.mine"),
        Verdict::NotVerified { .. }
    ));
}

#[test]
fn a_leaky_read_is_never_a_pass() {
    // `mine` hands back every user's todos; reads aren't proven yet, so
    // the answer must say so rather than look clean
    let code = plant(
        "return rows.map(([, t]) => t).filter((t) => t.owner === user);",
        "return rows.map(([, t]) => t);",
    );
    let Some(all) = verify(&code) else { return };
    assert!(
        matches!(verdict(&all, "Todos.mine"), Verdict::NotVerified { .. }),
        "{:?}",
        verdict(&all, "Todos.mine")
    );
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
    assert!(
        add.iter().any(|a| a == vow_verify::ONE_AT_A_TIME),
        "{add:?}"
    );
    // purge reads no clock and makes no id
    let purge = of("Todos.purge");
    assert!(
        !purge
            .iter()
            .any(|a| a.contains("newId") || a.contains("Clock")),
        "{purge:?}"
    );
    assert!(
        purge.iter().any(|a| a == vow_verify::ONE_AT_A_TIME),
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
    // the 101st todo gets through: no state with 3 entries shows it; the
    // check without a bound finds it, and a replay on 100 real todos
    // confirms it before it is reported
    let code = plant("t.owner === user) >= 100", "t.owner === user) > 100");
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
            assert!(
                trace.iter().any(|t| t.contains("`$.count(..)` gives 100")),
                "{trace:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
}

#[test]
fn counting_the_wrong_todos_is_caught_with_100_todos() {
    // 100 finished todos: the code counts none of them
    let code = plant("t.owner === user) >= 100", "t.done === false) >= 100");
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

#[test]
fn a_wrong_value_breaks_then() {
    breaks(
        &plant("done: true, completedAt", "done: false, completedAt"),
        "Todos.complete",
        "after.todos[id].done == true",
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

#[test]
fn a_missing_check_lets_a_fails_line_through() {
    let code = IMPL.replacen(
        "    if (todo.owner !== user) return $.err(Todos.NotYours(id));\n    await ctx.Todos.todos.remove(id);",
        "    await ctx.Todos.todos.remove(id);",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(
        &code,
        "Todos.remove",
        "NotYours(id) when todo.owner != Session.user()",
    );
}

#[test]
fn the_wrong_error_is_caught() {
    let code = IMPL.replacen(
        "if (todo.owner !== user) return $.err(Todos.NotYours(id));\n    await ctx.Todos.todos.remove(id);",
        "if (todo.owner !== user) return $.err(Todos.NotFound(id));\n    await ctx.Todos.todos.remove(id);",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.remove", "the error of the first `fails` line");
}

#[test]
fn a_write_under_the_wrong_key_breaks_the_frame_and_rules() {
    let code = IMPL.replacen(
        "await ctx.Todos.todos.put(todo.id, todo);\n    return $.ok(todo);",
        "await ctx.Todos.todos.put(user, todo);\n    return $.ok(todo);",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.add", "changes only where `changes` says");
}

#[test]
fn a_forgotten_write_breaks_then() {
    let code = IMPL.replacen(
        "    await ctx.Todos.todos.remove(id);\n    return $.ok(undefined);\n  },\n\n  async purge",
        "    return $.ok(undefined);\n  },\n\n  async purge",
        1,
    );
    assert_ne!(code, IMPL);
    breaks(&code, "Todos.remove", "id !in after.todos");
}

#[test]
fn a_broken_record_rule_is_caught_where_the_record_is_built() {
    breaks(
        &plant("done: true, completedAt", "done: true, completedAt: null"),
        "Todos.complete",
        "the `Todo` built at line",
    );
}

#[test]
fn a_failed_action_must_not_write() {
    let code = IMPL.replacen(
        "if (todo.owner !== user) return $.err(Todos.NotYours(id));\n    const completedAt",
        "if (todo.owner !== user) {\n      await ctx.Todos.todos.remove(id);\n      return $.err(Todos.NotYours(id));\n    }\n    const completedAt",
        1,
    );
    assert_ne!(code, IMPL);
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
