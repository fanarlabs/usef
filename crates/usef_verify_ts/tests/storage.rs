//! Nothing about storage is built into the verifier: after a call it
//! knows what the called module's contract says, whatever the module and
//! its functions are called.
//!
//! - A copy of the todo project whose storage module is called `MyDb`,
//!   with every function, outcome, parameter and field renamed and the
//!   commit's parameters in another order, gets the same answers.
//! - A storage module that promises less gets less: without the promise
//!   that searches still hold, the limit isn't proven; without the
//!   promise that rows read still hold, or that other rows stay as they
//!   were, or with a read or a search that gives something else, what
//!   leans on it isn't proven.
//!
//! A planted bug or a weaker promise is never a pass: the verifier gives
//! a counterexample, or says which check it couldn't decide.
//!
//! These run Z3, and are skipped when it isn't installed.

use std::path::{Path, PathBuf};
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

fn todo_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo")
}

/// A copy of the todo project with each file's name and text changed.
fn copy_of_todo(name: &str, change: &dyn Fn(&str, &str) -> (String, String)) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("usef-storage-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for entry in std::fs::read_dir(todo_dir()).unwrap() {
        let path = entry.unwrap().path();
        let file = path.file_name().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(&path).unwrap();
        let (file, text) = change(&file, &text);
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

type Verdicts = Vec<(String, Verdict)>;

/// The verdicts for an implementation of a project, and the places the
/// verifier couldn't read.
fn verify(dir: &Path, code: &str, opts: Options) -> Option<(Verdicts, Vec<String>)> {
    let solver = solver()?;
    let (project, diags) = usef_project::Project::load(dir);
    assert!(diags.iter().all(|d| !d.is_error()), "{diags:?}");
    let checked = usef_check::check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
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
    Some((
        reports.into_iter().map(|r| (r.name, r.verdict)).collect(),
        diags.iter().map(|d| format!("{d:?}")).collect(),
    ))
}

fn verdict<'a>(all: &'a [(String, Verdict)], name: &str) -> &'a Verdict {
    &all.iter().find(|(n, _)| n == name).unwrap().1
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

/// Verify one operation, without asking an undecided check again.
fn only(op: &'static str) -> Options {
    Options {
        only: Some(op),
        retries: false,
        ..Options::default()
    }
}

/// The operation is not proven: a counterexample, or an undecided check;
/// either names one of `what` (separated by `|`) when it is given. The
/// verifier names the first check it couldn't decide, and a bug can
/// leave more than one undecided.
fn not_proven(dir: &Path, code: &str, op: &'static str, what: Option<&str>) {
    let Some((all, problems)) = verify(dir, code, only(op)) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    let named = |text: &str| what.is_none_or(|w| w.split('|').any(|w| text.contains(w)));
    match verdict(&all, &format!("Todos.{op}")) {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| named(b)), "{op}: {broken:?}");
        }
        // which of the checks a mistake leaves undecided is found first
        // depends on the solver's timing: any of them is the answer
        Verdict::Unknown { reason } => {
            assert!(reason.contains("couldn't decide"), "{op}: {reason}");
        }
        other => panic!("{op}: expected a counterexample or an undecided check, got {other:?}"),
    }
}

/// Each `(from, to)` in order, every occurrence.
fn rename(text: &str, pairs: &[(&str, &str)]) -> String {
    let mut out = text.to_string();
    for (from, to) in pairs {
        assert!(out.contains(from), "nothing to rename: {from}");
        out = out.replace(from, to);
    }
    out
}

/// The storage contract with nothing left of its names: the module, the
/// three functions, their helpers, the outcomes, the parameters (in
/// another order) and a scan's fields.
fn mydb_contract(postgres: &str) -> String {
    rename(
        postgres,
        &[
            ("external module Postgres", "external module MyDb"),
            ("pub fn get(r: Ref)", "pub fn fetch(r: Ref)"),
            (
                "pub fn search(table: Name, filter: Filter?)",
                "pub fn lookup(only: Filter?, tableName: Name)",
            ),
            (
                "matching(rows, table, filter)",
                "among(rows, tableName, only)",
            ),
            ("matching(", "among("),
            ("stillTrue(", "nobodyTouched("),
            ("applies(", "saved("),
            (
                "pub action transaction(reads: Map<Ref, Row?>, scans: List<Scan>, writes: Map<Ref, Row?>)",
                "pub action commit(saving: Map<Ref, Row?>, seen: Map<Ref, Row?>, searched: List<Scan>)",
            ),
            (", reads, scans)", ", seen, searched)"),
            (", writes)", ", saving)"),
            (
                "{ table: Name, filter: Filter?, found: Set<Ref> }",
                "{ place: Name, only: Filter?, hits: Set<Ref> }",
            ),
            (
                "among(s, x.table, x.filter) == x.found",
                "among(s, x.place, x.only) == x.hits",
            ),
            ("Outcome.Committed", "Outcome.Saved"),
            ("Outcome.Conflict", "Outcome.Clash"),
            ("Outcome.Unknown", "Outcome.Unsure"),
            ("  Committed\n", "  Saved\n"),
            ("  Conflict ", "  Clash "),
            ("  Unknown ", "  Unsure "),
        ],
    )
}

/// The arguments of the call that starts at `open` (the index of its
/// `(`), split at top-level commas, and the index after its `)`.
fn call_args(code: &str, open: usize) -> (Vec<String>, usize) {
    let mut depth = 0;
    let mut args = Vec::new();
    let mut start = open + 1;
    for (i, c) in code[open..].char_indices() {
        let at = open + i;
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                if depth == 0 {
                    let last = code[start..at].trim();
                    if !last.is_empty() {
                        args.push(last.to_string());
                    }
                    return (args, at + 1);
                }
            }
            ',' if depth == 1 => {
                args.push(code[start..at].trim().to_string());
                start = at + 1;
            }
            _ => {}
        }
    }
    panic!("unclosed call");
}

/// Every call of `ctx.Postgres.<from>` as `ctx.MyDb.<to>`, with its
/// arguments in the order given (each number an old position).
fn recall(code: &str, from: &str, to: &str, order: &[usize]) -> String {
    let needle = format!("ctx.Postgres.{from}(");
    let mut out = String::new();
    let mut rest = code;
    while let Some(at) = rest.find(&needle) {
        let open = at + needle.len() - 1;
        let (args, end) = call_args(rest, open);
        assert_eq!(args.len(), order.len(), "{from}: {args:?}");
        let args: Vec<&str> = order.iter().map(|i| args[*i].as_str()).collect();
        out.push_str(&rest[..at]);
        out.push_str(&format!("ctx.MyDb.{to}({})", args.join(", ")));
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// The todo implementation written against `MyDb`.
fn mydb_code(code: &str) -> String {
    let code = recall(code, "get", "fetch", &[0]);
    let code = recall(&code, "search", "lookup", &[1, 0]);
    // commit(saving, seen, searched) from transaction(reads, scans, writes)
    let code = recall(&code, "transaction", "commit", &[2, 0, 1]);
    let code = rename(
        &code,
        &[
            (
                "{ table: \"todos\" as Postgres.Name, filter: mine, found }",
                "{ place: \"todos\" as Postgres.Name, only: mine, hits: found }",
            ),
            ("\"Committed\"", "\"Saved\""),
            ("\"Unknown\"", "\"Unsure\""),
            ("../ts/postgres.js", "../ts/my-db.js"),
            ("Postgres", "MyDb"),
        ],
    );
    assert!(!code.contains("transaction("), "{code}");
    code
}

fn mydb_project(name: &str, contract: &dyn Fn(String) -> String) -> PathBuf {
    copy_of_todo(name, &|file, text| {
        if file == "postgres.usef" {
            ("mydb.usef".to_string(), contract(mydb_contract(text)))
        } else {
            (file.to_string(), text.replace("Postgres", "MyDb"))
        }
    })
}

#[test]
fn the_todo_app_on_a_renamed_storage_module_is_proven_the_same() {
    let dir = mydb_project("renamed-app", &|c| c);
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL), Options::default()) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    for op in ["mine", "add", "complete", "remove", "purge", "restore"] {
        let v = verdict(&all, &format!("Todos.{op}"));
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
}

#[test]
fn a_planted_bug_on_a_renamed_storage_module_is_caught_the_same() {
    // `add` no longer tells the commit which search it relied on
    let dir = mydb_project("renamed-bug", &|c| c);
    let code = mydb_code(IMPL);
    let from = "[{ place: \"todos\" as MyDb.Name, only: mine, hits: found }]";
    assert_eq!(code.matches(from).count(), 1);
    let code = code.replace(from, "[]");
    not_proven(&dir, &code, "add", Some("limitPerUser|TooMany(100)"));
}

// ---- storage modules that promise less

/// A commit that doesn't promise the searches still hold: only the rows
/// read one by one are checked.
fn without_scans(contract: String) -> String {
    rename(
        &contract,
        &[(
            "  reads.all { (r, v) -> s[r] == v } &&\n  scans.all { x -> among(s, x.place, x.only) == x.hits }",
            "  reads.all { (r, v) -> s[r] == v }",
        )],
    )
}

#[test]
fn without_the_promise_that_searches_hold_the_limit_is_not_proven() {
    let dir = mydb_project("no-scans", &without_scans);
    // the same code as before: `add` counts through a search, and now
    // another request can add the 100th todo before the commit
    not_proven(
        &dir,
        &mydb_code(IMPL),
        "add",
        Some("limitPerUser|TooMany(100)"),
    );
    // what never relied on a search is proven as before
    let opts = Options {
        only: Some("complete"),
        ..Options::default()
    };
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL), opts) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    let v = verdict(&all, "Todos.complete");
    assert!(proven_for_every_state(v), "{v:?}");
}

/// A commit that doesn't promise the rows read still hold.
fn without_reads(contract: String) -> String {
    rename(
        &contract,
        &[(
            "  reads.all { (r, v) -> s[r] == v } &&\n  scans.all",
            "  scans.all",
        )],
    )
}

#[test]
fn without_the_promise_that_rows_read_hold_complete_is_not_proven() {
    let dir = mydb_project("no-reads", &without_reads);
    // `complete` writes the row it read with `done` set: another request
    // may have removed or changed the todo in between
    not_proven(&dir, &mydb_code(IMPL), "complete", None);
}

/// A commit that writes its rows but doesn't promise the others stay.
fn without_frame(contract: String) -> String {
    rename(
        &contract,
        &[(
            "  writes.all { (r, v) -> new[r] == v } &&\n  new.keys.all { r -> r in writes || new[r] == old[r] } &&\n  old.keys.all { r -> r in writes || r in new }",
            "  writes.all { (r, v) -> new[r] == v }",
        )],
    )
}

#[test]
fn without_the_promise_that_other_rows_stay_nothing_that_commits_is_proven() {
    let dir = mydb_project("no-frame", &without_frame);
    // a commit may now change any other row, so no rule of the todos
    // is known to hold after one
    not_proven(&dir, &mydb_code(IMPL), "complete", None);
    not_proven(&dir, &mydb_code(IMPL), "restore", None);
}

/// A read that gives some row, not the one asked for.
fn wrong_read(contract: String) -> String {
    rename(
        &contract,
        &[(
            "pub fn fetch(r: Ref): Row? = rows[r]",
            "pub fn fetch(r: Ref): Row? = rows.values.find { true }",
        )],
    )
}

#[test]
fn with_a_read_that_is_not_the_row_at_its_ref_complete_is_not_proven() {
    let dir = mydb_project("wrong-read", &wrong_read);
    // what `complete` read needn't be the todo it was asked about
    not_proven(&dir, &mydb_code(IMPL), "complete", None);
}

/// A search that forgets its filter: it gives the whole table.
fn search_without_filter(contract: String) -> String {
    rename(
        &contract,
        &[(
            "  among(rows, tableName, only)",
            "  among(rows, tableName, null)",
        )],
    )
}

#[test]
fn with_a_search_that_ignores_its_filter_add_is_not_proven() {
    let dir = mydb_project("wide-search", &search_without_filter);
    // `add` counts what the search found: now every user's todos, so it
    // refuses a user who has fewer than 100
    not_proven(&dir, &mydb_code(IMPL), "add", None);
}
