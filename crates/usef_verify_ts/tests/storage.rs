//! Nothing about storage is built into the verifier: what a storage
//! module's functions do is proven from its own contract, whatever they
//! are called.
//!
//! - The Postgres contract is proven to mean a read of one row, a search
//!   and a commit that holds only if what was read and searched is still
//!   true.
//! - A copy of the todo project whose storage module is called `MyDb`,
//!   with every function, outcome, parameter and field renamed and the
//!   commit's parameters in another order, gets the same answers.
//! - A storage module that promises less gets less: without the promise
//!   that searches still hold, the 101st todo gets in; without the
//!   promise that other rows stay as they were, nothing is proven.
//!
//! These run Z3, and are skipped when it isn't installed.

use std::path::{Path, PathBuf};
use std::time::Duration;

use usef_span::FileId;
use usef_verify::meaning::{Case, Effect, Meaning};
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
fn verify(dir: &Path, code: &str) -> Option<(Verdicts, Vec<String>)> {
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
        Options::default(),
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

/// What the storage module of a project is proven to mean, by function.
fn meanings(dir: &Path) -> Option<Vec<(String, Meaning)>> {
    let solver = solver()?;
    let (project, _) = usef_project::Project::load(dir);
    let checked = usef_check::check(&project);
    assert!(checked.diagnostics.iter().all(|d| !d.is_error()));
    let p = &checked.program;
    let providers = usef_verify::meaning::providers(p);
    assert_eq!(providers.len(), 1);
    let s = usef_verify::meaning::storage(p, providers[0], &solver).unwrap();
    let mut out: Vec<(String, Meaning)> = s
        .fns
        .into_iter()
        .map(|(d, m)| (p.def(d).name.clone(), m))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Some(out)
}

fn effects(m: &Meaning) -> Vec<(&str, Effect)> {
    match m {
        Meaning::Commit(c) => c
            .cases
            .iter()
            .map(|Case { variant, effect }| (variant.as_str(), *effect))
            .collect(),
        other => panic!("not a commit: {other:?}"),
    }
}

// ---- the Postgres contract itself

#[test]
fn the_postgres_contract_is_proven_to_mean_read_search_and_commit() {
    let Some(all) = meanings(&todo_dir()) else {
        return;
    };
    let of = |n: &str| &all.iter().find(|(name, _)| name == n).unwrap().1;
    assert_eq!(*of("get"), Meaning::Entry);
    assert_eq!(
        *of("search"),
        Meaning::Search {
            table: 0,
            filter: 1
        }
    );
    let Meaning::Commit(c) = of("transaction") else {
        panic!("{:?}", of("transaction"));
    };
    assert_eq!((c.reads, c.scans, c.writes), (0, 1, 2));
    assert_eq!(
        effects(of("transaction")),
        vec![
            (
                "Committed",
                Effect::Applied {
                    reads: true,
                    scans: true
                }
            ),
            ("Conflict", Effect::Nothing),
            (
                "Unknown",
                Effect::Either {
                    reads: true,
                    scans: true
                }
            ),
        ]
    );
}

// ---- the same contract under other names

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
                "{ table: s.place.name, filter: mine, found }",
                "{ place: s.place.name, only: mine, hits: found }",
            ),
            ("\"Committed\"", "\"Saved\""),
            ("\"Unknown\"", "\"Unsure\""),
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
fn a_storage_module_under_other_names_means_the_same() {
    let dir = mydb_project("renamed", &|c| c);
    let Some(all) = meanings(&dir) else { return };
    let of = |n: &str| &all.iter().find(|(name, _)| name == n).unwrap().1;
    assert_eq!(*of("fetch"), Meaning::Entry);
    assert_eq!(
        *of("lookup"),
        Meaning::Search {
            table: 1,
            filter: 0
        }
    );
    let Meaning::Commit(c) = of("commit") else {
        panic!("{:?}", of("commit"));
    };
    // which map is written is proven, not read off a name or a position
    assert_eq!((c.reads, c.scans, c.writes), (1, 2, 0));
    assert_eq!(
        (
            c.scan_table.as_str(),
            c.scan_filter.as_str(),
            c.scan_found.as_str()
        ),
        ("place", "only", "hits")
    );
    assert_eq!(
        effects(of("commit")),
        vec![
            (
                "Saved",
                Effect::Applied {
                    reads: true,
                    scans: true
                }
            ),
            ("Clash", Effect::Nothing),
            (
                "Unsure",
                Effect::Either {
                    reads: true,
                    scans: true
                }
            ),
        ]
    );
}

#[test]
fn the_todo_app_on_a_renamed_storage_module_is_proven_the_same() {
    let dir = mydb_project("renamed-app", &|c| c);
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL)) else {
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
    let at = code.find("  async add(ctx, title) {").unwrap();
    let from = "[{ place: s.place.name, only: mine, hits: found }]";
    let i = at + code[at..].find(from).unwrap();
    let code = format!("{}[]{}", &code[..i], &code[i + from.len()..]);
    let Some((all, problems)) = verify(&dir, &code) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    match verdict(&all, "Todos.add") {
        Verdict::Counterexample { broken, .. } => {
            assert!(
                broken.iter().any(|b| b.contains("limitPerUser")),
                "{broken:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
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
    let Some(all) = meanings(&dir) else { return };
    let commit = &all.iter().find(|(n, _)| n == "commit").unwrap().1;
    assert_eq!(
        effects(commit)[0],
        (
            "Saved",
            Effect::Applied {
                reads: true,
                scans: false
            }
        )
    );
    // the same code as before: `add` counts through a search, and now
    // another request can add the 100th todo before the commit
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL)) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    match verdict(&all, "Todos.add") {
        Verdict::Counterexample { broken, .. } => {
            assert!(
                broken.iter().any(|b| b.contains("limitPerUser")),
                "{broken:?}"
            );
        }
        other => panic!("expected a counterexample, got {other:?}"),
    }
    // what never relied on a search is proven as before
    for op in ["complete", "remove", "restore"] {
        let v = verdict(&all, &format!("Todos.{op}"));
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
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
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL)) else {
        return;
    };
    assert!(problems.is_empty(), "{problems:?}");
    // `complete` writes the row it read with `done` set: another request
    // may have removed or changed the todo in between
    let v = verdict(&all, "Todos.complete");
    assert!(!matches!(v, Verdict::Proven { .. }), "{v:?}");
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
fn without_the_promise_that_other_rows_stay_nothing_is_proven() {
    let dir = mydb_project("no-frame", &without_frame);
    let Some(all) = meanings(&dir) else { return };
    let commit = &all.iter().find(|(n, _)| n == "commit").unwrap().1;
    assert_eq!(effects(commit)[0], ("Saved", Effect::Unframed));
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL)) else {
        return;
    };
    // every operation commits, so none is verified, and each says why
    assert!(all.is_empty(), "{all:?}");
    assert!(
        problems
            .iter()
            .any(|p| p.contains("doesn't promise") && p.contains("stay as they were")),
        "{problems:?}"
    );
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
fn a_read_that_is_not_the_row_at_its_ref_is_not_used() {
    let dir = mydb_project("wrong-read", &wrong_read);
    let Some(all) = meanings(&dir) else { return };
    let fetch = &all.iter().find(|(n, _)| n == "fetch").unwrap().1;
    assert!(matches!(fetch, Meaning::Unclear(_)), "{fetch:?}");
    let Some((all, problems)) = verify(&dir, &mydb_code(IMPL)) else {
        return;
    };
    // `add` and `restore` read no single row; everything that does is
    // refused
    let read_none: Vec<&str> = all.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(read_none, ["Todos.add", "Todos.restore"]);
    assert!(
        problems.iter().any(|p| p.contains("MyDb.fetch")),
        "{problems:?}"
    );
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
fn a_search_that_ignores_its_filter_is_not_used() {
    let dir = mydb_project("wide-search", &search_without_filter);
    let Some(all) = meanings(&dir) else { return };
    let lookup = &all.iter().find(|(n, _)| n == "lookup").unwrap().1;
    assert!(matches!(lookup, Meaning::Unclear(_)), "{lookup:?}");
}
