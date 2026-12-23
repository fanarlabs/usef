//! The library implementation, a second example of the two things the
//! shop does through storage: `borrow` counts a reader's loans that are
//! out through a search, and reports the first book that isn't in the
//! catalog after reading each one. Both actions are proven for every
//! state, and each planted bug is not. These run Z3, and are skipped when
//! it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/library/impl/library.ts");

const SCAN: &str = "[{ table: loans.place.name, filter: mine, found }]";

fn verify(code: &str) -> Option<Vec<(String, Verdict)>> {
    let (all, diags) = verify_with_problems(code)?;
    assert!(diags.is_empty(), "{diags:?}");
    Some(all)
}

/// The verdicts, and the places the verifier couldn't read.
type Verdicts = Vec<(String, Verdict)>;

fn verify_with_problems(code: &str) -> Option<(Verdicts, Vec<String>)> {
    let solver = usef_solver::Solver::z3(Duration::from_secs(20));
    if let Err(e) = solver.version() {
        assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
        return None;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/library");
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
        Options::default(),
    )
    .unwrap();
    let diags = diags.iter().map(|d| format!("{d:?}")).collect();
    Some((
        reports.into_iter().map(|r| (r.name, r.verdict)).collect(),
        diags,
    ))
}

fn verdict<'a>(all: &'a [(String, Verdict)], name: &str) -> &'a Verdict {
    &all.iter().find(|(n, _)| n == name).unwrap().1
}

fn plant(from: &str, to: &str) -> String {
    assert_eq!(IMPL.matches(from).count(), 1, "{from}");
    IMPL.replace(from, to)
}

/// A planted bug is never proven. Shop's text types (`Label` is `Nfc`)
/// still keep the solver from building an example in time, so some of
/// these answer unknown rather than with a counterexample; either way the
/// run fails. When a counterexample comes, it names what breaks.
fn breaks(code: &str, op: &str, what: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, op) {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{op}: {broken:?}");
        }
        Verdict::Unknown { .. } => {}
        other => panic!("{op}: a planted bug must not pass, got {other:?}"),
    }
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

#[test]
fn borrow_and_give_back_are_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    for op in ["Library.borrow", "Library.giveBack"] {
        let v = verdict(&all, op);
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
}

// The count: each of these counts something else than the contract's
// `outFor`, or refuses at another number.

#[test]
fn counting_returned_loans_too_is_caught() {
    let code = plant("(l) => !l.returned", "(l) => true");
    breaks(&code, "Library.borrow", "TooManyLoans");
}

#[test]
fn counting_what_the_search_found_is_caught() {
    let code = plant(
        "const out = $.count(loans.values(rows), (l) => !l.returned);",
        "const out = found.size;",
    );
    breaks(&code, "Library.borrow", "TooManyLoans");
}

#[test]
fn a_limit_one_too_high_is_caught() {
    let code = plant("out >= 2", "out >= 3");
    breaks(&code, "Library.borrow", "loansPerReader");
}

// The confirmation: the count is the contract's only where the
// transaction confirms the search and the rows read.

#[test]
fn lending_without_confirming_the_search_is_caught() {
    let code = plant(&format!("{SCAN}, new Map([[ref"), "[], new Map([[ref");
    breaks(&code, "Library.borrow", "loansPerReader");
}

#[test]
fn refusing_without_confirming_the_search_is_caught() {
    let from = format!(
        "}} else if (out >= 2) {{\n        const t = await ctx.Postgres.transaction(rows, {SCAN}"
    );
    let code = plant(
        &from,
        "} else if (out >= 2) {\n        const t = await ctx.Postgres.transaction(rows, []",
    );
    breaks(&code, "Library.borrow", "TooManyLoans");
}

#[test]
fn refusing_on_rows_nobody_confirmed_is_caught() {
    let code = plant(
        "} else if (out >= 2) {\n        const t = await ctx.Postgres.transaction(rows, ",
        "} else if (out >= 2) {\n        const t = await ctx.Postgres.transaction(new Map(), ",
    );
    breaks(&code, "Library.borrow", "TooManyLoans");
}

// The find: the book reported must be the contract's first missing one.

#[test]
fn reporting_a_book_on_rows_nobody_confirmed_is_caught() {
    let code = plant(
        "if (missing !== null) {\n        const t = await ctx.Postgres.transaction(rows, ",
        "if (missing !== null) {\n        const t = await ctx.Postgres.transaction(new Map(), ",
    );
    breaks(&code, "Library.borrow", "NotInCatalog");
}

#[test]
fn finding_a_book_that_is_in_the_catalog_is_caught() {
    let code = plant("=== null) ?? null;", "!== null) ?? null;");
    breaks(&code, "Library.borrow", "NotInCatalog");
}

#[test]
fn lending_without_looking_for_a_missing_book_is_caught() {
    let code = plant("if (missing !== null) {", "if (false) {");
    breaks(&code, "Library.borrow", "NotInCatalog");
}

#[test]
fn the_last_missing_book_is_not_read_as_the_first() {
    // `.findLast` isn't in the subset: refused at its place, not guessed
    let code = plant("books.find((b)", "books.findLast((b)");
    let Some((_, diags)) = verify_with_problems(&code) else {
        return;
    };
    assert!(diags.iter().any(|d| d.contains("findLast")), "{diags:?}");
}
