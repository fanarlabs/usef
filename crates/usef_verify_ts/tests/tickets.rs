//! The tickets implementation: a seat is sold once and nobody holds more
//! than 2, also when requests overlap. Every action is proven for every
//! state. The limit is small enough for the bounded pass, so each planted
//! bug gets a counterexample, not only an unknown. These run Z3, and are
//! skipped when it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/tickets/impl/tickets.ts");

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
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/tickets");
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

/// The part of the code from `buy` saving a ticket up to `give`.
fn in_save(from: &str, to: &str) -> String {
    let start = IMPL.find("const ticket: Tickets.Ticket").unwrap();
    let end = IMPL.find("async give").unwrap();
    let save = &IMPL[start..end];
    assert_eq!(save.matches(from).count(), 1, "{from}");
    format!(
        "{}{}{}",
        &IMPL[..start],
        save.replace(from, to),
        &IMPL[end..]
    )
}

fn breaks(code: &str, op: &str, what: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, op) {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{op}: {broken:?}");
        }
        other => panic!("{op}: expected a counterexample, got {other:?}"),
    }
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

#[test]
fn every_action_is_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    for op in ["Tickets.buy", "Tickets.give", "Tickets.cancel"] {
        let v = verdict(&all, op);
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
}

#[test]
fn saving_without_confirming_the_seat_is_free_sells_it_twice() {
    let code = in_save("new Map([[ref, null]]),\n", "new Map(),\n");
    breaks(&code, "Tickets.buy", "SeatTaken");
}

#[test]
fn saving_without_confirming_the_search_lets_a_third_ticket_in() {
    let code = in_save("[{ table: s.place.name, filter: mine, found }]", "[]");
    breaks(&code, "Tickets.buy", "twoEach");
}

#[test]
fn giving_without_counting_the_other_persons_tickets_breaks_the_limit() {
    let code = plant("if (to !== me && found.size >= 2) {", "if (false) {");
    breaks(&code, "Tickets.give", "twoEach");
}

#[test]
fn cancelling_someone_elses_ticket_is_caught() {
    let code = plant(
        "      if (s.value(row).holder !== me) return $.err(Tickets.NotYours(seat));\n",
        "",
    );
    breaks(&code, "Tickets.cancel", "NotYours");
}
