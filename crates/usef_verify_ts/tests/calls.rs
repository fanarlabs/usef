//! After a call to another module's action, the code knows what that
//! action's contract promises: its `then` lines where it gave a result,
//! and its `fails` lines either way. The same for every module.
//!
//! Each test is the booking example with one more thing in the booking's
//! contract that only holds because of a promise of `Seats.hold`. With
//! the promise, `book` is proven for every state; without it, it isn't.
//!
//! These run Z3, and are skipped when it isn't installed.

use std::path::{Path, PathBuf};
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/booking/impl/booking.ts");

/// A copy of the booking project with text replaced in its files: each
/// `(file, from, to)`, where `from` occurs exactly once.
fn project(name: &str, changes: &[(&str, &str, &str)]) -> PathBuf {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/booking");
    let dir = std::env::temp_dir().join(format!("usef-calls-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let file = path.file_name().unwrap().to_string_lossy().to_string();
        let mut text = std::fs::read_to_string(&path).unwrap();
        for (f, from, to) in changes {
            if *f == file {
                assert_eq!(text.matches(from).count(), 1, "{file}: {from}");
                text = text.replace(from, to);
            }
        }
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

fn book(dir: &Path) -> Option<Verdict> {
    let solver = usef_solver::Solver::z3(Duration::from_secs(20));
    if let Err(e) = solver.version() {
        assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
        return None;
    }
    let (project, diags) = usef_project::Project::load(dir);
    assert!(diags.iter().all(|d| !d.is_error()), "{diags:?}");
    let checked = usef_check::check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
    let (imp, diags) = usef_verify_ts::parse(FileId(0), IMPL);
    assert!(diags.is_empty(), "{diags:?}");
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
    assert!(diags.is_empty(), "{diags:?}");
    Some(reports.into_iter().next().unwrap().verdict)
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

// ---- `then`: the booking's hold is the booking's own id, which is true
// only if the venue promises that the hold's token is the key it was given

const HOLD_IS_ID: (&str, &str, &str) = (
    "booking.usef",
    "booking.hold == held.token",
    "booking.hold == id",
);

#[test]
fn a_promise_in_the_callees_then_is_known_after_the_call() {
    let dir = project(
        "then",
        &[
            HOLD_IS_ID,
            (
                "seats.usef",
                "then { after.held[seat] == key }",
                "then {\n    after.held[seat] == key\n    hold.token == key\n  }",
            ),
        ],
    );
    let Some(v) = book(&dir) else { return };
    assert!(proven_for_every_state(&v), "{v:?}");
}

#[test]
fn without_the_promise_in_the_callees_then_it_is_not_proven() {
    let dir = project("no-then", &[HOLD_IS_ID]);
    let Some(v) = book(&dir) else { return };
    match v {
        Verdict::Counterexample { broken, .. } => {
            assert!(
                broken.iter().any(|b| b.contains("booking.hold == id")),
                "{broken:?}"
            );
        }
        // which undecided check is found first depends on timing
        Verdict::Unknown { reason } => {
            assert!(reason.contains("couldn't decide"), "{reason}");
            assert!(!examples(), "expected a counterexample: {reason}");
        }
        other => panic!("expected a counterexample or an undecided check, got {other:?}"),
    }
}

// ---- `fails`: a booking's id is never its seat's id, which is true only
// because the venue refuses such a key, so a hold that was given means the
// two differ

const ID_IS_NOT_SEAT: [(&str, &str, &str); 2] = [
    (
        "booking.usef",
        "  hold : Id\n}",
        "  hold : Id\n  rule idIsNotSeat = id != seat\n}",
    ),
    (
        "booking.usef",
        "Seats.NoSuchSeat | Seats.SeatTaken",
        "Seats.NoSuchSeat | Seats.SeatTaken | Seats.KeyIsSeat",
    ),
];

const VENUE_LISTS_THE_ERROR: [(&str, &str, &str); 2] = [
    (
        "seats.usef",
        "pub error SeatTaken  { seat: SeatId }",
        "pub error SeatTaken  { seat: SeatId }\npub error KeyIsSeat  {}",
    ),
    (
        "seats.usef",
        "errors NoSuchSeat | SeatTaken",
        "errors NoSuchSeat | SeatTaken | KeyIsSeat",
    ),
];

#[test]
fn that_no_fails_line_fired_is_known_after_a_call_that_gave_a_result() {
    let mut changes = ID_IS_NOT_SEAT.to_vec();
    changes.extend(VENUE_LISTS_THE_ERROR);
    changes.push((
        "seats.usef",
        "    NoSuchSeat(seat) when seat !in before.seats",
        "    KeyIsSeat()      when key == seat\n    NoSuchSeat(seat) when seat !in before.seats",
    ));
    let dir = project("fails", &changes);
    let Some(v) = book(&dir) else { return };
    assert!(proven_for_every_state(&v), "{v:?}");
}

#[test]
fn with_a_weaker_fails_line_it_is_not_proven() {
    // the venue refuses such a key only for a seat that is held already,
    // so a hold that was given no longer means the two differ
    let mut changes = ID_IS_NOT_SEAT.to_vec();
    changes.extend(VENUE_LISTS_THE_ERROR);
    changes.push((
        "seats.usef",
        "    NoSuchSeat(seat) when seat !in before.seats",
        "    KeyIsSeat()      when key == seat && seat in before.held\n    NoSuchSeat(seat) when seat !in before.seats",
    ));
    let dir = project("no-fails", &changes);
    let Some(v) = book(&dir) else { return };
    assert!(!matches!(v, Verdict::Proven { .. }), "{v:?}");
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
