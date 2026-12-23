//! The booking implementation, which calls another module's action that
//! can fail (`Seats.hold`): its error passes through. `book` is proven, and
//! each planted bug is caught.
//! These run Z3, and are skipped when it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/booking/impl/booking.ts");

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
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/booking");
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

/// A planted bug gets a counterexample that names what breaks.
fn breaks(code: &str, op: &str, what: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, op) {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{op}: {broken:?}");
        }
        other => panic!("{op}: a planted bug must get a counterexample, got {other:?}"),
    }
}

fn proven_for_every_state(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven { bounded, unexamined, .. } if bounded.is_empty() && unexamined.is_empty())
}

#[test]
fn book_is_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    let v = verdict(&all, "Booking.book");
    assert!(proven_for_every_state(v), "{v:?}");
}

const FAILED: &str = "      return held;\n";
const LOOK: &str = "      const now = await ctx.Postgres.get(ref);\n      if (now !== null) throw new $.Defect(\"another request made a booking with the same id meanwhile\");\n";

#[test]
fn answering_with_another_error_is_caught() {
    let code = plant(FAILED, "      return $.err(Booking.AlreadyBooked(id));\n");
    breaks(&code, "Booking.book", "fails with that same error");
}

#[test]
fn rebuilding_the_error_is_caught() {
    // an error of the right kind, but not the one the venue gave
    let code = plant(FAILED, "      return $.err(Seats.SeatTaken(id));\n").replace(
        "import * as Booking from \"../ts/booking.js\";",
        "import * as Booking from \"../ts/booking.js\";\nimport * as Seats from \"../ts/seats.js\";",
    );
    breaks(&code, "Booking.book", "fails with that same error");
}

#[test]
fn succeeding_after_a_failed_hold_is_caught() {
    let code = plant(
        FAILED,
        "      const made: Booking.Booking = { id, by: user, seat, hold: id };\n      return $.ok(made);\n",
    );
    breaks(&code, "Booking.book", "instead of succeeding");
}

#[test]
fn passing_the_error_on_without_looking_again_is_caught() {
    // between the first look and the hold, another request may have made
    // this booking: then the answer is AlreadyBooked, at no single moment
    // the venue's error
    let code = plant(LOOK, "");
    breaks(
        &code,
        "Booking.book",
        "is called only once the `fails` lines",
    );
}

#[test]
fn holding_before_the_checks_is_caught() {
    let code = plant(
        "    if (user === null) return $.err(Booking.NotSignedIn());\n",
        "    if (user === null) { await ctx.Seats.hold(seat, id); return $.err(Booking.NotSignedIn()); }\n",
    );
    breaks(&code, "Booking.book", "is called only once");
}

#[test]
fn holding_under_another_key_is_caught() {
    let code = plant("ctx.Seats.hold(seat, id)", "ctx.Seats.hold(seat, user)");
    breaks(&code, "Booking.book", "has the contract's arguments");
}

#[test]
fn saving_another_hold_is_caught() {
    let code = plant("hold: hold.token }", "hold: id }");
    breaks(&code, "Booking.book", "booking.hold == held.token");
}
