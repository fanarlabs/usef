//! The tips implementation, which calls another module's action
//! (`Payments.charge`): `give` is proven, and each planted bug is caught.
//! These run Z3, and are skipped when it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/tips/impl/tips.ts");

fn verify(code: &str) -> Option<Vec<(String, Verdict)>> {
    let (all, diags) = verify_with_problems(code, Options::default())?;
    assert!(diags.is_empty(), "{diags:?}");
    Some(all)
}

/// The verdicts, and the places the verifier couldn't read.
type Verdicts = Vec<(String, Verdict)>;

fn verify_with_problems(code: &str, opts: Options) -> Option<(Verdicts, Vec<String>)> {
    let solver = usef_solver::Solver::z3(Duration::from_secs(20));
    if let Err(e) = solver.version() {
        assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
        return None;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/tips");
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

/// The code is not proven: the verifier shows a counterexample that
/// breaks `what`, or says that `what` is the check it couldn't decide.
/// Only `op` is verified, and an undecided check isn't asked again with
/// other solver seeds (that would only take longer to say the same).
fn breaks(code: &str, op: &'static str, what: &str) {
    check(code, op, what, true);
}

/// The same for a bug whose example the solvers don't find yet (it needs
/// a fuller state, or decimals the encoding only bounds): "couldn't
/// decide" is the answer for now, and a counterexample is welcome.
fn stuck(code: &str, op: &'static str, what: &str) {
    check(code, op, what, false);
}

fn check(code: &str, op: &'static str, what: &str, example: bool) {
    let Some((all, diags)) = verify_with_problems(code, only(op)) else {
        return;
    };
    assert!(diags.is_empty(), "{diags:?}");
    // a bug can leave more than one check undecided, and the first one
    // found is named: `what` may list several, separated by `|`
    let named = |text: &str| what.split('|').any(|w| text.contains(w));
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
fn give_is_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    let v = verdict(&all, "Tips.give");
    assert!(proven_for_every_state(v), "{v:?}");
}

const SEEN: &str = "    const seen = await ctx.Postgres.get(at);\n    if (seen !== null) return $.err(Tips.AlreadyGiven(id));\n";
const CHARGE: &str = "    const charged = await ctx.Payments.charge(id, amount);\n";
const OK: &str = "    if (!charged.ok) return charged; // charge has no errors: never taken\n";

#[test]
fn charging_before_the_checks_is_caught() {
    // charged, then refused as given already: the money is taken anyway
    let code = plant(&format!("{SEEN}{CHARGE}"), &format!("{CHARGE}{SEEN}"));
    breaks(&code, "Tips.give", "is called only once the `fails` lines");
}

#[test]
fn charging_a_signed_out_user_is_caught() {
    let code = plant(
        "    if (user === null) return $.err(Tips.NotSignedIn());\n",
        "    if (user === null) { await ctx.Payments.charge(id, amount); return $.err(Tips.NotSignedIn()); }\n",
    );
    breaks(&code, "Tips.give", "is called only once");
}

#[test]
fn charging_on_every_try_is_caught() {
    let code = plant(
        &format!("{CHARGE}{OK}    const outcome = charged.value;\n    while (true) {{\n"),
        &format!("    while (true) {{\n    {CHARGE}    {OK}    const outcome = charged.value;\n"),
    );
    stuck(&code, "Tips.give", "tries again");
}

#[test]
fn charging_twice_is_caught() {
    let code = plant(
        CHARGE,
        &format!("{CHARGE}    await ctx.Payments.charge(id, amount);\n"),
    );
    breaks(&code, "Tips.give", "calls `Payments.charge` again");
}

#[test]
fn charging_under_another_key_is_caught() {
    let code = plant(
        "ctx.Payments.charge(id, amount)",
        "ctx.Payments.charge(user, amount)",
    );
    breaks(&code, "Tips.give", "has the contract's arguments");
}

#[test]
fn saving_a_declined_tip_is_caught() {
    let code = plant(
        "      if (outcome._tag === \"Declined\") return $.err(Tips.Declined(outcome.reason));\n",
        "",
    );
    stuck(&code, "Tips.give", "Declined");
}

/// Reading `reason` of a `Timeout` is never a pass. The solver may not
/// build the counterexample in time (it is a question about strings in
/// variants), so unknown is accepted here.
#[test]
fn reading_a_field_of_the_wrong_variant_is_never_proven() {
    let code = plant(
        "if (outcome._tag === \"Declined\") return $.err(Tips.Declined(outcome.reason));",
        "if (outcome._tag !== \"Charged\") return $.err(Tips.Declined(outcome.reason));",
    );
    let Some((all, _)) = verify_with_problems(&code, only("Tips.give")) else {
        return;
    };
    let v = verdict(&all, "Tips.give");
    assert!(!matches!(v, Verdict::Proven { .. }), "{v:?}");
}

#[test]
fn not_charging_is_caught() {
    let code = plant(CHARGE, "    const charged = $.ok({ _tag: \"Charged\", chargeId: \"c1\" } as Payments.Outcome);\n")
        .replace(
            "import * as Tips from \"../ts/tips.js\";",
            "import * as Tips from \"../ts/tips.js\";\nimport type * as Payments from \"../ts/payments.js\";",
        );
    let Some((all, diags)) = verify_with_problems(&code, only("Tips.give")) else {
        return;
    };
    let v = verdict(&all, "Tips.give");
    assert!(
        !diags.is_empty() || !matches!(v, Verdict::Proven { .. }),
        "{v:?}"
    );
}
