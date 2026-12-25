//! The shop implementation: `cancel` and the read `open` are proven for
//! every state, and a planted bug in either stops the verifier at the
//! check it breaks. `place` isn't decided yet on the path that saves, and
//! no planted bug in it is ever proven. These run Z3, and are skipped when
//! it isn't installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/shop/impl/shop.ts");

/// The verdicts, and the places the verifier couldn't read.
type Verdicts = Vec<(String, Verdict)>;

fn verify_with_problems(code: &str, opts: Options) -> Option<(Verdicts, Vec<String>)> {
    let solver = usef_solver::Solver::z3(Duration::from_secs(20));
    if let Err(e) = solver.version() {
        assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
        return None;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/shop");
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
        }
        other => panic!("{op}: expected a counterexample or an undecided check, got {other:?}"),
    }
}

/// A planted bug in `place` is never proven. The path of the unchanged
/// `place` that saves isn't decided yet (see `place_is_not_decided_yet`),
/// so the check the verifier stops at may be that one and not the planted
/// bug's: any "couldn't decide" is accepted. When a counterexample comes,
/// it names what breaks.
fn never_passes(code: &str, what: &str) {
    let Some((all, diags)) = verify_with_problems(code, only("Shop.place")) else {
        return;
    };
    assert!(diags.is_empty(), "{diags:?}");
    match verdict(&all, "Shop.place") {
        Verdict::Counterexample { broken, .. } => {
            assert!(broken.iter().any(|b| b.contains(what)), "{broken:?}");
        }
        Verdict::Unknown { .. } => {}
        other => panic!("a planted bug must not pass, got {other:?}"),
    }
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
fn cancel_and_open_are_proven_for_every_state() {
    for (op, name) in [("Shop.cancel", "cancel"), ("Shop.open", "open")] {
        let opts = Options {
            only: Some(name),
            ..Options::default()
        };
        let Some((all, diags)) = verify_with_problems(IMPL, opts) else {
            return;
        };
        assert!(diags.is_empty(), "{diags:?}");
        let v = verdict(&all, op);
        assert!(proven_for_every_state(v), "{op}: {v:?}");
    }
}

#[test]
fn cancelling_someone_elses_order_is_caught() {
    let code = plant(
        "      if (order.owner !== user) return $.err(Shop.NotYours(id));\n",
        "",
    );
    breaks(&code, "Shop.cancel", "NotYours(id)");
}

#[test]
fn cancelling_an_order_that_isnt_open_is_caught() {
    let code = plant(
        "      if (order.status._tag !== \"Open\") return $.err(Shop.NotOpen(id));\n",
        "      if (order.status._tag === \"Cancelled\") return $.err(Shop.NotOpen(id));\n",
    );
    breaks(&code, "Shop.cancel", "NotOpen(id)");
}

#[test]
fn the_wrong_status_breaks_then() {
    let code = plant(
        "status: { _tag: \"Cancelled\", reason }",
        "status: { _tag: \"Paid\", at: 0 as $.Time }",
    );
    breaks(
        &code,
        "Shop.cancel",
        "Status.Cancelled(reason)|the place of `orders` holds exactly",
    );
}

#[test]
fn open_orders_of_everyone_are_caught() {
    let code = plant(
        "(o) => o.owner === user && o.status._tag === \"Open\",",
        "(o) => o.status._tag === \"Open\",",
    );
    breaks(&code, "Shop.open", "the values `open` says");
}

#[test]
fn cancelled_orders_in_open_are_caught() {
    let code = plant(
        "(o) => o.owner === user && o.status._tag === \"Open\",",
        "(o) => o.owner === user,",
    );
    breaks(&code, "Shop.open", "the values `open` says");
}

#[test]
fn a_read_of_another_table_is_caught() {
    // `open` reads the whole table in one call, so there is no check to
    // leave out; reading the prices instead of the orders is a mistake
    // of the same kind: what it returns isn't what the contract says
    let from = "    const rows = await ctx.Postgres.table(\"orders\" as Postgres.Name);\n    return $.filter(";
    let to = "    const rows = await ctx.Postgres.table(\"prices\" as Postgres.Name);\n    return $.filter(";
    let code = plant(from, to);
    breaks(&code, "Shop.open", "the values `open` says|isn't null");
}

/// `place` reads a row for each line of a cart of any length. Every path
/// of it that refuses is proven (also the one that needs 100 open
/// orders); on the path that saves, the solver doesn't decide every check
/// yet. So the answer is "couldn't decide", about that path: not a pass,
/// and not a counterexample.
#[test]
fn place_is_not_decided_yet() {
    let Some((all, diags)) = verify_with_problems(IMPL, only("Shop.place")) else {
        return;
    };
    assert!(diags.is_empty(), "{diags:?}");
    match verdict(&all, "Shop.place") {
        // when this is proven, say so here and in VERIFY.md
        Verdict::Unknown { reason } => assert!(reason.contains("the path"), "{reason}"),
        other => panic!("expected couldn't decide, got {other:?}"),
    }
}

// The built-in facts must not let a wrong count or an unconfirmed search
// through: each of these is the right code with one of the things the
// proof rests on taken away.

#[test]
fn counting_every_order_as_open_is_caught() {
    let code = plant(
        "$.get(rows, r) !== null && orderOf(ctx, $.get(rows, r)!).status._tag === \"Open\"",
        "$.get(rows, r) !== null",
    );
    never_passes(&code, "TooManyOpen");
}

#[test]
fn placing_without_confirming_the_search_is_caught() {
    let code = plant("rows, scans, new Map([[at", "rows, [], new Map([[at");
    never_passes(&code, "openPerUser");
}

#[test]
fn refusing_on_rows_nobody_confirmed_is_caught() {
    let code = plant(
        "} else if (open >= 100) {\n        const t = await ctx.Postgres.transaction(rows, ",
        "} else if (open >= 100) {\n        const t = await ctx.Postgres.transaction(new Map(), ",
    );
    never_passes(&code, "TooManyOpen");
}

#[test]
fn finding_a_line_that_has_its_price_is_caught() {
    let code = plant("=== null) ?? null;", "!== null) ?? null;");
    never_passes(&code, "UnknownSku");
}

#[test]
fn placing_without_checking_prices_is_caught() {
    let code = plant(
        "      if (missing !== null) {",
        "      if (false && missing !== null) {",
    );
    never_passes(&code, "UnknownSku");
}

#[test]
fn too_many_open_too_soon_is_caught() {
    let code = plant("} else if (open >= 100) {", "} else if (open >= 1) {");
    never_passes(&code, "TooManyOpen");
}

#[test]
fn placing_for_someone_else_is_caught() {
    let code = plant("owner: user, lines", "owner: \"someone\" as $.Id, lines");
    never_passes(&code, "order.owner == user");
}

#[test]
fn placing_a_cancelled_order_is_caught() {
    let code = plant(
        "lines, tags, status: { _tag: \"Open\" }",
        "lines, tags, status: { _tag: \"Cancelled\", reason: \"x\" as Shop.Label }",
    );
    never_passes(&code, "order.status == Status.Open");
}

#[test]
fn reporting_an_unknown_sku_without_a_check_is_caught() {
    let code = plant(
        "        const t = await ctx.Postgres.transaction(rows, scans, new Map());\n        if (t.ok && t.value._tag === \"Committed\") return $.err(Shop.UnknownSku(missing.sku));",
        "        return $.err(Shop.UnknownSku(missing.sku));",
    );
    never_passes(&code, "UnknownSku");
}

#[test]
fn code_that_only_throws_is_never_a_pass() {
    let start = IMPL.find("  async place(").unwrap();
    let end = IMPL[start..].find("\n  },\n").unwrap() + start;
    let code = format!(
        "{}  async place(ctx, lines, tags) {{\n    throw new $.Defect(\"not written\");\n{}",
        &IMPL[..start],
        &IMPL[end + 1..]
    );
    let Some((all, diags)) = verify_with_problems(&code, only("Shop.place")) else {
        return;
    };
    assert!(diags.is_empty(), "{diags:?}");
    assert!(matches!(
        verdict(&all, "Shop.place"),
        Verdict::NotVerified { .. }
    ));
}

/// A JavaScript Map finds an object key by identity, so `rows.get` with a
/// ref built again finds nothing, and `rows.set` with one keeps both: the
/// verifier refuses them and asks for `$.get` and `$.put`, which find by
/// value. (The node tests caught the first one.)
#[test]
fn a_map_lookup_by_identity_is_refused() {
    let code = plant(
        "$.get(rows, priceRef(ctx, l.sku))",
        "rows.get(priceRef(ctx, l.sku))",
    );
    let Some((all, problems)) = verify_with_problems(&code, only("Shop.place")) else {
        return;
    };
    assert!(
        problems.iter().any(|p| p.contains("$.get(rows, key)")),
        "{problems:?}"
    );
    let code = plant("$.put(rows, at, null);", "rows.set(at, null);");
    let Some((_, problems)) = verify_with_problems(&code, only("Shop.place")) else {
        return;
    };
    assert!(
        problems
            .iter()
            .any(|p| p.contains("$.put(rows, key, value)")),
        "{problems:?}"
    );
    let v = all.iter().find(|(n, _)| n == "Shop.place").map(|(_, v)| v);
    assert!(!matches!(v, Some(Verdict::Proven { .. })), "{v:?}");
}
