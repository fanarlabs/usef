//! The shop implementation: `place`, `cancel` and the read `open` are
//! proven, and
//! each planted bug is caught. These run Z3, and are skipped when it isn't
//! installed.

use std::path::Path;
use std::time::Duration;

use usef_span::FileId;
use usef_verify::{Options, Verdict};

const IMPL: &str = include_str!("../../../tests/codegen/shop/impl/shop.ts");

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
fn cancel_and_open_are_proven_for_every_state() {
    let Some(all) = verify(IMPL) else { return };
    for op in ["Shop.cancel", "Shop.open"] {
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
    breaks(&code, "Shop.cancel", "Status.Cancelled(reason)");
}

#[test]
fn open_orders_of_everyone_are_caught() {
    let code = plant("const mine = s.where.owner(user);", "const mine = null;");
    breaks(&code, "Shop.open", "the values `open` says");
}

#[test]
fn cancelled_orders_in_open_are_caught() {
    let code = plant(
        "return s.values(rows).filter((o) => o.status._tag === \"Open\");",
        "return s.values(rows);",
    );
    breaks(&code, "Shop.open", "the values `open` says");
}

#[test]
fn a_read_without_its_check_is_caught() {
    let code = plant(
        "      const t = await ctx.Postgres.transaction(rows, [{ table: s.place.name, filter: mine, found }], new Map());\n      if (t.ok && t.value._tag === \"Committed\") return s.values(rows)",
        "      return s.values(rows)",
    );
    breaks(&code, "Shop.open", "the values `open` says");
}

#[test]
fn place_is_proven() {
    let Some(all) = verify(IMPL) else { return };
    // for every state: the count through the search and the first
    // missing price are tied to the contract's by the built-in facts
    // (`crates/usef_logic/BUILTIN.md`)
    let v = verdict(&all, "Shop.place");
    assert!(proven_for_every_state(v), "{v:?}");
}

/// A bug that only shows with 100 open orders: never proven for every
/// state. The bounded pass can't reach it either (3 entries), so the
/// answer is at most "up to 3 entries", naming the path it couldn't settle.
fn only_bounded(code: &str, path: &str) {
    let Some(all) = verify(code) else { return };
    match verdict(&all, "Shop.place") {
        Verdict::Proven {
            bounded,
            unexamined,
            ..
        } => {
            assert!(
                bounded.iter().chain(unexamined).any(|p| p.contains(path)),
                "the planted bug's path must not be proven for every state: {bounded:?} {unexamined:?}"
            );
        }
        Verdict::Counterexample { .. } | Verdict::Unknown { .. } => {}
        other => panic!("{other:?}"),
    }
}

// The built-in facts must not let a wrong count or an unconfirmed search
// through: each of these is the right code with one of the things the
// proof rests on taken away.

#[test]
fn counting_every_order_as_open_is_caught() {
    let code = plant(
        "(o) => o.status._tag === \"Open\");\n      for (const line of lines)",
        "(o) => true);\n      for (const line of lines)",
    );
    only_bounded(&code, "line 52");
}

#[test]
fn placing_without_confirming_the_search_is_caught() {
    let code = plant(
        "[{ table: orders.place.name, filter: mine, found }], new Map([[ref",
        "[], new Map([[ref",
    );
    only_bounded(&code, "line 58");
}

#[test]
fn refusing_on_rows_nobody_confirmed_is_caught() {
    let code = plant(
        "} else if (open >= 100) {\n        const t = await ctx.Postgres.transaction(rows, ",
        "} else if (open >= 100) {\n        const t = await ctx.Postgres.transaction(new Map(), ",
    );
    only_bounded(&code, "line 52");
}

#[test]
fn finding_a_line_that_has_its_price_is_caught() {
    let code = plant("=== null) ?? null;", "!== null) ?? null;");
    breaks(&code, "Shop.place", "UnknownSku");
}

#[test]
fn placing_without_checking_prices_is_caught() {
    let code = plant(
        "    if (missing !== null) {",
        "    if (false && missing !== null) {",
    );
    breaks(&code, "Shop.place", "UnknownSku");
}

#[test]
fn too_many_open_too_soon_is_caught() {
    let code = plant("} else if (open >= 100) {", "} else if (open >= 1) {");
    breaks(&code, "Shop.place", "TooManyOpen");
}

#[test]
fn placing_for_someone_else_is_caught() {
    let code = plant("owner: user, lines", "owner: \"someone\" as $.Id, lines");
    breaks(&code, "Shop.place", "order.owner == user");
}

#[test]
fn placing_a_cancelled_order_is_caught() {
    let code = plant(
        "lines, tags, status: { _tag: \"Open\" }",
        "lines, tags, status: { _tag: \"Cancelled\", reason: \"x\" as Shop.Label }",
    );
    breaks(&code, "Shop.place", "order.status == Status.Open");
}

#[test]
fn reporting_an_unknown_sku_without_a_check_is_caught() {
    let code = plant(
        "        const t = await ctx.Postgres.transaction(rows, [{ table: orders.place.name, filter: mine, found }], new Map());\n        if (t.ok && t.value._tag === \"Committed\") return $.err(Shop.UnknownSku(missing.sku));",
        "        return $.err(Shop.UnknownSku(missing.sku));",
    );
    breaks(&code, "Shop.place", "UnknownSku");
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
    let Some(all) = verify(&code) else { return };
    assert!(matches!(
        verdict(&all, "Shop.place"),
        Verdict::NotVerified { .. }
    ));
}

/// A JavaScript Map finds an object key by identity, so `rows.get` with a
/// ref built again finds nothing: the verifier refuses it and asks for
/// `$.get`, which finds by value. (The node tests caught this one.)
#[test]
fn a_map_lookup_by_identity_is_refused() {
    let code = plant(
        "$.get(rows, prices.ref(l.sku))",
        "rows.get(prices.ref(l.sku))",
    );
    let Some((all, problems)) = verify_with_problems(&code) else {
        return;
    };
    assert!(
        problems.iter().any(|p| p.contains("$.get(rows, ref)")),
        "{problems:?}"
    );
    let v = all.iter().find(|(n, _)| n == "Shop.place").map(|(_, v)| v);
    assert!(!matches!(v, Some(Verdict::Proven { .. })), "{v:?}");
}
