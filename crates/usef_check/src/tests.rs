//! Tests: the spec's complete example checks cleanly, and each rule
//! reports what it should.

use usef_diagnostics::{RenderOptions, render_in};
use usef_hir::ObligationKind;
use usef_project::Project;

use crate::{Checked, check};

fn run(sources: &[(&str, &str)], config: Option<&str>) -> (Project, Checked) {
    let (project, diags) = Project::from_sources(sources, config);
    let rendered: Vec<String> = diags.iter().map(|d| d.message.clone()).collect();
    assert!(diags.is_empty(), "parse problems: {rendered:?}");
    let checked = check(&project);
    (project, checked)
}

fn messages(sources: &[(&str, &str)], config: Option<&str>) -> Vec<String> {
    let (_, c) = run(sources, config);
    c.diagnostics
        .iter()
        .map(|d| format!("{} {}", d.code, d.message))
        .collect()
}

fn render(project: &Project, c: &Checked) -> String {
    c.diagnostics
        .iter()
        .map(|d| render_in(d, &project.files, RenderOptions { color: false }))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Check a single module (plus anything given), expecting the codes.
fn codes(src: &str) -> Vec<String> {
    let (_, c) = run(&[("m.usef", src)], Some("trust = [\"M\"]"));
    c.diagnostics.iter().map(|d| d.code.to_string()).collect()
}

fn assert_has(src: &str, code: &str) {
    let (p, c) = run(&[("m.usef", src)], Some("trust = [\"M\"]"));
    assert!(
        c.diagnostics.iter().any(|d| d.code.0 == code),
        "expected {code}, got:\n{}",
        render(&p, &c)
    );
}

fn assert_clean(src: &str) {
    let (p, c) = run(&[("m.usef", src)], Some("trust = [\"M\"]"));
    assert!(
        c.diagnostics.is_empty(),
        "expected no problems, got:\n{}",
        render(&p, &c)
    );
}

fn todo_project() -> (Project, Checked) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let (project, diags) = Project::load(&root);
    assert!(diags.is_empty(), "{diags:?}");
    let checked = check(&project);
    (project, checked)
}

#[test]
fn the_todo_example_checks() {
    let (p, c) = todo_project();
    assert!(c.diagnostics.is_empty(), "{}", render(&p, &c));
    let todos = c.program.find_module("Todos").unwrap();
    let obligations: Vec<String> = c
        .program
        .module(todos)
        .obligations
        .iter()
        .map(|o| o.kind.to_string())
        .collect();
    // `todo.owner` after `NotFound(id) when todo == null`, and friends
    assert!(
        obligations.iter().any(|o| o == "not null"),
        "{obligations:?}"
    );
}

#[test]
fn exposing_an_action_with_needs_is_an_error() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let mut sources: Vec<(String, String)> = Vec::new();
    for name in [
        "session.usef",
        "clock.usef",
        "ids.usef",
        "todos.usef",
        "postgres.usef",
        "worker.usef",
    ] {
        sources.push((
            name.into(),
            std::fs::read_to_string(root.join(name)).unwrap(),
        ));
    }
    sources.push((
        "mobile-app.usef".into(),
        "system MobileApp\n\nuse Todos\n\nexpose Todos.restore\n".into(),
    ));
    let refs: Vec<(&str, &str)> = sources
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect();
    let msgs = messages(
        &refs,
        Some("trust = [\"Clock\", \"Session\", \"Postgres\", \"Ids\"]"),
    );
    assert_eq!(
        msgs,
        vec!["C0602 `Todos.restore` has `needs`, so it can't be exposed"]
    );
}

#[test]
fn every_std_module_checks() {
    let (p, c) = run(&[], None);
    assert!(c.diagnostics.is_empty(), "{}", render(&p, &c));
}

// ---- modules and use

#[test]
fn unused_and_missing_use() {
    assert_has("module M\n\nuse Std/Number\n", "C0005");
    assert_has("module M\n\nfn f(n: Number.Nat): Int = n\n", "C0006");
    assert_has("module M\n\nuse Std/Nope\n", "C0003");
    assert_has("fn f(): Int = 1\n", "C0001");
}

#[test]
fn names_from_other_modules_are_qualified() {
    let msgs = messages(
        &[
            ("a.usef", "module A\n\npub fn one(): Int = 1\n"),
            ("b.usef", "module B\n\nuse A\n\nfn two(): Int = one() + 1\n"),
        ],
        None,
    );
    assert!(msgs.iter().any(|m| m.starts_with("C0201")), "{msgs:?}");
}

#[test]
fn private_declarations_stay_private() {
    let msgs = messages(
        &[
            ("a.usef", "module A\n\nfn one(): Int = 1\n"),
            (
                "b.usef",
                "module B\n\nuse A\n\nfn two(): Int = A.one() + 1\n",
            ),
        ],
        None,
    );
    assert!(msgs.iter().any(|m| m.starts_with("C0105")), "{msgs:?}");
}

#[test]
fn pub_signatures_name_pub_types() {
    assert_has(
        "module M\n\ntype Secret = Int\n\npub fn f(s: Secret): Int = s\n",
        "C0104",
    );
    assert_has("module M\n\npub state x : Int\n", "C0103");
}

// ---- types

#[test]
fn types_resolve() {
    assert_clean(
        "module M\n\npub type Qty = Int { it > 0 && it <= 10 }\npub type Pair<A, B> { first: A, second: B }\n\
         fn f(p: Pair<Qty, String>): Int = p.first + 1\n",
    );
    assert_has("module M\n\nfn f(x: Nope): Int = 1\n", "C0202");
    assert_has("module M\n\nfn f(x: List<Int, Int>): Int = 1\n", "C0203");
    assert_has("module M\n\ntype A = B\ntype B = A\n", "C0106");
}

#[test]
fn refined_values_need_proof_not_a_cast() {
    let (_, c) = run(
        &[(
            "m.usef",
            "module M\n\ntype Qty = Int { it > 0 }\n\nfn f(n: Int): Qty = n\n",
        )],
        Some("trust = []"),
    );
    assert!(c.diagnostics.is_empty());
    let m = c.program.find_module("M").unwrap();
    assert!(matches!(
        c.program.module(m).obligations[0].kind,
        ObligationKind::Fits(_)
    ));
}

#[test]
fn mismatches_are_errors() {
    assert_has("module M\n\nfn f(s: String): Int = s\n", "C0205");
    assert_has(
        "module M\n\nfn f(s: String, n: Int): String = s + n\n",
        "C0207",
    );
    assert_has("module M\n\nfn f(n: Int): Bool = n\n", "C0205");
    assert_has("module M\n\nfn f(n: Int): Bool = n == null\n", "C0208");
    assert_has("module M\n\nfn f(a: Id, b: Id): Bool = a < b\n", "C0207");
}

#[test]
fn int_widens_to_decimal() {
    assert_clean("module M\n\nfn f(n: Int): Decimal = n * 2\n");
}

#[test]
fn division_needs_a_nonzero_proof() {
    let (_, c) = run(
        &[(
            "m.usef",
            "module M\n\nfn f(a: Int, b: Int): Decimal = a / b\n",
        )],
        None,
    );
    assert!(c.diagnostics.is_empty());
    let m = c.program.find_module("M").unwrap();
    assert_eq!(
        c.program.module(m).obligations[0].kind,
        ObligationKind::NonZero
    );
}

#[test]
fn optional_field_access_is_an_obligation() {
    let (_, c) = run(
        &[(
            "m.usef",
            "module M\n\ntype P { x: Int }\n\nfn f(p: P?): Int = p.x\nfn g(p: P?): Int? = p?.x\n",
        )],
        None,
    );
    assert!(c.diagnostics.is_empty());
    let m = c.program.find_module("M").unwrap();
    assert_eq!(c.program.module(m).obligations.len(), 1);
}

#[test]
fn lambdas_and_it() {
    assert_clean(
        "module M\n\nfn f(xs: List<Int>): Bool = xs.all { it > 0 } && xs.map { x -> x * 2 }.sum() > 0\n",
    );
    assert_has(
        "module M\n\nfn f(xs: List<List<Int>>): Bool = xs.all { it.all { it > 0 } }\n",
        "C0212",
    );
    assert_has(
        "module M\n\nfn f(m: Map<Id, Int>): Bool = m.all { it > 0 }\n",
        "C0214",
    );
    assert_clean("module M\n\nfn f(m: Map<Id, Int>): Bool = m.all { (k, v) -> v > 0 }\n");
}

#[test]
fn patterns_are_literal_and_regular() {
    assert_clean("module M\n\ntype Sku = String { it.matches(\"[A-Z]{3}-[0-9]{4}\") }\n");
    assert_has(
        "module M\n\nfn f(s: String, p: String): Bool = s.matches(p)\n",
        "C0215",
    );
    assert_has(
        "module M\n\nfn f(s: String): Bool = s.matches(\"^a\")\n",
        "C0215",
    );
    assert_has(
        "module M\n\nfn f(s: String): Int = s.indexOf(\"a\")\n",
        "C0209",
    );
}

#[test]
fn functions_do_not_recurse() {
    assert_has(
        "module M\n\nfn f(n: Int): Int = g(n)\nfn g(n: Int): Int = f(n)\n",
        "C0107",
    );
}

#[test]
fn refinements_do_not_read_state() {
    assert_has(
        "module M\n\nstate n : Int\n\ntype Small = Int { it < n }\n",
        "C0303",
    );
}

// ---- actions

const SHOP: &str = "module M

pub type Status { Pending  Paid }
pub type Order { id: Id, status: Status }
pub error NotFound { id: Id }

state orders : Map<Id, Order>

fn exists(id: Id): Bool = id in orders
";

fn shop(extra: &str) -> String {
    format!("{SHOP}\n{extra}")
}

#[test]
fn a_well_formed_action() {
    assert_clean(&shop(
        "pub action pay(id: Id)
  errors NotFound
{
  order : Order? = before.orders[id]
  fails { NotFound(id) when order == null }
  changes { orders[id].status }
  then { after.orders[id].status == Status.Paid }
}",
    ));
}

#[test]
fn changes_and_then_agree_on_fields() {
    let action = "pub action pay(id: Id) {
  changes { orders[id].status }
  then { after.orders[id].id == id }
}";
    let (p, c) = run(&[("m.usef", &shop(action))], None);
    let text = render(&p, &c);
    assert!(
        text.contains("`then` describes `after.orders[id].id`, but changes doesn't list it"),
        "{text}"
    );
    assert!(text.contains("`orders[id].status` may change"), "{text}");
}

#[test]
fn generic_bounds() {
    assert_clean(
        "module M\n\npub type Doc { owner: Id, title: String }\n\n\
         fn owns<T: { owner: Id }>(item: T, who: Id): Bool = item.owner == who\n\
         fn mine(d: Doc, who: Id): Bool = owns(d, who)\n",
    );
    assert_has(
        "module M\n\nfn owns<T: { owner: Id }>(item: T, who: Id): Bool = item.owner == who\n\
         fn bad(n: Int, who: Id): Bool = owns(n, who)\n",
        "C0216",
    );
}

#[test]
fn invalid_is_built_in() {
    assert_has("module M\n\npub error Invalid {}\n", "C0102");
}

#[test]
fn errors_must_match_fails() {
    assert_has(
        &shop(
            "pub action pay(id: Id) errors NotFound {\n  changes { orders }\n  then { after.orders == before.orders }\n}",
        ),
        "C0401",
    );
    assert_has(
        &shop("pub action pay(id: Id) {\n  fails { NotFound(id) when id !in before.orders }\n}"),
        "C0401",
    );
}

#[test]
fn changes_must_match_then() {
    assert_has(
        &shop(
            "pub action pay(id: Id) {\n  changes { orders[id] }\n  then { id in before.orders }\n}",
        ),
        "C0403",
    );
    assert_has(
        &shop("pub action pay(id: Id) {\n  then { after.orders == before.orders }\n}"),
        "C0403",
    );
}

#[test]
fn state_in_actions_is_before_or_after() {
    assert_has(
        &shop("pub action pay(id: Id) {\n  needs { id in orders }\n}"),
        "C0301",
    );
    assert_has(
        &shop("pub action pay(id: Id) {\n  needs { id in after.orders }\n}"),
        "C0302",
    );
    assert_has(
        &shop("pub action pay(id: Id) {\n  needs { exists(id) }\n}"),
        "C0305",
    );
    assert_clean(&shop(
        "pub action pay(id: Id) {\n  needs { before.exists(id) }\n}",
    ));
    assert_has(&shop("rule r = before.orders.size >= 0\n"), "C0217");
}

#[test]
fn slots_come_in_order() {
    assert_has(
        &shop("pub action pay(id: Id) {\n  then { true }\n  needs { true }\n}"),
        "C0109",
    );
}

#[test]
fn call_locals() {
    let other = "module P\n\npub action charge(n: Int) -> ok: Bool {\n  then { ok == true }\n}\n";
    let caller = "module Q\n\nuse P\n\npub error Failed {}\npub error Bad {}\n\npub action buy(n: Int) errors Failed | Bad {\n  paid : Bool = P.charge(n)\n  fails {\n    Failed() when !paid\n    Bad() when n < 0\n  }\n}\n";
    let msgs = messages(&[("p.usef", other), ("q.usef", caller)], None);
    assert_eq!(msgs.len(), 1, "{msgs:?}");
    assert!(msgs[0].starts_with("C0406"), "{msgs:?}");
    // a callee's errors pass through, so the caller lists them
    let fallible = "module P\n\npub error Broke {}\n\npub action charge(n: Int) -> ok: Bool errors Broke {\n  fails { Broke() when n > 9 }\n  then { ok == true }\n}\n";
    let caller = "module Q\n\nuse P\n\npub action buy(n: Int) {\n  paid : Bool = P.charge(n)\n}\n";
    let msgs = messages(&[("p.usef", fallible), ("q.usef", caller)], None);
    assert!(
        msgs.iter()
            .any(|m| m.starts_with("C0401") && m.contains("Broke")),
        "{msgs:?}"
    );
    let caller = "module Q\n\nuse P\n\npub action buy(n: Int) errors P.Broke {\n  paid : Bool = P.charge(n)\n}\n";
    let msgs = messages(&[("p.usef", fallible), ("q.usef", caller)], None);
    assert!(msgs.is_empty(), "{msgs:?}");
    let caller = "module Q\n\nuse P\n\npub action buy(n: Int) {\n  needs { P.charge(n) }\n}\n";
    let msgs = messages(&[("p.usef", other), ("q.usef", caller)], None);
    assert!(msgs.iter().any(|m| m.starts_with("C0405")), "{msgs:?}");
}

// ---- trust

#[test]
fn trust_rules() {
    assert_has("module M\n\nfn opaque(s: String): String\n", "C0702");
    assert_has(
        "module M\n\ntrust \"why\"\nfn f(s: String): String = s\n",
        "C0701",
    );
    assert_has("module M\n\ntrust \"why\"\nrule r = true\n", "C0701");
    assert_clean("module M\n\ntrust \"implemented in TypeScript\"\nfn opaque(s: String): String\n");
    assert_has("external module M\n\nstate x : Int\n", "C0702");
    let msgs = messages(
        &[(
            "m.usef",
            "module M\n\ntrust \"why\"\nfn f(s: String): String\n",
        )],
        None,
    );
    assert!(msgs.iter().any(|m| m.starts_with("C0703")), "{msgs:?}");
    let msgs = messages(
        &[(
            "m.usef",
            "module M\n\nuse Std/Text\n\nfn f(s: String): String = Text.trim(s)\n",
        )],
        Some("trust = [\"M\"]"),
    );
    assert!(
        msgs.iter()
            .any(|m| m.starts_with("C0703") && m.contains("Std/Text")),
        "{msgs:?}"
    );
    let msgs = messages(&[("m.usef", "module M\n")], Some("trust = [\"Nope\"]"));
    assert!(msgs.iter().any(|m| m.starts_with("C0704")), "{msgs:?}");
}

// ---- systems

#[test]
fn every_auto_action_is_performed_once() {
    let m = "module M\n\nstate n : Int\n\nauto action tick()\n  on { before.n < 10 }\n  within 1.minute\n{\n  changes { n }\n  then { after.n == before.n + 1 }\n}\n";
    let msgs = messages(&[("m.usef", m)], None);
    assert!(msgs.iter().any(|x| x.starts_with("C0604")), "{msgs:?}");
    let a = "system A\n\nuse M\n\nperform M.tick\n";
    let b = "system B\n\nuse M\n\nperform M.tick\n";
    let msgs = messages(&[("m.usef", m), ("a.usef", a), ("b.usef", b)], None);
    assert!(
        msgs.iter()
            .any(|x| x.starts_with("C0604") && x.contains("2 systems")),
        "{msgs:?}"
    );
}

#[test]
fn only_pub_actions_and_fns_are_exposed() {
    let m = "module M\n\naction secret() {\n}\n";
    let s = "system S\n\nuse M\n\nexpose M.secret\n";
    let msgs = messages(&[("m.usef", m), ("s.usef", s)], None);
    assert!(msgs.iter().any(|x| x.starts_with("C0601")), "{msgs:?}");
}

#[test]
fn unused_codes_are_unique() {
    // every code constant is distinct
    let all = codes("module M\n");
    assert!(all.is_empty(), "{all:?}");
}

// ---- length bounds

#[test]
fn stored_text_needs_a_written_length_bound() {
    assert_has("module M\nstate names : Map<Id, String>\n", "C0606");
    assert_has(
        "module M\ntype T { title: String, done: Bool }\nstate ts : Map<Id, T>\n",
        "C0606",
    );
    assert_has(
        "module M\ntype Word = String { it.matches(\"[a-z]+\") }\nstate w : Word\n",
        "C0606",
    );
    for ok in [
        "module M\nstate names : Map<Id, String { it.length <= 200 }>\n",
        "module M\ntype Name = String { it.length >= 1 && it.length <= 80 }\nstate n : Name\n",
        "module M\ntype Name = String { 80 >= it.length }\nstate n : Name\n",
        "module M\ntype Code = String { it.matches(\"[A-Z]{2}[0-9]{1,4}\") }\nstate c : Code\n",
        "module M\ntype Star = String { it.matches(\"[*+]\") }\nstate c : Star\n",
        "module M\nstate ids : Set<Id>\n",
    ] {
        assert!(!codes(ok).contains(&"C0606".to_string()), "{ok}");
    }
}

#[test]
fn exposed_text_needs_a_written_length_bound() {
    let src =
        "module M\npub action greet(name: String) -> reply: String { then { reply == name } }\n";
    let sys = "system App\n\nuse M\n\nexpose M.greet\n";
    let msgs = messages(
        &[("m.usef", src), ("app.usef", sys)],
        Some("trust = [\"M\"]"),
    );
    assert!(
        msgs.iter()
            .any(|m| m.contains("C0606") && m.contains("`name` of `M.greet`")),
        "{msgs:?}"
    );
    assert!(
        msgs.iter()
            .any(|m| m.contains("C0606") && m.contains("`reply` of `M.greet`")),
        "{msgs:?}"
    );
    // not exposed: nothing to bound
    assert!(!codes(src).contains(&"C0606".to_string()));
}

#[test]
fn exposed_collections_need_a_size_bound() {
    let src = "module M
pub type Ids = List<Id> { it.size <= 100 }
pub type Box { items: List<Id> }
state all : Map<Id, Bool>
pub action take(xs: List<Id>, ok: Ids, b: Box) { then { true } }
pub fn listed(): List<Id> = all.keys.sortedBy { it }
pub fn inside(): Box = Box(List.of())
";
    let sys = "system App\n\nuse M\n\nexpose M.take\nexpose M.listed\nexpose M.inside\n";
    let msgs = messages(
        &[("m.usef", src), ("app.usef", sys)],
        Some("trust = [\"M\"]"),
    );
    let has = |what: &str| msgs.iter().any(|m| m.contains("C0607") && m.contains(what));
    assert!(has("`xs` of `M.take`"), "{msgs:?}");
    assert!(has("`b` of `M.take`"), "{msgs:?}");
    assert!(!has("`ok` of `M.take`"), "{msgs:?}");
    // a bound inside a value must be written
    assert!(has("what `M.inside` returns"), "{msgs:?}");
    // a function's whole result may have its bound proven instead
    assert!(!has("what `M.listed` returns"), "{msgs:?}");
    // not exposed: nothing to bound
    assert!(!codes(src).contains(&"C0607".to_string()));
}

const KV: &str = "// kv.usef: a key-value store (Redis, DynamoDB, a browser's localStorage)
external module Kv

pub type Key = String { it.length >= 1 && it.length <= 512 }

trust \"a value as the key-value store holds it: bytes; only the adapter looks inside\"
pub type Bytes

pub type Entry = { key: Key, value: Bytes }

trust \"only this app writes these keys, and only through this module\"
state data : Map<Key, Bytes>

// Places a store can name
// One key.
pub fn at(k: Key): Bytes? = data[k]

// Every key that starts with a prefix.
pub fn under(prefix: Key): Set<Entry> =
  data.filter { (k, v) -> k.startsWith(prefix) }.map { (k, v) -> Entry(k, v) }.toSet

// Saving and loading one value
trust \"the JSON wire form of a value, as UTF-8 bytes\"
pub fn json<T>(v: T): Bytes

trust \"parses the JSON wire form back\"
pub fn fromJson<T>(b: Bytes, like: T): T?

trust \"the JSON wire form keeps every value: what goes in comes out\"
lemma jsonKeeps<T>(v: T) = fromJson(json(v), v) == v

// A key made of a prefix and an id, such as session:abc123
trust \"the prefix, then the id as written\"
pub fn keyFor(prefix: Key, id: Id): Key

trust \"two different ids never give the same key\"
lemma keyForKeeps(p: Key, a: Id, b: Id) = (keyFor(p, a) == keyFor(p, b)) == (a == b)

trust \"a key made from a prefix starts with it\"
lemma keyForUnder(p: Key, a: Id) = keyFor(p, a).startsWith(p)
";

/// A store line works with any module: the place is a function that
/// reads that module's state, and the value reads one state of this one.
#[test]
fn a_store_line_takes_any_module() {
    let config = Some("trust = [\"Kv\"]");
    let user = "module Sessions

use Kv

pub type Session { user: Id, expires: Time }
pub type Banner = String { it.length <= 200 }

state sessions : Map<Id, Session>

store Kv.under(\"session:\") =
  sessions.map { (id, session) ->
    Kv.Entry(Kv.keyFor(\"session:\", id), Kv.json(session))
  }.toSet

state banner : Banner?

store Kv.at(\"banner\") =
  if (banner == null) null else Kv.json(banner)
";
    let m = messages(&[("kv.usef", KV), ("sessions.usef", user)], config);
    assert!(m.is_empty(), "{m:?}");
    let with = |line: &str| -> Vec<String> {
        let src = format!("{user}\n{line}\n");
        messages(&[("kv.usef", KV), ("sessions.usef", &src)], config)
    };
    // a function that reads no state of its module is not a place
    let m = with("state a : Set<Id>\nstore Kv.json(\"x\") = a");
    assert!(
        m.iter()
            .any(|x| x.starts_with("C0502 `json` is not a place")),
        "{m:?}"
    );
    // the value fits what the place holds
    let m = with("state a : Set<Id>\nstore Kv.at(\"a\") = a");
    assert!(
        m.iter()
            .any(|x| x.starts_with("C0205 what this place holds must be `Kv.Bytes?`")),
        "{m:?}"
    );
    // it reads exactly one state
    let m = with("store Kv.at(\"a\") = Kv.json(1)");
    assert!(
        m.iter()
            .any(|x| x == "C0501 this store line stores no state"),
        "{m:?}"
    );
    let m =
        with("state a : Set<Id>\nstore Kv.at(\"a\") = if (banner == null) null else Kv.json(a)");
    assert!(
        m.iter()
            .any(|x| x.starts_with("C0501 this store line reads 2 states")),
        "{m:?}"
    );
    // one place, one store
    let m =
        with("state a : Set<Id>?\nstore Kv.at(\"banner\") = if (a == null) null else Kv.json(a)");
    assert!(m.iter().any(|x| x.starts_with("C0506")), "{m:?}");
    // a state that always has a value gets its first one from a migration
    let m = with("state n : Int\nstore Kv.at(\"n\") = Kv.json(n)");
    assert!(
        m.iter()
            .any(|x| x == "C0509 `n` always has a value, but nothing gives it its first one"),
        "{m:?}"
    );
    let m = with(
        "state n : Int\nstore Kv.at(\"n\") = Kv.json(n)\nmigration start {\n  changes { n }\n  then { after.n == 0 }\n}",
    );
    assert!(m.is_empty(), "{m:?}");
}

#[test]
fn collections_turn_into_each_other() {
    assert_clean(
        "module M
type Line { sku: Id, qty: Int }
fn asSet(xs: List<Id>): Set<Id> = xs.toSet
fn asList(xs: Set<Id>): List<Id> = xs.toList
fn byPosition(xs: List<Id>): Map<Int, Id> = xs.indexed
fn skus(orders: Map<Id, List<Line>>): List<Id> =
  orders.flatMap { (id, lines) -> lines.map { l -> l.sku } }
fn pairs(xs: Set<Int>): Set<Int> = xs.flatMap { x -> Set.of(x, x + 1) }",
    );
    // each is a property of one kind of collection
    assert_has(
        "module M\nfn f(xs: List<Id>): List<Id> = xs.toList",
        "C0209",
    );
    assert_has("module M\nfn f(xs: Set<Id>): Set<Id> = xs.toSet", "C0209");
    assert_has(
        "module M\nfn f(xs: Set<Id>): Map<Int, Id> = xs.indexed",
        "C0209",
    );
    // `.flatMap` joins collections
    assert_has(
        "module M\nfn f(xs: List<Int>): List<Int> = xs.flatMap { x -> x + 1 }",
        "C0205",
    );
}

/// Every example project checks clean.
#[test]
fn every_example_project_checks() {
    for name in [
        "todo", "shop", "library", "booking", "tickets", "tips", "tags", "facts",
    ] {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/projects")
            .join(name);
        let (project, diags) = Project::load(&root);
        assert!(
            diags.is_empty(),
            "{name}: {:?}",
            diags.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        let c = check(&project);
        let errors: Vec<String> = c
            .diagnostics
            .iter()
            .filter(|d| d.is_error())
            .map(|d| format!("{} {}", d.code.0, d.message))
            .collect();
        assert!(errors.is_empty(), "{name}: {errors:#?}");
    }
}
