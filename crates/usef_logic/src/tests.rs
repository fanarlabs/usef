//! Consistency questions on small contracts. These run Z3, and are
//! skipped when it isn't installed.

use std::time::Duration;

use usef_check::check;
use usef_project::Project;
use usef_solver::Solver;

use super::*;

fn solver() -> Option<Solver> {
    let s = Solver::z3(Duration::from_secs(10));
    match s.version() {
        Ok(_) => Some(s),
        Err(e) => {
            assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
            eprintln!("z3 not installed; skipping");
            None
        }
    }
}

/// Every question's subject and verdict, as `subject: verdict`.
fn verdicts(src: &str) -> Option<Vec<String>> {
    verdicts_with(src, None)
}

fn verdicts_with(src: &str, config: Option<&str>) -> Option<Vec<String>> {
    verdicts_of(&[("m.usef", src)], config)
}

fn verdicts_of(files: &[(&str, &str)], config: Option<&str>) -> Option<Vec<String>> {
    let solver = solver()?;
    let (project, diags) = Project::from_sources(files, config);
    assert!(
        diags.is_empty(),
        "{:?}",
        diags.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    let checked = check(&project);
    let errors: Vec<_> = checked
        .diagnostics
        .iter()
        .filter(|d| d.is_error())
        .map(|d| d.message.clone())
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    let p = &checked.program;
    let queries = consistency(p, Options::default());
    let answers = solve_all(&queries, &solver).unwrap();
    let mut out = Vec::new();
    for (q, v) in queries.iter().zip(answers) {
        let subject = match &q.question {
            Question::RulesHold(m) => format!("rules {}", p.module(*m).name),
            Question::ActionSucceeds(a) => format!("{} succeeds", p.def(*a).name),
            Question::FailsLineFires(a, i) => format!("{} line {}", p.def(*a).name, i + 1),
            Question::LemmaFalse(l) => format!("lemma {} false", p.def(*l).name),
            Question::SizeAbove(f, n) => format!("{} above {n}", p.def(*f).name),
            Question::StoreLoses(d) => format!("store {} loses", p.def(*d).name),
            Question::StoreMisfits(d) => format!("store {} misfits", p.def(*d).name),
        };
        let v = match v {
            Verdict::Example => "example".to_string(),
            Verdict::NoExample { core } => {
                let mut parts: Vec<String> = core.iter().map(|l| l.text.clone()).collect();
                parts.sort();
                format!("none [{}]", parts.join(", "))
            }
            Verdict::Unknown { reason } => format!("unknown ({reason})"),
            Verdict::Proven => "proven".to_string(),
        };
        out.push(format!("{subject}: {v}"));
    }
    Some(out)
}

fn has(v: &[String], want: &str) -> bool {
    v.iter().any(|x| x.starts_with(want))
}

#[test]
fn consistent_contract() {
    let Some(v) = verdicts(
        "module Shop
pub type Sku = Id
pub type Qty = Int { it > 0 && it <= 100 }
type Item { sku: Sku, qty: Qty }
pub error Missing { sku: Sku }
state stock : Map<Sku, Qty>
rule small = stock.values.all { it <= 50 }
pub action take(sku: Sku, n: Qty)
  errors Missing
{
  fails { Missing(sku) when sku !in before.stock }
  changes { stock[sku] }
  then { after.stock[sku] == before.stock[sku] }
}",
    ) else {
        return;
    };
    assert!(has(&v, "rules Shop: example"), "{v:?}");
    assert!(has(&v, "take succeeds: example"), "{v:?}");
    assert!(has(&v, "take line 1: example"), "{v:?}");
}

#[test]
fn rules_that_clash() {
    let Some(v) = verdicts(
        "module M
state n : Int
rule big = n > 10
rule small = n < 5",
    ) else {
        return;
    };
    assert!(has(&v, "rules M: none [rule `big`, rule `small`]"), "{v:?}");
}

#[test]
fn action_that_breaks_a_rule() {
    let Some(v) = verdicts(
        "module M
state n : Int
rule positive = n > 0
pub action reset() {
  changes { n }
  then { after.n == 0 }
}",
    ) else {
        return;
    };
    assert!(
        has(
            &v,
            "reset succeeds: none [a `then` line, rule `positive` (after)]"
        ),
        "{v:?}"
    );
}

#[test]
fn dead_fails_line() {
    let Some(v) = verdicts(
        "module M
pub error Empty {}
pub error Gone {}
state items : Set<Id>
pub action drop(x: Id)
  errors Empty | Gone
{
  fails {
    Empty() when before.items.size == 0
    Gone()  when x !in before.items && false
  }
  changes { items }
  then { x !in after.items }
}",
    ) else {
        return;
    };
    assert!(has(&v, "drop line 2: none"), "{v:?}");
    assert!(has(&v, "drop succeeds: example"), "{v:?}");
}

#[test]
fn field_changes_keep_the_rest() {
    // only `done` may change, so the title stays "a", which the rule
    // forbids for a done task
    let Some(v) = verdicts(
        "module M
type Task { title: String { it.length <= 200 }, done: Bool }
state tasks : Map<Id, Task>
rule doneAreZ = tasks.values.all { it.done => it.title == \"z\" }
pub action finish(id: Id) {
  needs {
    before.tasks[id] != null
    before.tasks[id].title == \"a\"
  }
  changes { tasks[id].done }
  then { after.tasks[id].done == true }
}",
    ) else {
        return;
    };
    assert!(has(&v, "finish succeeds: none"), "{v:?}");
}

#[test]
fn counting_beyond_the_bound_is_unknown() {
    let Some(v) = verdicts(
        "module M
pub error Full {}
state xs : Set<Id>
pub action add(x: Id)
  errors Full
{
  fails { Full() when before.xs.size >= 10 }
  changes { xs }
  then { x in after.xs }
}",
    ) else {
        return;
    };
    assert!(has(&v, "add line 1: unknown"), "{v:?}");
}

#[test]
fn patterns() {
    let Some(v) = verdicts(
        "module M
type Name = String { it.matches(\"[a-z]+\") && it.length <= 50 }
state a : Name
state b : Name
rule fine = a == \"abc\"
rule upper = b == \"Abc\"",
    ) else {
        return;
    };
    assert!(
        has(&v, "rules M: none [rule `upper`, the type of `b` (before)]"),
        "{v:?}"
    );
}

/// A contract that uses Std/Text: its trusted lemmas about lists (such as
/// `joinParts`) are left out, and the side facts their parameters made
/// must go with them, or the solver rejects the query over a bound
/// variable used outside its quantifier.
#[test]
fn std_text_lemmas_leave_no_stray_facts() {
    let Some(_) = solver() else { return };
    let src = "module Notes\n\
        use Std/Text\n\
        pub type Line = String { Text.isOneLine(it) && it.length <= 500 }\n\
        state lines : Map<Id, Line>\n\
        pub action add(id: Id, line: Line) -> short: String {\n\
          needs { id !in before.lines }\n\
          changes { lines[id] }\n\
          then {\n\
            after.lines[id] == line\n\
            short == Text.truncate(line, 10)\n\
          }\n\
        }\n";
    let (project, diags) = Project::from_sources(
        &[("notes.usef", src)],
        Some("trust = [\"Std/Text\", \"Std/Number\"]\n"),
    );
    assert!(diags.is_empty(), "{diags:?}");
    let checked = check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
    let p = &checked.program;
    let quick = Solver::z3(Duration::from_secs(2));
    let qs = consistency(p, Options::default());
    assert!(!qs.is_empty());
    for q in qs {
        // every symbol in the script is declared: whatever the answer,
        // the solver doesn't reject it
        if let Verdict::Unknown { reason } = q.solve(&quick).unwrap() {
            assert!(!reason.contains("rejected"), "{reason}");
        }
    }
}

/// The Std/Text project's questions, answered with a short time limit.
fn text_verdicts(then: &str) -> Vec<Verdict> {
    let src = format!(
        "module Notes\n\
        use Std/Text\n\
        pub action add(line: String) -> short: String {{\n\
          then {{\n\
            {then}\n\
          }}\n\
        }}\n"
    );
    let (project, diags) = Project::from_sources(
        &[("notes.usef", &src)],
        Some("trust = [\"Std/Text\", \"Std/Number\"]\n"),
    );
    assert!(diags.is_empty(), "{diags:?}");
    let checked = check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
    let quick = Solver::z3(Duration::from_secs(2));
    consistency(&checked.program, Options::default())
        .into_iter()
        .map(|q| q.solve(&quick).unwrap())
        .collect()
}

/// A lemma about one call is stated for exactly the calls the contract
/// makes, and lemmas about functions it never uses are left out, so
/// the answer is a real example rather than "couldn't decide".
#[test]
fn std_text_lemmas_decide_consistency() {
    let Some(_) = solver() else { return };
    for then in [
        "short == Text.truncate(line, 10)",
        "short == Text.truncate(line, 10)\n short.length <= 10",
        "Text.stripPrefix(line, \"#\") == short",
    ] {
        let vs = text_verdicts(then);
        assert!(
            // Std's two plain lemmas are proven; the contract has an example
            vs.iter()
                .all(|v| matches!(v, Verdict::Example | Verdict::Proven))
                && vs.contains(&Verdict::Example),
            "{then}: {vs:?}"
        );
    }
}

/// A clash that only the lemmas show is still found.
#[test]
fn std_text_lemmas_still_find_clashes() {
    let Some(_) = solver() else { return };
    for then in [
        "short == Text.truncate(line, 10)\n short.length > 10",
        "short == Text.lower(Text.lower(line))\n short != Text.lower(line)",
    ] {
        let vs = text_verdicts(then);
        assert!(
            vs.iter().any(|v| matches!(v, Verdict::NoExample { .. })),
            "{then}: {vs:?}"
        );
    }
}

/// The solver reads patterns as the generated runtime does: the rows of
/// `tests/codegen/patterns.tsv` are also checked against `matches` in
/// `tests/codegen/runtime.test.ts`.
#[test]
fn patterns_mean_what_the_runtime_does() {
    let Some(solver) = solver() else { return };
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/codegen/patterns.tsv"
    );
    let table = std::fs::read_to_string(path).unwrap();
    let mut n = 0;
    for row in table
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        let cols: Vec<&str> = row.split('\t').collect();
        let [want, pattern, text] = cols[..] else {
            panic!("bad row: {row}")
        };
        let text = decode(text);
        let re = crate::regex::translate(pattern).unwrap_or_else(|| panic!("{pattern}"));
        let script = format!(
            "(assert (str.in_re {} {re}))\n(check-sat)\n",
            crate::sx::string(&text)
        );
        let out = solver.run(&script).unwrap();
        let got = out.lines().next() == Some("sat");
        assert_eq!(got, want == "true", "{pattern} on {text:?}: {out}");
        n += 1;
    }
    assert!(n > 10);
}

/// `\u{H}` in the table stands for one code point.
fn decode(s: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find("\\u{") {
        out.push_str(&rest[..i]);
        let end = rest[i..].find('}').unwrap() + i;
        let cp = u32::from_str_radix(&rest[i + 3..end], 16).unwrap();
        out.push(char::from_u32(cp).unwrap());
        rest = &rest[end + 1..];
    }
    out.push_str(rest);
    out
}

/// A lemma without `trust` follows from the contract or fails: it is
/// proven for every state where the rules hold, never assumed.
#[test]
fn plain_lemmas_are_proven_not_assumed() {
    let Some(v) = verdicts(
        "module Shop
state totals : Map<Id, Int>
rule nonNegative = totals.values.all { t -> t >= 0 }
lemma totalsNonNegative = totals.values.all { t -> t >= 0 }
lemma totalsSmall = totals.values.all { t -> t < 100 }
lemma addCommutes(a: Int, b: Int) = a + b == b + a
lemma addWrong(a: Int, b: Int) = a + b > a
",
    ) else {
        return;
    };
    assert!(has(&v, "lemma totalsNonNegative false: proven"), "{v:?}");
    assert!(has(&v, "lemma addCommutes false: proven"), "{v:?}");
    assert!(has(&v, "lemma totalsSmall false: example"), "{v:?}");
    assert!(has(&v, "lemma addWrong false: example"), "{v:?}");
}

const TRUST_TEXT: &str = "trust = [\"Std/Text\"]";

#[test]
fn std_lemmas_are_proven() {
    // Std's plain lemmas are assumed in every other query, so each must
    // be proven here, from the trusted facts and the plain lemmas before it
    let Some(v) = verdicts_with(
        "module M
use Std/Text
lemma folds(s: String) = Text.fold(Text.fold(s)) == Text.fold(s)",
        Some(TRUST_TEXT),
    ) else {
        return;
    };
    let std: Vec<&String> = v.iter().filter(|x| !x.starts_with("lemma folds")).collect();
    assert!(!std.is_empty(), "{v:?}");
    for x in &std {
        assert!(x.ends_with(": proven"), "{v:?}");
    }
    assert!(has(&v, "lemma foldTwice false: proven"), "{v:?}");
    assert!(has(&v, "lemma upperTwice false: proven"), "{v:?}");
    // and a user's lemma can lean on them
    assert!(has(&v, "lemma folds false: proven"), "{v:?}");
}

#[test]
fn induction_proves_only_what_holds() {
    let Some(v) = verdicts_with(
        "module M
use Std/Text
// true for every string: by induction from foldJoins and foldCharTwice
lemma twice(s: String) = Text.fold(Text.fold(\"a\" + s)) == Text.fold(\"a\" + s)
// false: \"A\" folds to \"a\"
lemma keeps(s: String) = Text.fold(s) == s",
        Some(TRUST_TEXT),
    ) else {
        return;
    };
    assert!(has(&v, "lemma twice false: proven"), "{v:?}");
    assert!(!has(&v, "lemma keeps false: proven"), "{v:?}");
}

/// A plain lemma of any module is a hint for what comes after it, once
/// proven in the same run. `keepsLength` needs induction on a string;
/// `later` is about a refined string, which induction doesn't reach, and
/// follows from `keepsLength`. `early` says the same before `keepsLength`
/// is there to lean on.
#[test]
fn a_proven_lemma_of_any_module_is_a_hint_for_later_ones() {
    let Some(v) = verdicts_of(
        &[
            (
                "m.usef",
                "external module M
trust \"how the adapter rewrites a string\"
pub fn f(s: String): String
trust \"it works piece by piece\"
lemma joins(a: String, b: String) = f(a + b) == f(a) + f(b)
trust \"one character gives one character\"
lemma oneChar(c: String) = c.length == 1 => f(c).length == 1",
            ),
            (
                "n.usef",
                "module N
use M
pub type Short = String { it.length <= 50 }
lemma early(t: Short) = M.f(t).length == t.length
lemma keepsLength(s: String) = M.f(s).length == s.length
lemma later(t: Short) = M.f(t).length == t.length",
            ),
        ],
        Some("trust = [\"M\"]"),
    ) else {
        return;
    };
    assert!(has(&v, "lemma keepsLength false: proven"), "{v:?}");
    assert!(has(&v, "lemma later false: proven"), "{v:?}");
    assert!(!has(&v, "lemma early false: proven"), "{v:?}");
}

#[test]
fn list_sums_sorts_and_finds_at_any_size() {
    let Some(v) = verdicts_with(
        "module M
use Std/Money
pub type Line {
  qty   : Int { it >= 1 }
  price : Money.Amount
}
// true for lists of every length
lemma emptySum(xs: List<Int>) = xs.size == 0 => xs.sum() == 0
lemma oneSum(x: Int) = List.of(x).sum() == x
lemma twoSum(x: Int, y: Int) = List.of(x, y).sum() == x + y
lemma lineTotal(a: Line) = List.of(a).sum { it.price * it.qty } == a.price * a.qty
lemma sortKeepsSize(xs: List<Line>) = xs.sortedBy { it.qty }.size == xs.size
lemma smallestFirst(xs: List<Line>) =
  xs.sortedBy { it.qty }.take(1).sum { it.qty } <= xs.sortedBy { it.qty }.takeLast(1).sum { it.qty }
lemma findMeets(xs: List<Line>) = xs.any { it.qty > 5 } => xs.find { it.qty > 5 } != null
lemma distinctPair(a: Int, b: Int) = a != b => List.of(a, b).isDistinct()
// false
lemma sumPositive(xs: List<Int>) = xs.sum() > 0
lemma findNone(xs: List<Line>) = xs.find { it.qty > 5 } == null
lemma alwaysDistinct(xs: List<Int>) = xs.isDistinct()
",
        Some("trust = [\"Std/Money\"]"),
    ) else {
        return;
    };
    for l in [
        "emptySum",
        "oneSum",
        "twoSum",
        "lineTotal",
        "sortKeepsSize",
        "findMeets",
        "distinctPair",
    ] {
        assert!(has(&v, &format!("lemma {l} false: proven")), "{l}: {v:?}");
    }
    // not proven for every size since lists built from lists are named
    // functions without the solver's fold: no example up to the bound,
    // and no proof beyond it. When it is proven again, move it up.
    assert!(
        has(
            &v,
            "lemma smallestFirst false: unknown (no example with up to 3 entries"
        ),
        "{v:?}"
    );
    for l in ["sumPositive", "findNone", "alwaysDistinct"] {
        assert!(!has(&v, &format!("lemma {l} false: proven")), "{l}: {v:?}");
    }
}

#[test]
fn to_list_to_set_indexed_and_flat_map() {
    let Some(v) = verdicts(
        "module M
// true for collections of every size
lemma setHasEach(xs: List<Int>) = xs.all { x -> x in xs.toSet }
lemma setHasOnly(xs: List<Int>, y: Int) = y in xs.toSet => xs.any { it == y }
lemma listOfSet(s: Set<Int>, y: Int) = (y in s.toList) == (y in s)
lemma positions(xs: List<Int>) = xs.indexed.all { (i, x) -> i >= 0 && i < xs.size }
lemma firstPosition(xs: List<Int>) = xs.size > 0 => xs.indexed[0] != null
lemma joined(m: Map<Id, List<Int>>) =
  m.all { (k, v) -> v.all { it > 0 } } => m.flatMap { (k, v) -> v }.all { it > 0 }
lemma joinedPairs(xs: List<Int>, y: Int) =
  (y in xs.flatMap { x -> List.of(x, x + 1) }) == xs.any { x -> x == y || x + 1 == y }
// false
lemma onePosition(xs: List<Int>) = xs.indexed.all { (i, x) -> i < 1 }
lemma joinedPositive(xs: List<Int>) = xs.flatMap { x -> List.of(x, x + 1) }.all { it > 0 }
lemma setKeepsSize(xs: List<Int>) = xs.toSet.size == xs.size
",
    ) else {
        return;
    };
    for l in [
        "setHasEach",
        "setHasOnly",
        "listOfSet",
        "positions",
        "firstPosition",
        "joined",
        "joinedPairs",
    ] {
        assert!(has(&v, &format!("lemma {l} false: proven")), "{l}: {v:?}");
    }
    for l in ["onePosition", "joinedPositive", "setKeepsSize"] {
        assert!(!has(&v, &format!("lemma {l} false: proven")), "{l}: {v:?}");
    }
}

#[test]
fn built_sets_and_lists_at_any_size() {
    let Some(v) = verdicts(
        "module M
// a set built by `map`: what goes in is there, and what is there came in
lemma imageHasEach(m: Map<Id, Int>) =
  m.all { (k, v) -> (v + 1) in m.map { (k2, v2) -> v2 + 1 }.toSet }
lemma imageHasOnly(m: Map<Id, Int>, y: Int) =
  m.map { (k, v) -> v + 1 }.toSet == Set.of(y) => m.all { (k, v) -> v + 1 == y }
lemma sameImage(m: Map<Id, Int>, n: Map<Id, Int>) =
  m == n => m.map { (k, v) -> v + 1 }.toSet == n.values.map { v -> v + 1 }.toSet
// a list filtered and mapped keeps its order, once the list is known
lemma filterKnown(xs: List<Int>, a: Int, b: Int) =
  xs == List.of(a, 0 - 1, b) && a > 0 && b > 0 => xs.filter { it > 0 } == List.of(a, b)
lemma mapKnown(xs: List<Int>, a: Int, b: Int) =
  xs == List.of(a, b) => xs.map { it + 1 } == List.of(a + 1, b + 1)
// false
lemma imageSmall(m: Map<Id, Int>) = m.map { (k, v) -> v + 1 }.toSet == Set.of(1)
lemma filterKeepsAll(xs: List<Int>, a: Int) =
  xs == List.of(a, 0 - 1) => xs.filter { it > 0 } == xs
",
    ) else {
        return;
    };
    for l in [
        "imageHasEach",
        "imageHasOnly",
        "sameImage",
        "filterKnown",
        "mapKnown",
    ] {
        assert!(has(&v, &format!("lemma {l} false: proven")), "{l}: {v:?}");
    }
    for l in ["imageSmall", "filterKeepsAll"] {
        assert!(has(&v, &format!("lemma {l} false: example")), "{l}: {v:?}");
    }
}

/// The verdict on each store line of an example project, after an edit
/// to its contract (`from` replaced by `to` wherever it stands).
fn store_verdicts(name: &str, edit: Option<(&str, &str)>) -> Option<Vec<String>> {
    let solver = solver()?;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/projects")
        .join(name);
    let mut files: Vec<(String, String)> = Vec::new();
    let mut config = None;
    let mut names: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    names.sort();
    for path in names {
        let file = path.file_name().unwrap().to_string_lossy().to_string();
        if file == "usef.toml" {
            config = Some(std::fs::read_to_string(&path).unwrap());
        } else if file.ends_with(".usef") {
            let mut text = std::fs::read_to_string(&path).unwrap();
            if let Some((from, to)) = edit {
                text = text.replace(from, to);
            }
            files.push((file, text));
        }
    }
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();
    let (project, diags) = Project::from_sources(&files, config.as_deref());
    assert!(diags.is_empty());
    let checked = check(&project);
    let errors: Vec<_> = checked
        .diagnostics
        .iter()
        .filter(|d| d.is_error())
        .map(|d| d.message.clone())
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    let p = &checked.program;
    let mut out = Vec::new();
    for q in consistency(p, Options::default()) {
        let state = |d: &DefId| match &p.def(*d).kind {
            DefKind::Store(st) => p.def(st.state).name.clone(),
            _ => String::new(),
        };
        let what = match &q.question {
            Question::StoreLoses(d) => format!("{} loses", state(d)),
            Question::StoreMisfits(d) => format!("{} misfits", state(d)),
            _ => continue,
        };
        let v = match q.solve(&solver).unwrap() {
            Verdict::Example => "example",
            Verdict::NoExample { .. } => "none",
            Verdict::Unknown { .. } => "unknown",
            Verdict::Proven => "proven",
        };
        out.push(format!("{what}: {v}"));
    }
    Some(out)
}

/// Every store line of the examples keeps its state apart (two values of
/// the state are never stored as the same thing) and gives its place a
/// value the place can hold, for states of any size. The exceptions are
/// listed.
#[test]
fn store_lines_of_the_examples() {
    // not decided yet: that these rows fit the storage module's types
    // (that nothing is lost is proven for each). When one is proven,
    // take it off this list.
    let open = [
        "shop prices misfits",
        "shop orders misfits",
        "library loans misfits",
    ];
    let mut undecided = Vec::new();
    for name in ["todo", "shop", "library", "booking", "tickets", "tips"] {
        let Some(v) = store_verdicts(name, None) else {
            return;
        };
        assert!(!v.is_empty(), "{name}");
        for line in &v {
            match line.rsplit_once(": ") {
                Some((_, "proven")) => {}
                Some((what, "unknown")) => undecided.push(format!("{name} {what}")),
                _ => panic!("{name}: {v:?}"),
            }
        }
    }
    assert_eq!(undecided, open);
}

/// A store line that drops a field stores two different states as the
/// same rows, so "nothing is lost" must not come back proven. (Showing
/// the two states needs a model of the provider's trusted facts, which
/// the solver doesn't find yet: the answer is "couldn't decide".)
#[test]
fn a_store_line_that_drops_a_field_is_not_proven() {
    let Some(v) = store_verdicts(
        "todo",
        Some((
            "      Postgres.put(todo.title, Postgres.text(\"title\")),\n",
            "",
        )),
    ) else {
        return;
    };
    assert_eq!(v.len(), 2, "{v:?}");
    assert!(!v[0].ends_with(": proven"), "{v:?}");
    assert_eq!(v[1], "todos misfits: proven");
}

/// Rows the table can't hold: the same column twice with two values,
/// and rows without a key column (two of them would share the empty key).
#[test]
fn a_store_line_that_does_not_fit_its_place_is_not_proven() {
    let Some(v) = store_verdicts(
        "todo",
        Some(("Postgres.text(\"title\")", "Postgres.text(\"owner_id\")")),
    ) else {
        return;
    };
    assert_eq!(v.len(), 2, "{v:?}");
    assert!(!v[1].ends_with(": proven"), "{v:?}");
    let v = store_verdicts(
        "todo",
        Some((
            "Postgres.key(id, Postgres.id(\"id\"))",
            "Postgres.put(id, Postgres.id(\"id\"))",
        )),
    )
    .unwrap();
    assert_eq!(v.len(), 2, "{v:?}");
    assert!(!v[1].ends_with(": proven"), "{v:?}");
}
