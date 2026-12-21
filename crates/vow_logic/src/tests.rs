//! Consistency questions on small contracts. These run Z3, and are
//! skipped when it isn't installed.

use std::time::Duration;

use vow_check::check;
use vow_project::Project;
use vow_solver::Solver;

use super::*;

fn solver() -> Option<Solver> {
    let s = Solver::z3(Duration::from_secs(10));
    match s.version() {
        Ok(_) => Some(s),
        Err(e) => {
            assert!(std::env::var_os("VOW_REQUIRE_Z3").is_none(), "{e}");
            eprintln!("z3 not installed; skipping");
            None
        }
    }
}

/// Every question's subject and verdict, as `subject: verdict`.
fn verdicts(src: &str) -> Option<Vec<String>> {
    let solver = solver()?;
    let (project, diags) = Project::from_sources(&[("m.vow", src)], None);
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
    let mut out = Vec::new();
    for q in consistency(p, Options::default()) {
        let subject = match &q.question {
            Question::RulesHold(m) => format!("rules {}", p.module(*m).name),
            Question::ActionSucceeds(a) => format!("{} succeeds", p.def(*a).name),
            Question::FailsLineFires(a, i) => format!("{} line {}", p.def(*a).name, i + 1),
        };
        let v = match q.solve(&solver).unwrap() {
            Verdict::Example => "example".to_string(),
            Verdict::NoExample { core } => {
                let mut parts: Vec<String> = core.iter().map(|l| l.text.clone()).collect();
                parts.sort();
                format!("none [{}]", parts.join(", "))
            }
            Verdict::Unknown { reason } => format!("unknown ({reason})"),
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
type Task { title: String, done: Bool }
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
type Name = String { it.matches(\"[a-z]+\") }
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
