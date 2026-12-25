//! `usef consistency` on the example projects: it needs Z3 and node 22.7
//! or later, so without them it is skipped, unless `USEF_REQUIRE_Z3` and
//! `USEF_REQUIRE_NODE` say they must be there.

use std::path::Path;
use std::process::Command;

fn ready() -> bool {
    let node = Command::new("node")
        .args(["--experimental-transform-types", "--no-warnings", "-e", "0"])
        .output()
        .is_ok_and(|o| o.status.success());
    let z3 = Command::new(std::env::var("USEF_Z3").unwrap_or_else(|_| "z3".into()))
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    assert!(
        node || std::env::var_os("USEF_REQUIRE_NODE").is_none(),
        "node 22.7 or later is needed"
    );
    assert!(
        z3 || std::env::var_os("USEF_REQUIRE_Z3").is_none(),
        "z3 is needed"
    );
    node && z3
}

/// A question that leans on Std's text functions has only their trusted
/// facts to go by. When the solver can't build an example from those, the
/// answer is "unknown": never "ok", and never a problem.
#[test]
fn text_questions_the_solver_cannot_settle_stay_unknown() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/tags");
    let out = Command::new(env!("CARGO_BIN_EXE_usef"))
        .arg("consistency")
        .arg(root)
        .output()
        .expect("usef runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{text}");
    assert!(
        text.contains("unknown: Tags.add can succeed: the solver couldn't decide"),
        "{text}"
    );
    assert!(
        text.contains("6 question(s): 3 ok, 0 problem(s), 3 unknown"),
        "{text}"
    );
}

/// Shop's questions, with Money amounts and `Label` text. The size bound
/// is proven; the questions that need an example with `Label` text stay
/// unknown, and none is a problem.
#[test]
fn every_shop_question_is_answered() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/shop");
    let out = Command::new(env!("CARGO_BIN_EXE_usef"))
        .arg("consistency")
        .arg(root)
        .output()
        .expect("usef runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{text}");
    assert!(
        text.contains("ok: what Shop.open returns holds at most 100, proven from the rules"),
        "{text}"
    );
    // how many of the 19 the solver decides within its time limit
    // differs from run to run (7 on a quiet machine); none is a problem
    assert!(text.contains("19 question(s): "), "{text}");
    assert!(text.contains(" ok, 0 problem(s), "), "{text}");
}

fn consistency_of(root: &Path) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_usef"))
        .arg("consistency")
        .arg(root)
        .output()
        .expect("usef runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), text)
}

/// `Todos.mine` writes no size bound: the rule `limitPerUser` proves one.
/// Without the rule, nothing caps it, and that is a problem.
#[test]
fn a_returned_list_has_its_size_bound_proven() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/todo");
    let (ok, text) = consistency_of(&root);
    assert!(ok, "{text}");
    assert!(
        text.contains("ok: what Todos.mine returns holds at most 100, proven from the rules"),
        "{text}"
    );

    let dir = std::env::temp_dir().join(format!("usef-size-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in std::fs::read_dir(&root).unwrap() {
        let f = f.unwrap().path();
        let mut text = std::fs::read_to_string(&f).unwrap();
        if f.file_name().unwrap() == "todos.usef" {
            let rule = "rule limitPerUser = todos.values.all { t -> countFor(t.owner) <= 100 }\n";
            assert!(text.contains(rule));
            text = text.replace(rule, "");
        }
        std::fs::write(dir.join(f.file_name().unwrap()), text).unwrap();
    }
    let (ok, text) = consistency_of(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!ok, "{text}");
    assert!(
        text.contains("[S0005]")
            && text.contains("no size bound proven: what `Todos.mine` returns"),
        "{text}"
    );
}

/// Tips calls `Payments.charge`: each question uses the callee's contract
/// for the result, and each is answered with a real example.
#[test]
fn every_tips_question_is_answered() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/tips");
    let (ok, text) = consistency_of(&root);
    assert!(ok, "{text}");
    assert!(
        text.contains("13 question(s): 13 ok, 0 problem(s), 0 unknown"),
        "{text}"
    );
}

/// Booking calls `Seats.hold`, which can fail: each question is asked
/// where the call gave its result. All but one are answered with a real
/// example; whether `Postgres.transaction` can succeed, the solver
/// doesn't decide.
#[test]
fn every_booking_question_is_answered() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/booking");
    let (ok, text) = consistency_of(&root);
    assert!(ok, "{text}");
    assert!(
        text.contains("13 question(s): 12 ok, 0 problem(s), 1 unknown"),
        "{text}"
    );
}
