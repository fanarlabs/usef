//! `vow consistency` with the real results of Std's text functions: it
//! needs Z3 and node 22.7 or later, so without them it is skipped, unless
//! `VOW_REQUIRE_Z3` and `VOW_REQUIRE_NODE` say they must be there.

use std::path::Path;
use std::process::Command;

fn ready() -> bool {
    let node = Command::new("node")
        .args(["--experimental-transform-types", "--no-warnings", "-e", "0"])
        .output()
        .is_ok_and(|o| o.status.success());
    let z3 = Command::new(std::env::var("VOW_Z3").unwrap_or_else(|_| "z3".into()))
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    assert!(
        node || std::env::var_os("VOW_REQUIRE_NODE").is_none(),
        "node 22.7 or later is needed"
    );
    assert!(
        z3 || std::env::var_os("VOW_REQUIRE_Z3").is_none(),
        "z3 is needed"
    );
    node && z3
}

#[test]
fn text_questions_get_real_examples() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/tags");
    let out = Command::new(env!("CARGO_BIN_EXE_vow"))
        .arg("consistency")
        .arg(root)
        .output()
        .expect("vow runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{text}");
    assert!(
        text.contains("ok: Tags.add can succeed: a real example, from the real results of Std's text functions"),
        "{text}"
    );
    assert!(
        text.contains("6 question(s): 6 ok, 0 problem(s), 0 unknown"),
        "{text}"
    );
}

/// Shop's questions, with Money amounts and `Label` text: each is answered,
/// most by an example with one entry per collection, asked first.
#[test]
fn every_shop_question_is_answered() {
    if !ready() {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/projects/shop");
    let out = Command::new(env!("CARGO_BIN_EXE_vow"))
        .arg("consistency")
        .arg(root)
        .output()
        .expect("vow runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{text}");
    assert!(
        text.contains("12 question(s): 12 ok, 0 problem(s), 0 unknown"),
        "{text}"
    );
}
