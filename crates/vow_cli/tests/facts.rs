//! `vow facts` end to end: it needs node 22.7 or later, so without one it
//! is skipped, unless `VOW_REQUIRE_NODE` is set (as CI does).

use std::path::Path;
use std::process::Command;

fn node_ready() -> bool {
    let ok = Command::new("node")
        .args(["--experimental-transform-types", "--no-warnings", "-e", "0"])
        .output()
        .is_ok_and(|o| o.status.success());
    if !ok && std::env::var_os("VOW_REQUIRE_NODE").is_some() {
        panic!("VOW_REQUIRE_NODE is set but node 22.7 or later is not on the PATH");
    }
    ok
}

fn facts(project: &str) -> (bool, String) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/projects")
        .join(project);
    let out = Command::new(env!("CARGO_BIN_EXE_vow"))
        .arg("facts")
        .arg(root)
        .output()
        .expect("vow runs");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
    )
}

#[test]
fn a_wrong_fact_fails_the_build_and_names_the_input() {
    if !node_ready() {
        return;
    }
    let (ok, out) = facts("facts");
    assert!(!ok, "{out}");
    assert!(
        out.contains("FAILED: Shout.upperLength at \"ß\" (U+00DF)"),
        "{out}"
    );
    assert!(
        out.contains("tested: Shout.louderKeeps (every case: 22 inputs)"),
        "{out}"
    );
    assert!(
        out.contains("tested: Shout.upperAsciiLength (samples: "),
        "{out}"
    );
    assert!(
        out.contains("3 tested on every case, 19 tested on samples, 1 failed, 0 trusted"),
        "{out}"
    );
}

#[test]
fn facts_that_cant_run_stay_trusted_and_say_why() {
    if !node_ready() {
        return;
    }
    let (ok, out) = facts("shop");
    assert!(ok, "{out}");
    assert!(out.contains("tested: Text.foldJoins (samples: "), "{out}");
    // one character: every one the door lets in
    assert!(
        out.contains("tested: Text.foldCharTwice (every case: 194,559 inputs)"),
        "{out}"
    );
    // proven, so not a fact to test
    assert!(!out.contains("Text.foldTwice"), "{out}");
    assert!(
        out.contains("tested: Money.roundMonotone (samples: "),
        "{out}"
    );
    assert!(
        out.contains("trusted: Postgres.textOrder: \"text comparisons use COLLATE \\\"C\\\", which orders UTF-8 by code point\" (not run: `Postgres.sortsBefore` has no implementation the build can run)"),
        "{out}"
    );
    assert!(out.contains(", 0 failed, "), "{out}");
}
