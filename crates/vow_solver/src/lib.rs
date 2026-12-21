//! Running an SMT solver.
//!
//! The logic core writes SMT-LIB text; this crate hands it to Z3 as a
//! separate process and reads the answer. Z3 is found as `z3` on the
//! `PATH`, or at the path in the `VOW_Z3` environment variable.
//!
//! Keeping the solver out of process means the compiler builds without
//! Z3's C library, a crash or runaway in the solver can't take the
//! compiler down, and a second solver (cvc5) can be added the same way.

use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Duration;

/// What the solver said about one `(check-sat)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Answer {
    /// The assertions can all hold together.
    Sat,
    /// They can't. `core` names the labelled assertions that clash, when
    /// the script asked for an unsat core.
    Unsat { core: Vec<String> },
    /// The solver gave up, ran out of time, or hit an error. Unknown is
    /// never a pass.
    Unknown { reason: String },
}

/// A solver that can't be run at all.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotFound {
    pub tried: String,
    pub error: String,
}

impl std::fmt::Display for NotFound {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "can't run the Z3 solver (`{}`): {}. Install it (on a Mac: `brew install z3`) or set VOW_Z3 to its path",
            self.tried, self.error
        )
    }
}

#[derive(Clone, Debug)]
pub struct Solver {
    program: String,
    timeout: Duration,
}

impl Solver {
    /// Z3 from `VOW_Z3` or the `PATH`, with a time limit per check.
    pub fn z3(timeout: Duration) -> Solver {
        let program = std::env::var("VOW_Z3").unwrap_or_else(|_| "z3".to_string());
        Solver { program, timeout }
    }

    /// The same solver with another time limit.
    pub fn with_timeout(&self, timeout: Duration) -> Solver {
        Solver {
            program: self.program.clone(),
            timeout,
        }
    }

    pub fn timeout(&self) -> Duration {
        self.timeout
    }

    /// The solver's version line, or why it can't be run.
    pub fn version(&self) -> Result<String, NotFound> {
        let out = Command::new(&self.program)
            .arg("--version")
            .output()
            .map_err(|e| NotFound {
                tried: self.program.clone(),
                error: e.to_string(),
            })?;
        Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
    }

    /// Run a script with exactly one `(check-sat)`, optionally followed
    /// by `(get-unsat-core)`.
    pub fn check(&self, script: &str) -> Result<Answer, NotFound> {
        Ok(parse_answer(&self.run(script)?))
    }

    /// Run a script and return what the solver printed.
    pub fn run(&self, script: &str) -> Result<String, NotFound> {
        let secs = self.timeout.as_secs().max(1);
        let mut child = Command::new(&self.program)
            .args(["-in", "-smt2", &format!("-T:{}", secs + 2)])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| NotFound {
                tried: self.program.clone(),
                error: e.to_string(),
            })?;
        let header = format!("(set-option :timeout {})\n", self.timeout.as_millis());
        {
            let stdin = child.stdin.as_mut().expect("stdin is piped");
            // a solver that exits early closes the pipe; its output says why
            let _ = stdin.write_all(header.as_bytes());
            let _ = stdin.write_all(script.as_bytes());
        }
        drop(child.stdin.take());
        let out = child.wait_with_output().map_err(|e| NotFound {
            tried: self.program.clone(),
            error: e.to_string(),
        })?;
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    }
}

/// Read the solver's output for one check.
pub fn parse_answer(text: &str) -> Answer {
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let mut errors = Vec::new();
    let mut verdict = None;
    for line in lines.by_ref() {
        if line.starts_with("(error") {
            errors.push(line.to_string());
            continue;
        }
        verdict = Some(line.to_string());
        break;
    }
    let rest: Vec<&str> = lines.collect();
    for line in &rest {
        if line.starts_with("(error")
            && !line.contains("unsat core is not available")
            && !line.contains("model is not available")
        {
            errors.push(line.to_string());
        }
    }
    if !errors.is_empty() {
        return Answer::Unknown {
            reason: format!("the solver rejected the query: {}", errors.join("; ")),
        };
    }
    match verdict.as_deref() {
        Some("sat") => Answer::Sat,
        Some("unsat") => {
            let core_text = rest.first().copied().unwrap_or("");
            let core = core_text
                .trim()
                .trim_start_matches('(')
                .trim_end_matches(')')
                .split_whitespace()
                .map(|s| s.trim_matches('|').to_string())
                .filter(|s| !s.is_empty())
                .collect();
            Answer::Unsat { core }
        }
        Some("unknown") => Answer::Unknown {
            reason: "the solver couldn't decide".into(),
        },
        Some("timeout") => Answer::Unknown {
            reason: "the solver ran out of time".into(),
        },
        Some(other) => Answer::Unknown {
            reason: format!("unexpected solver output: {other}"),
        },
        None => Answer::Unknown {
            reason: "the solver gave no answer (it may have run out of time)".into(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_answers() {
        assert_eq!(parse_answer("sat\n"), Answer::Sat);
        assert_eq!(
            parse_answer("unsat\n(a1 |a2|)\n"),
            Answer::Unsat {
                core: vec!["a1".into(), "a2".into()]
            }
        );
        assert!(matches!(parse_answer("unknown\n"), Answer::Unknown { .. }));
        assert!(matches!(
            parse_answer("(error \"line 1: bad\")\nsat\n"),
            Answer::Unknown { .. }
        ));
        assert!(matches!(parse_answer(""), Answer::Unknown { .. }));
    }

    #[test]
    fn runs_z3_when_installed() {
        let s = Solver::z3(Duration::from_secs(5));
        if let Err(e) = s.version() {
            assert!(std::env::var_os("VOW_REQUIRE_Z3").is_none(), "{e}");
            eprintln!("z3 not installed; skipping");
            return;
        }
        let sat = s
            .check("(declare-const x Int)\n(assert (> x 2))\n(check-sat)\n")
            .unwrap();
        assert_eq!(sat, Answer::Sat);
        let script = "(set-option :produce-unsat-cores true)\n(declare-const x Int)\n\
                      (assert (! (> x 2) :named a))\n(assert (! (< x 1) :named b))\n(check-sat)\n(get-unsat-core)\n";
        let mut core = match s.check(script).unwrap() {
            Answer::Unsat { core } => core,
            other => panic!("{other:?}"),
        };
        core.sort();
        assert_eq!(core, vec!["a", "b"]);
    }
}
