//! Running an SMT solver.
//!
//! The logic core writes SMT-LIB text; this crate hands it to Z3 as a
//! separate process and reads the answer. Z3 is found as `z3` on the
//! `PATH`, or at the path in the `USEF_Z3` environment variable.
//!
//! Keeping the solver out of process means the compiler builds without
//! Z3's C library, a crash or runaway in the solver can't take the
//! compiler down, and a second solver is run the same way: cvc5, when it
//! is installed (`cvc5` on the `PATH`, or the path in `USEF_CVC5`), is
//! asked for examples Z3 can't find. Nothing needs it: without it those
//! questions stay undecided.

use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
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
            "can't run the Z3 solver (`{}`): {}. Install it (on a Mac: `brew install z3`) or set USEF_Z3 to its path",
            self.tried, self.error
        )
    }
}

/// Which program a [`Solver`] runs; they take different arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Z3,
    Cvc5,
}

#[derive(Clone, Debug)]
pub struct Solver {
    kind: Kind,
    program: String,
    timeout: Duration,
    /// Any of these, once set, stops the solver early.
    cancel: Vec<Arc<AtomicBool>>,
    /// Runs beside more urgent work: see [`Solver::in_background`].
    background: bool,
}

impl Solver {
    /// Z3 from `USEF_Z3` or the `PATH`, with a time limit per check.
    pub fn z3(timeout: Duration) -> Solver {
        let program = std::env::var("USEF_Z3").unwrap_or_else(|_| "z3".to_string());
        Solver {
            kind: Kind::Z3,
            program,
            timeout,
            cancel: Vec::new(),
            background: false,
        }
    }

    /// cvc5 from `USEF_CVC5` or the `PATH`, when it can be run: `None`
    /// when it isn't installed (`USEF_CVC5=off` says not to look). It is
    /// stopped by the same flag as `self`.
    pub fn cvc5(&self, timeout: Duration) -> Option<Solver> {
        use std::sync::OnceLock;
        static FOUND: OnceLock<Option<String>> = OnceLock::new();
        let program = FOUND
            .get_or_init(|| {
                let program = std::env::var("USEF_CVC5").unwrap_or_else(|_| "cvc5".to_string());
                if program == "off" || program.is_empty() {
                    return None;
                }
                let out = Command::new(&program).arg("--version").output().ok()?;
                String::from_utf8_lossy(&out.stdout)
                    .contains("cvc5")
                    .then_some(program)
            })
            .clone()?;
        Some(Solver {
            kind: Kind::Cvc5,
            program,
            timeout,
            cancel: self.cancel.clone(),
            background: self.background,
        })
    }

    /// The same solver with another time limit.
    pub fn with_timeout(&self, timeout: Duration) -> Solver {
        Solver {
            kind: self.kind,
            program: self.program.clone(),
            timeout,
            cancel: self.cancel.clone(),
            background: self.background,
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
    ///
    /// An answer of `sat` or `unsat` is kept in the answer cache (see
    /// [`cache`]): the same script on the same solver gets the same answer,
    /// so a run over code that hasn't changed asks the solver nothing.
    /// At most [`slots::count`] solvers run at once, so each has a core of
    /// its own and its time limit means the same as when run alone. A
    /// solver whose `cancel` flag is set is stopped, and answers `unknown`.
    pub fn run(&self, script: &str) -> Result<String, NotFound> {
        let cached = cache::Cache::open(self);
        if let Some(c) = &cached
            && let Some(out) = c.get(script)
        {
            return Ok(out);
        }
        let stopped = || self.cancel.iter().any(|c| c.load(Ordering::Relaxed));
        let Some(_slot) = slots::acquire(&stopped, self.background) else {
            return Ok("unknown\n".into());
        };
        let secs = self.timeout.as_secs().max(1);
        let args = match self.kind {
            Kind::Z3 => vec![
                "-in".to_string(),
                "-smt2".to_string(),
                format!("-T:{}", secs + 2),
            ],
            // cvc5 reads its input from stdin when given no file
            Kind::Cvc5 => vec![
                "--lang=smt2".to_string(),
                "--arrays-exp".to_string(),
                "--produce-models".to_string(),
                // not for the cores: with it cvc5 finds its examples in
                // about half the time
                "--produce-unsat-cores".to_string(),
                format!("--tlimit={}", self.timeout.as_millis()),
            ],
        };
        // in the background the system gives it only the time nothing
        // else wants (`nice`, where there is one)
        let mut command = if self.background && cfg!(unix) {
            let mut c = Command::new("nice");
            c.args(["-n", "19"]).arg(&self.program);
            c
        } else {
            Command::new(&self.program)
        };
        let mut child = command
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| NotFound {
                tried: self.program.clone(),
                error: e.to_string(),
            })?;
        let header = match self.kind {
            Kind::Z3 => format!("(set-option :timeout {})\n", self.timeout.as_millis()),
            Kind::Cvc5 => "(set-logic ALL)\n".to_string(),
        };
        // The script is written from a thread of its own: a solver may
        // start on a check before it has read what follows it, and a
        // write that waits for it would keep this one from stopping it.
        let mut stdin = child.stdin.take().expect("stdin is piped");
        let input = format!("{header}{script}");
        let writer = std::thread::spawn(move || {
            // a solver that exits early closes the pipe; its output says why
            let _ = stdin.write_all(input.as_bytes());
        });
        let mut stdout = child.stdout.take().expect("stdout is piped");
        let reader = std::thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = stdout.read_to_end(&mut buf);
            buf
        });
        let mut cancelled = false;
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {}
                Err(e) => {
                    return Err(NotFound {
                        tried: self.program.clone(),
                        error: e.to_string(),
                    });
                }
            }
            if stopped() {
                let _ = child.kill();
                let _ = child.wait();
                cancelled = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let _ = writer.join();
        let out = String::from_utf8_lossy(&reader.join().unwrap_or_default()).into_owned();
        if cancelled {
            return Ok("unknown\n".into());
        }
        // a script that names something it never declared is a bug here:
        // the solver skips that line and answers about the rest, which is
        // a different question
        if let Some(line) = out
            .lines()
            .find(|l| l.starts_with("(error") && l.contains("unknown constant"))
        {
            debug_assert!(false, "a broken solver script: {line}");
            return Ok("unknown\n".into());
        }
        if let Some(c) = &cached
            && matches!(parse_answer(&out), Answer::Sat | Answer::Unsat { .. })
        {
            c.put(script, &out);
        }
        Ok(out)
    }

    /// The same solver for work that may turn out not to be needed, run
    /// beside work that is: it has places of its own (as many again), so
    /// it never keeps the other waiting for one, and it runs at the lowest
    /// priority, so it takes no core from it. Its time limit is still by
    /// the clock: beside a busy machine it gets less done in it.
    pub fn in_background(&self) -> Solver {
        Solver {
            background: true,
            ..self.clone()
        }
    }

    /// The same solver, stopped (answering `unknown`) once `flag` is set
    /// as well: a flag it already had still stops it.
    pub fn with_cancel(&self, flag: Arc<AtomicBool>) -> Solver {
        let mut s = self.clone();
        s.cancel.push(flag);
        s
    }
}

/// How many solvers may run at once: `USEF_JOBS`, or one per core.
pub mod slots {
    use std::sync::{Condvar, Mutex, OnceLock};
    use std::time::Duration;

    pub fn count() -> usize {
        static N: OnceLock<usize> = OnceLock::new();
        *N.get_or_init(|| {
            std::env::var("USEF_JOBS")
                .ok()
                .and_then(|n| n.parse().ok())
                .filter(|&n| n > 0)
                .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        })
    }

    /// The places in use: in front, and in the background.
    fn state() -> &'static (Mutex<[usize; 2]>, Condvar) {
        static S: OnceLock<(Mutex<[usize; 2]>, Condvar)> = OnceLock::new();
        S.get_or_init(|| (Mutex::new([0, 0]), Condvar::new()))
    }

    /// A place to run one solver, held until dropped.
    #[derive(Debug)]
    pub struct Slot(usize);

    impl Drop for Slot {
        fn drop(&mut self) {
            let (m, c) = state();
            m.lock().unwrap_or_else(|e| e.into_inner())[self.0] -= 1;
            c.notify_all();
        }
    }

    /// Wait for a free place; `None` when `stopped` says so first. The
    /// places in the background are apart from those in front.
    pub fn acquire(stopped: &dyn Fn() -> bool, background: bool) -> Option<Slot> {
        let (m, c) = state();
        let which = usize::from(background);
        let mut used = m.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if stopped() {
                return None;
            }
            if used[which] < count() {
                used[which] += 1;
                return Some(Slot(which));
            }
            used = c
                .wait_timeout(used, Duration::from_millis(20))
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
    }
}

/// Answers already found, kept on disk. A script's answer is a function
/// of the script and the solver's version, so a kept answer is exactly
/// the one the solver would give. Each entry holds its whole script and
/// is used only when the script matches it byte for byte.
///
/// The folder is `USEF_CACHE`, or `usef/z3` under the user's cache folder;
/// `USEF_CACHE=off` turns it off.
pub mod cache {
    use std::collections::HashMap;
    use std::hash::{Hash, Hasher};
    use std::path::PathBuf;
    use std::sync::{Mutex, OnceLock};

    #[derive(Debug)]
    pub struct Cache {
        dir: PathBuf,
        version: String,
    }

    fn dir() -> Option<PathBuf> {
        match std::env::var("USEF_CACHE") {
            Ok(v) if v == "off" || v == "0" || v.is_empty() => None,
            Ok(v) => Some(PathBuf::from(v)),
            Err(_) => {
                let base = std::env::var_os("XDG_CACHE_HOME")
                    .map(PathBuf::from)
                    .or_else(|| {
                        std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache"))
                    })?;
                Some(base.join("usef").join("z3"))
            }
        }
    }

    impl Cache {
        pub fn open(solver: &super::Solver) -> Option<Cache> {
            let dir = dir()?;
            // the version of each solver program, asked once
            static VERSIONS: OnceLock<Mutex<HashMap<String, Option<String>>>> = OnceLock::new();
            let versions = VERSIONS.get_or_init(Default::default);
            let version = {
                let mut v = versions.lock().unwrap_or_else(|e| e.into_inner());
                v.entry(solver.program.clone())
                    .or_insert_with(|| solver.version().ok().filter(|s| !s.is_empty()))
                    .clone()?
            };
            Some(Cache { dir, version })
        }

        #[cfg(test)]
        pub(crate) fn at(dir: PathBuf, version: &str) -> Cache {
            Cache {
                dir,
                version: version.to_string(),
            }
        }

        fn path(&self, script: &str) -> PathBuf {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            self.version.hash(&mut h);
            script.hash(&mut h);
            let a = h.finish();
            script.len().hash(&mut h);
            let b = h.finish();
            self.dir.join(format!("{a:016x}{b:016x}"))
        }

        fn key(&self, script: &str) -> String {
            format!("usef-cache 1\n{}\n{}\n{script}", self.version, script.len())
        }

        pub fn get(&self, script: &str) -> Option<String> {
            let text = std::fs::read_to_string(self.path(script)).ok()?;
            let key = self.key(script);
            text.strip_prefix(&key).map(str::to_string)
        }

        pub fn put(&self, script: &str, out: &str) {
            if std::fs::create_dir_all(&self.dir).is_err() {
                return;
            }
            let path = self.path(script);
            let tmp = path.with_extension(format!("tmp{}", std::process::id()));
            let text = format!("{}{out}", self.key(script));
            if std::fs::write(&tmp, text).is_ok() {
                let _ = std::fs::rename(&tmp, &path);
            }
        }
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
            && !line.contains("cannot get value unless after")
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
            reason: "the solver couldn't decide in time".into(),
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
    fn cache_answers_only_their_own_script() {
        let dir = std::env::temp_dir().join(format!("usef-cache-test-{}", std::process::id()));
        let c = cache::Cache::at(dir.clone(), "Z3 version 4.13.0");
        assert_eq!(c.get("(check-sat)\n"), None);
        c.put("(check-sat)\n", "unsat\n");
        assert_eq!(c.get("(check-sat)\n").as_deref(), Some("unsat\n"));
        // another script, or another solver version, is never served it
        assert_eq!(c.get("(check-sat) \n"), None);
        let other = cache::Cache::at(dir.clone(), "Z3 version 4.14.0");
        assert_eq!(other.get("(check-sat)\n"), None);
        // an entry whose text isn't its script's is ignored
        for e in std::fs::read_dir(&dir).unwrap() {
            let path = e.unwrap().path();
            let text = std::fs::read_to_string(&path).unwrap();
            std::fs::write(&path, text.replace("(check-sat)", "(check-sat!)")).unwrap();
        }
        assert_eq!(c.get("(check-sat)\n"), None);
        let _ = std::fs::remove_dir_all(&dir);
    }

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
            assert!(std::env::var_os("USEF_REQUIRE_Z3").is_none(), "{e}");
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
