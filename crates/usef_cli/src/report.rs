//! How `usef verify` shows its results: one block per implementation file,
//! one line per action with an icon, then the details indented under it,
//! what is trusted, and a summary line. Colour only on a terminal (and not
//! with `NO_COLOR` set); the text is the same without it.

use std::io::{IsTerminal, Write};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use usef_verify::{Report, Verdict};

/// ANSI styling, or none.
#[derive(Clone, Copy)]
pub struct Style {
    on: bool,
}

impl Style {
    /// Colour when `out` is a terminal and `NO_COLOR` is unset.
    pub fn for_stream(terminal: bool) -> Style {
        let no_color = std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty());
        Style {
            on: terminal && !no_color,
        }
    }

    fn paint(&self, code: &str, text: &str) -> String {
        if self.on {
            format!("\x1b[{code}m{text}\x1b[0m")
        } else {
            text.to_string()
        }
    }
    pub fn bold(&self, t: &str) -> String {
        self.paint("1", t)
    }
    pub fn dim(&self, t: &str) -> String {
        self.paint("2", t)
    }
    pub fn green(&self, t: &str) -> String {
        self.paint("32", t)
    }
    pub fn red(&self, t: &str) -> String {
        self.paint("31", t)
    }
    pub fn yellow(&self, t: &str) -> String {
        self.paint("33", t)
    }
    pub fn cyan(&self, t: &str) -> String {
        self.paint("36", t)
    }
}

/// Counts for the summary line.
#[derive(Default)]
pub struct Tally {
    pub proven: usize,
    pub bounded: usize,
    pub broken: usize,
    pub unknown: usize,
    pub unverified: usize,
}

impl Tally {
    pub fn passed(&self) -> bool {
        self.broken == 0 && self.unknown == 0 && self.unverified == 0
    }
}

/// `1.2s`, `45s`, `2m05s`.
pub fn duration(d: Duration) -> String {
    let s = d.as_secs_f64();
    if s < 10.0 {
        format!("{s:.1}s")
    } else if s < 60.0 {
        format!("{s:.0}s")
    } else {
        let s = s.round() as u64;
        format!("{}m{:02}s", s / 60, s % 60)
    }
}

/// The heading for one implementation file.
pub fn file_heading(st: Style, file: &str) -> String {
    format!("\n{} {}\n", st.bold("▸"), st.bold(file))
}

/// One action's block: its line, then the details under it.
pub fn action(st: Style, r: &Report, width: usize, tally: &mut Tally) -> String {
    let mut out = String::new();
    let name = format!("{:width$}", r.name);
    let time = st.dim(&duration(r.elapsed));
    let line =
        |icon: String, what: String| format!("  {icon} {}  {what}  {time}\n", st.bold(&name));
    match &r.verdict {
        Verdict::Proven {
            bound,
            bounded,
            unexamined,
        } => {
            if bounded.is_empty() && unexamined.is_empty() {
                tally.proven += 1;
                out += &line(st.green("✓"), st.green("proven for every state"));
            } else {
                tally.proven += 1;
                tally.bounded += 1;
                out += &line(
                    st.yellow("✓"),
                    st.yellow(&format!("proven up to {bound} entries per collection")),
                );
                if !bounded.is_empty() {
                    out += &format!(
                        "      {}\n",
                        st.dim(&format!("only up to {bound} entries:"))
                    );
                    for u in bounded {
                        out += &format!("        · {u}\n");
                    }
                }
                if !unexamined.is_empty() {
                    out += &format!(
                        "      {}\n",
                        st.dim(&format!("not reached with up to {bound} entries:"))
                    );
                    for u in unexamined {
                        out += &format!("        · {u}\n");
                    }
                }
            }
        }
        Verdict::Counterexample { broken, trace } => {
            tally.broken += 1;
            out += &line(st.red("✗"), st.red("counterexample"));
            for x in broken {
                out += &format!("      {} {x}\n", st.red("breaks"));
            }
            if !trace.is_empty() {
                out += &format!("      {}\n", st.dim("how:"));
                for t in trace {
                    out += &format!("        {t}\n");
                }
            }
        }
        Verdict::Unknown { reason } => {
            tally.unknown += 1;
            out += &line(st.yellow("?"), st.yellow("unknown"));
            out += &format!("      {reason}\n");
        }
        Verdict::NotVerified { reason } => {
            tally.unverified += 1;
            out += &line(st.dim("–"), st.dim("not verified"));
            out += &format!("      {reason}\n");
        }
    }
    out
}

/// What the results take on trust, with the actions that rely on each.
pub fn trusted(st: Style, assumed: &[(String, Vec<String>)]) -> String {
    if assumed.is_empty() {
        return String::new();
    }
    let mut out = format!("\n{}\n", st.bold("Trusted, not proven"));
    for (a, ops) in assumed {
        out += &format!("  {} trust \"{a}\"\n", st.cyan("•"));
        out += &format!(
            "      {}\n",
            st.dim(&format!("relied on by {}", ops.join(", ")))
        );
    }
    out
}

/// The closing line: counts and the total time.
pub fn summary(st: Style, t: &Tally, failed_files: usize, took: Duration) -> String {
    let mut parts = vec![if t.bounded > 0 {
        st.green(&format!(
            "{} proven ({} up to a bound)",
            t.proven, t.bounded
        ))
    } else {
        st.green(&format!("{} proven", t.proven))
    }];
    let count = |n: usize, word: &str, paint: fn(&Style, &str) -> String| {
        let text = format!("{n} {word}");
        if n > 0 {
            paint(&st, &text)
        } else {
            st.dim(&text)
        }
    };
    parts.push(count(t.broken, "with a counterexample", Style::red));
    parts.push(count(
        t.unknown + failed_files,
        "unknown or unreadable",
        Style::yellow,
    ));
    parts.push(count(t.unverified, "not verified", Style::yellow));
    let verdict = if t.passed() && failed_files == 0 {
        st.green("✓ verified")
    } else {
        st.red("✗ not verified")
    };
    format!(
        "\n{}\n{verdict}  {}  {}\n",
        st.dim(&"─".repeat(48)),
        parts.join(&st.dim(" · ")),
        st.dim(&format!("in {}", duration(took)))
    )
}

/// Progress on stderr while an action is being checked, so a long run
/// never looks stuck: `⋯ Shop.place  5/14 paths  12s`, redrawn in place
/// (and every quarter second, so the clock keeps moving). Only on a
/// terminal; elsewhere it prints nothing.
pub fn progress(name: &str, done: usize, total: usize) {
    if !std::io::stderr().is_terminal() {
        return;
    }
    static TICKER: std::sync::Once = std::sync::Once::new();
    TICKER.call_once(|| {
        std::thread::spawn(|| {
            loop {
                std::thread::sleep(Duration::from_millis(250));
                let state = SHOWN.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(s) = &*state {
                    draw(s);
                }
            }
        });
    });
    let mut state = SHOWN.lock().unwrap_or_else(|e| e.into_inner());
    let since = match &*state {
        Some(s) if s.name == name => s.since,
        _ => Instant::now(),
    };
    if done >= total {
        *state = None;
        let mut err = std::io::stderr();
        let _ = write!(err, "\r\x1b[2K");
        let _ = err.flush();
    } else {
        let s = Shown {
            name: name.to_string(),
            done,
            total,
            since,
        };
        draw(&s);
        *state = Some(s);
    }
}

struct Shown {
    name: String,
    done: usize,
    total: usize,
    since: Instant,
}

static SHOWN: Mutex<Option<Shown>> = Mutex::new(None);

fn draw(s: &Shown) {
    let st = Style::for_stream(true);
    let mut err = std::io::stderr();
    let _ = write!(
        err,
        "\r\x1b[2K  {} {}  {}/{} paths  {}",
        st.cyan("⋯"),
        st.bold(&s.name),
        s.done,
        s.total,
        st.dim(&duration(s.since.elapsed()))
    );
    let _ = err.flush();
}
