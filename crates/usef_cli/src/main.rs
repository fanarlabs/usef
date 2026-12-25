//! The `usef` command line tool. It only wires the stages together; each
//! stage lives in its own crate.

use std::process::ExitCode;

mod report;

use usef_diagnostics::{RenderOptions, render_all, render_in};
use usef_span::SourceFile;

const USAGE: &str = "usage:
  usef check <folder>          check a project: every .usef file and usef.toml
  usef check <file.usef>...     report syntax problems in each file
  usef obligations <folder>    list what the verifier must prove
  usef consistency <folder>    ask Z3 whether the contracts can all hold
      [--bound N]             the most entries in each collection (default 3)
  usef gen ts <folder> <out>   generate TypeScript into the out folder
  usef facts <folder>          run each trusted fact on every case or on
                              samples (needs node 22.7 or later)
  usef verify <folder> <impl.ts>...
                              prove an implementation keeps the contracts
      [--bound N]             the most entries per collection when a path
                              can only be checked up to a size (default 3)
      [--bounded]             skip the proof for every size
      [--only NAME]           verify only the operation with this name
  usef smt <folder> <Module.name> [relaxed|pooled|full] [--bound N]
                              print the solver queries about one declaration
  usef parse <file.usef>        print the syntax tree
  usef tokens <file.usef>       print the tokens after layout";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, path] if cmd == "tokens" => tokens(path),
        [cmd, path] if cmd == "parse" => parse(path),
        [cmd, path] if cmd == "check" && std::path::Path::new(path).is_dir() => {
            check_project(path, false)
        }
        [cmd, path] if cmd == "obligations" => check_project(path, true),
        [cmd, path] if cmd == "consistency" => consistency(path, 3),
        [cmd, path, flag, n] if cmd == "consistency" && flag == "--bound" => match n.parse() {
            Ok(n) if n > 0 => consistency(path, n),
            _ => {
                eprintln!("error: --bound takes a positive number");
                ExitCode::from(2)
            }
        },
        [cmd, target, path, out] if cmd == "gen" && target == "ts" => gen_ts(path, out),
        [cmd, path] if cmd == "facts" => facts(path),
        [cmd, path, rest @ ..] if cmd == "verify" && !rest.is_empty() => verify(path, rest),
        [cmd, path, name] if cmd == "smt" => smt(path, name, "relaxed", 3),
        [cmd, path, name, mode] if cmd == "smt" => smt(path, name, mode, 3),
        [cmd, path, name, mode, flag, n] if cmd == "smt" && flag == "--bound" => match n.parse() {
            Ok(n) if n > 0 => smt(path, name, mode, n),
            _ => {
                eprintln!("error: --bound takes a positive number");
                ExitCode::from(2)
            }
        },
        [cmd, paths @ ..] if cmd == "check" && !paths.is_empty() => check(paths),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn read(path: &str) -> Result<SourceFile, ExitCode> {
    match std::fs::read_to_string(path) {
        Ok(text) => Ok(SourceFile::new(path, text)),
        Err(e) => {
            eprintln!("error: cannot read {path}: {e}");
            Err(ExitCode::from(2))
        }
    }
}

/// Print the tokens of a file after layout, one per line.
fn tokens(path: &str) -> ExitCode {
    let file = match read(path) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let lexed = usef_syntax::tokenize(file.text());
    print!("{}", usef_syntax::dump_tokens(&file, &lexed.tokens));
    if lexed.diagnostics.is_empty() {
        return ExitCode::SUCCESS;
    }
    let color = std::io::IsTerminal::is_terminal(&std::io::stderr());
    eprint!(
        "{}",
        render_all(&lexed.diagnostics, &file, RenderOptions { color })
    );
    ExitCode::FAILURE
}

fn color() -> bool {
    std::io::IsTerminal::is_terminal(&std::io::stderr())
}

/// Print the syntax tree, or the problems if there are any.
fn parse(path: &str) -> ExitCode {
    let file = match read(path) {
        Ok(f) => f,
        Err(code) => return code,
    };
    let parsed = usef_parser::parse(file.text());
    if parsed.has_errors() {
        eprint!(
            "{}",
            render_all(&parsed.diagnostics, &file, RenderOptions { color: color() })
        );
        return ExitCode::FAILURE;
    }
    print!("{}", usef_syntax::sexpr::file(&parsed.file));
    ExitCode::SUCCESS
}

/// Report the problems in each file.
fn check(paths: &[String]) -> ExitCode {
    let mut failed = 0;
    for path in paths {
        let file = match read(path) {
            Ok(f) => f,
            Err(code) => return code,
        };
        let parsed = usef_parser::parse(file.text());
        if parsed.has_errors() {
            failed += 1;
            eprint!(
                "{}",
                render_all(&parsed.diagnostics, &file, RenderOptions { color: color() })
            );
        }
    }
    if failed == 0 {
        eprintln!("ok: {} file(s)", paths.len());
        ExitCode::SUCCESS
    } else {
        eprintln!("{failed} of {} file(s) have problems", paths.len());
        ExitCode::FAILURE
    }
}

/// Check a whole project folder. With `obligations`, also list every
/// proof obligation the checker handed to the verifier.
fn check_project(path: &str, obligations: bool) -> ExitCode {
    let root = std::path::Path::new(path);
    if !root.is_dir() {
        eprintln!("error: {path} is not a folder");
        return ExitCode::from(2);
    }
    let (project, mut diags) = usef_project::Project::load(root);
    let checked = usef_check::check(&project);
    diags.extend(checked.diagnostics.iter().cloned());
    let opts = RenderOptions { color: color() };
    for d in &diags {
        eprint!("{}", render_in(d, &project.files, opts));
    }
    if obligations {
        let program = &checked.program;
        for m in program.modules.iter().filter(|m| !m.is_std) {
            let file = project.files.get(m.file);
            for o in &m.obligations {
                let at = file.line_col(o.span.start);
                let def = program.qualified_name(o.def);
                let kind = match &o.kind {
                    usef_hir::ObligationKind::Fits(t) => {
                        format!("fits {}", usef_check::show_ty(program, t))
                    }
                    k => k.to_string(),
                };
                println!(
                    "{}:{}:{}  {def}  `{}` {kind}",
                    file.name(),
                    at.line,
                    at.col,
                    file.slice(o.span)
                );
            }
        }
    }
    let errors = diags.iter().filter(|d| d.is_error()).count();
    let files = project.units.iter().filter(|u| !u.is_std).count();
    if errors == 0 {
        eprintln!("ok: {files} file(s)");
        ExitCode::SUCCESS
    } else {
        eprintln!("{errors} problem(s) in {files} file(s)");
        ExitCode::FAILURE
    }
}

/// Load and check a project, printing any problems. `None` if it has
/// errors, so nothing later should run.
fn load_checked(path: &str) -> Option<(usef_project::Project, usef_check::Checked)> {
    let root = std::path::Path::new(path);
    if !root.is_dir() {
        eprintln!("error: {path} is not a folder");
        return None;
    }
    let (project, mut diags) = usef_project::Project::load(root);
    let checked = usef_check::check(&project);
    diags.extend(checked.diagnostics.iter().cloned());
    let opts = RenderOptions { color: color() };
    for d in &diags {
        eprint!("{}", render_in(d, &project.files, opts));
    }
    if diags.iter().any(|d| d.is_error()) {
        eprintln!("fix the problems above first");
        return None;
    }
    Some((project, checked))
}

fn describe(p: &usef_hir::Program, q: &usef_logic::Question) -> String {
    use usef_logic::Question as Q;
    match q {
        Q::RulesHold(m) => format!("the rules of {} can hold together", p.module(*m).name),
        Q::ActionSucceeds(a) => format!("{} can succeed", p.qualified_name(*a)),
        Q::FailsLineFires(a, i) => {
            format!("fails line {} of {} can fire", i + 1, p.qualified_name(*a))
        }
        Q::LemmaFalse(l) => format!("lemma {} holds", p.qualified_name(*l)),
        Q::SizeAbove(f, n) => format!("what {} returns holds at most {n}", p.qualified_name(*f)),
        Q::StoreLoses(d) => format!("the store line of {} loses nothing", stored(p, *d)),
        Q::StoreMisfits(d) => format!("the place of {} can hold what is stored", stored(p, *d)),
    }
}

/// The state a store line stores, as `Todos.todos`.
fn stored(p: &usef_hir::Program, d: usef_hir::DefId) -> String {
    match &p.def(d).kind {
        usef_hir::DefKind::Store(s) => p.qualified_name(s.state),
        _ => p.qualified_name(d),
    }
}

/// Ask the solver every consistency question of the project.
fn consistency(path: &str, bound: usize) -> ExitCode {
    use usef_diagnostics::{Code, Diagnostic};
    use usef_logic::Question as Q;
    use usef_logic::Verdict;
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let solver = usef_solver::Solver::z3(std::time::Duration::from_secs(10));
    if let Err(e) = solver.version() {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let p = &checked.program;
    let queries = usef_logic::consistency(p, usef_logic::Options { bound });
    let opts = RenderOptions { color: color() };
    let (mut ok, mut problems, mut unknown) = (0, 0, 0);
    // an example with one entry per collection is as real as any, and far
    // quicker to find: ask that first, then the full bound for the rest
    let mut verdicts: Vec<Option<Verdict>> = vec![None; queries.len()];
    if bound > 1 {
        let small = usef_logic::consistency(p, usef_logic::Options { bound: 1 });
        if small.len() == queries.len() {
            let all: Vec<usize> = (0..small.len()).collect();
            let vs = match answer(&small, &all, &solver) {
                Ok(x) => x,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            for (i, v) in vs.into_iter().enumerate() {
                if matches!(v, Verdict::Example | Verdict::Proven) {
                    verdicts[i] = Some(v);
                }
            }
        }
    }
    let rest: Vec<usize> = (0..queries.len())
        .filter(|&i| verdicts[i].is_none())
        .collect();
    match answer(&queries, &rest, &solver) {
        Ok(vs) => {
            for (i, v) in rest.iter().zip(vs) {
                verdicts[*i] = Some(v);
            }
        }
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    }
    let mut verdicts: Vec<Verdict> = verdicts.into_iter().map(|v| v.expect("answered")).collect();
    // a "no" that used a lemma as a hint only counts if the lemma is proven
    if let Err(e) = usef_logic::reask(&queries, &mut verdicts, &solver) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    // size bounds: the smallest one proven, per result
    let mut sizes: Vec<(usef_hir::DefId, u64)> = Vec::new();
    let mut asked = 0;
    for (q, verdict) in queries.iter().zip(verdicts) {
        let what = describe(p, &q.question);
        if let Q::SizeAbove(f, n) = &q.question {
            asked += 1;
            if verdict == Verdict::Proven && !sizes.iter().any(|(g, _)| g == f) {
                sizes.push((*f, *n));
            }
            continue;
        }
        if let Q::StoreLoses(_) | Q::StoreMisfits(_) = &q.question {
            // only a proof for every state settles these
            match verdict {
                Verdict::Proven => ok += 1,
                Verdict::NoExample { .. } => {
                    unknown += 1;
                    println!(
                        "unknown: {what}: no counterexample with up to {bound} entries in each collection, but not proven for every state"
                    );
                }
                Verdict::Unknown { reason } => {
                    unknown += 1;
                    println!("unknown: {what}: {reason}");
                }
                Verdict::Example => {
                    problems += 1;
                    let (code, message, note) = if matches!(q.question, Q::StoreLoses(_)) {
                        (
                            Code("S0006"),
                            "this store line can lose something: two different states are stored as the same value",
                            "every part of the state must be readable back from what is stored; a part a rule pins down (such as an id equal to its key) need not be stored twice",
                        )
                    } else {
                        (
                            Code("S0007"),
                            "the place can't always hold what this store line stores",
                            "the type of the place says what it can hold, such as one row for each key",
                        )
                    };
                    let d = Diagnostic::error(code, message)
                        .in_file(p.module(q.module).file)
                        .primary(q.span, "a counterexample exists")
                        .note(note);
                    eprint!("{}", render_in(&d, &project.files, opts));
                }
            }
            continue;
        }
        if let Q::LemmaFalse(l) = &q.question {
            // the question is whether the lemma can be false
            match verdict {
                Verdict::Proven => ok += 1,
                Verdict::NoExample { .. } => {
                    unknown += 1;
                    println!(
                        "unknown: {what}: no counterexample with up to {bound} entries in each collection, but not proven for every state"
                    );
                }
                Verdict::Unknown { reason } => {
                    unknown += 1;
                    println!("unknown: {what}: {reason}");
                }
                Verdict::Example => {
                    problems += 1;
                    let d = Diagnostic::error(
                        Code("S0004"),
                        format!("lemma `{}` doesn't follow from the contract", p.def(*l).name),
                    )
                    .in_file(p.module(q.module).file)
                    .primary(q.span, "a counterexample exists")
                    .note("a lemma without `trust` is proven, never assumed; fix it, or the contract it should follow from");
                    eprint!("{}", render_in(&d, &project.files, opts));
                }
            }
            continue;
        }
        match verdict {
            Verdict::Example => ok += 1,
            Verdict::Unknown { reason } => {
                unknown += 1;
                println!("unknown: {what}: {reason}");
            }
            Verdict::NoExample { .. } | Verdict::Proven => {
                let core = match verdict {
                    Verdict::NoExample { core } => core,
                    _ => Vec::new(),
                };
                problems += 1;
                let file = p.module(q.module).file;
                let (code, message) = match &q.question {
                    Q::RulesHold(m) => (
                        Code("S0001"),
                        format!("the rules of {} can never all hold", p.module(*m).name),
                    ),
                    Q::ActionSucceeds(a) => (
                        Code("S0002"),
                        format!("`{}` can never succeed", p.def(*a).name),
                    ),
                    Q::FailsLineFires(..) => (
                        Code("S0003"),
                        "this `fails` line can never fire".to_string(),
                    ),
                    Q::LemmaFalse(_) | Q::SizeAbove(..) | Q::StoreLoses(_) | Q::StoreMisfits(_) => {
                        continue;
                    }
                };
                let mut d = match q.question {
                    Q::FailsLineFires(..) => Diagnostic::warning(code, message),
                    _ => Diagnostic::error(code, message),
                }
                .in_file(file)
                .primary(q.span, "here");
                let mut elsewhere = Vec::new();
                for l in &core {
                    if l.module == q.module {
                        if l.span != q.span {
                            d = d.secondary(l.span, l.text.clone());
                        }
                    } else {
                        let f = project.files.get(p.module(l.module).file);
                        let at = f.line_col(l.span.start);
                        elsewhere.push(format!("{} ({}:{})", l.text, f.name(), at.line));
                    }
                }
                if !elsewhere.is_empty() {
                    d = d.note(format!("together with {}", elsewhere.join(", ")));
                }
                d = d.note(format!(
                    "no example exists with up to {bound} entries in each collection"
                ));
                eprint!("{}", render_in(&d, &project.files, opts));
            }
        }
    }
    for g in &p.size_goals {
        let name = p.qualified_name(g.def);
        if let Some((_, n)) = sizes.iter().find(|(f, _)| *f == g.def) {
            ok += 1;
            println!("ok: what {name} returns holds at most {n}, proven from the rules");
        } else {
            problems += 1;
            let d = Diagnostic::error(Code("S0005"), format!("no size bound proven: {}", g.at))
                .in_file(p.module(g.def.module).file)
                .primary(g.span, "a collection that crosses the door needs a size bound")
                .note("write one on the type, such as `List<Todo> { it.size <= 100 }`, or a rule that caps how many there can be");
            eprint!("{}", render_in(&d, &project.files, opts));
        }
    }
    eprintln!(
        "{} question(s): {ok} ok, {problems} problem(s), {unknown} unknown",
        queries.len() - asked + p.size_goals.len()
    );
    if problems == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Answer the questions at `which`.
fn answer(
    queries: &[usef_logic::Query],
    which: &[usize],
    solver: &usef_solver::Solver,
) -> Result<Vec<usef_logic::Verdict>, usef_solver::NotFound> {
    which.iter().map(|&i| queries[i].solve(solver)).collect()
}

/// Print the queries about one module (`Todos`) or declaration
/// (`Todos.add`), for looking at what the solver is asked.
fn smt(path: &str, name: &str, mode: &str, bound: usize) -> ExitCode {
    use usef_logic::Question as Q;
    let Some((_, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let p = &checked.program;
    let mut found = false;
    for q in usef_logic::consistency(p, usef_logic::Options { bound }) {
        let subject = match &q.question {
            Q::RulesHold(m) => p.module(*m).name.clone(),
            Q::ActionSucceeds(a)
            | Q::FailsLineFires(a, _)
            | Q::LemmaFalse(a)
            | Q::SizeAbove(a, _) => p.qualified_name(*a),
            // a store line goes by the state it stores
            Q::StoreLoses(d) | Q::StoreMisfits(d) => match &p.def(*d).kind {
                usef_hir::DefKind::Store(st) => p.qualified_name(st.state),
                _ => p.qualified_name(*d),
            },
        };
        if subject != name {
            continue;
        }
        found = true;
        println!("; {}", describe(p, &q.question));
        for (i, l) in q.labels.iter().enumerate() {
            println!(";   a{i}: {}", l.text);
        }
        for a in &q.approx {
            println!(";   loose: {a}");
        }
        println!(
            "{}",
            match mode {
                "pooled" => &q.pooled_script,
                "full" => &q.full_script,
                "proof" => q.proof_script.as_deref().unwrap_or("; no proof script"),
                _ => &q.script,
            }
        );
    }
    if found {
        ExitCode::SUCCESS
    } else {
        eprintln!("error: no module or action named {name}");
        ExitCode::from(2)
    }
}

/// Generate TypeScript for a project into a folder.
fn gen_ts(path: &str, out: &str) -> ExitCode {
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let source = |file: usef_span::FileId, span: usef_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let (pkg, diags) = usef_codegen::lower(&checked.program, &source);
    if !diags.is_empty() {
        let opts = RenderOptions { color: color() };
        for d in &diags {
            eprint!("{}", render_in(d, &project.files, opts));
        }
        return ExitCode::FAILURE;
    }
    let files = match usef_codegen_ts::generate(&pkg) {
        Ok(f) => f,
        Err(errors) => {
            for e in errors {
                eprintln!("error: {e}");
            }
            return ExitCode::FAILURE;
        }
    };
    let root = std::path::Path::new(out);
    for f in &files {
        let dest = root.join(&f.path);
        if let Some(dir) = dest.parent()
            && let Err(e) = std::fs::create_dir_all(dir)
        {
            eprintln!("error: cannot create {}: {e}", dir.display());
            return ExitCode::from(2);
        }
        if let Err(e) = std::fs::write(&dest, &f.text) {
            eprintln!("error: cannot write {}: {e}", dest.display());
            return ExitCode::from(2);
        }
    }
    eprintln!("wrote {} file(s) to {out}", files.len());
    ExitCode::SUCCESS
}

/// Run every trusted fact the build can run, and list the ones it can't.
fn facts(path: &str) -> ExitCode {
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let source = |file: usef_span::FileId, span: usef_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let (pkg, diags) = usef_codegen::lower(&checked.program, &source);
    if !diags.is_empty() {
        let opts = RenderOptions { color: color() };
        for d in &diags {
            eprint!("{}", render_in(d, &project.files, opts));
        }
        return ExitCode::FAILURE;
    }
    let mut files = match usef_codegen_ts::generate(&pkg) {
        Ok(f) => f,
        Err(errors) => {
            for e in errors {
                eprintln!("error: {e}");
            }
            return ExitCode::FAILURE;
        }
    };
    let main = usef_codegen_ts::facts_main(&pkg);
    let mut runs: Vec<(String, String, String, String)> = Vec::new();
    if let Some(main) = main {
        files.push(main);
        let dir = std::env::temp_dir().join(format!("usef-facts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for f in &files {
            let dest = dir.join(&f.path);
            // node runs the .ts files themselves, so imports name them
            let text = f.text.replace(".js\";", ".ts\";");
            let wrote = dest
                .parent()
                .map_or(Ok(()), std::fs::create_dir_all)
                .and_then(|()| std::fs::write(&dest, text));
            if let Err(e) = wrote {
                eprintln!("error: cannot write {}: {e}", dest.display());
                return ExitCode::from(2);
            }
        }
        let out = std::process::Command::new("node")
            .args(["--experimental-transform-types", "--no-warnings"])
            .arg(dir.join("facts-main.ts"))
            .output();
        let _ = std::fs::remove_dir_all(&dir);
        let out = match out {
            Ok(o) if o.status.success() => o,
            Ok(o) => {
                eprintln!(
                    "error: running the facts failed:\n{}",
                    String::from_utf8_lossy(&o.stderr)
                );
                return ExitCode::from(2);
            }
            Err(e) => {
                eprintln!("error: cannot run node (22.7 or later is needed): {e}");
                return ExitCode::from(2);
            }
        };
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let mut p = line.splitn(4, '\t').map(str::to_string);
            let (Some(name), Some(mode), Some(ran), failed) =
                (p.next(), p.next(), p.next(), p.next())
            else {
                continue;
            };
            runs.push((name, mode, ran, failed.unwrap_or_default()));
        }
    }
    let (mut every, mut sampled, mut failed, mut trusted) = (0, 0, 0, 0);
    for m in &pkg.modules {
        for f in &m.facts {
            let name = format!("{}.{}", m.name, f.name);
            match &f.body {
                Err(why) => {
                    trusted += 1;
                    println!("trusted: {name}: \"{}\" (not run: {why})", f.reason);
                }
                Ok(_) if f.provider => {
                    trusted += 1;
                    println!(
                        "trusted: {name}: \"{}\" (a test to run against a provider: `{}.providerFacts(api)`)",
                        f.reason, m.name
                    );
                }
                Ok(_) => match runs.iter().find(|r| r.0 == name) {
                    Some((_, _, _, at)) if !at.is_empty() => {
                        failed += 1;
                        println!("FAILED: {name} at {at}");
                    }
                    Some((_, mode, ran, _)) => {
                        let ran = thousands(ran);
                        if mode == "every" {
                            every += 1;
                            println!("tested: {name} (every case: {ran} inputs)");
                        } else {
                            sampled += 1;
                            println!("tested: {name} (samples: {ran} inputs)");
                        }
                    }
                    None => {
                        failed += 1;
                        println!("FAILED: {name} did not run");
                    }
                },
            }
        }
    }
    println!(
        "\n{every} tested on every case, {sampled} tested on samples, {failed} failed, {trusted} trusted"
    );
    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `1234567` → `1,234,567`.
fn thousands(n: &str) -> String {
    let mut out = String::new();
    for (i, c) in n.chars().enumerate() {
        if i > 0 && (n.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// Prove each implementation file against the project's contracts.
fn verify(path: &str, rest: &[String]) -> ExitCode {
    let mut bound = 3;
    let mut bounded_only = false;
    let mut only: Option<&'static str> = None;
    let mut files = Vec::new();
    let mut it = rest.iter();
    while let Some(a) = it.next() {
        if a == "--bounded" {
            bounded_only = true;
        } else if a == "--only" {
            match it.next() {
                Some(name) => only = Some(String::leak(name.clone())),
                None => {
                    eprintln!("error: --only takes the name of an operation");
                    return ExitCode::from(2);
                }
            }
        } else if a == "--bound" {
            match it.next().and_then(|n| n.parse().ok()) {
                Some(n) if n > 0 => bound = n,
                _ => {
                    eprintln!("error: --bound takes a positive number");
                    return ExitCode::from(2);
                }
            }
        } else {
            files.push(a.clone());
        }
    }
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let contract = |file: usef_span::FileId, span: usef_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let solver = usef_solver::Solver::z3(std::time::Duration::from_secs(20));
    if let Err(e) = solver.version() {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let opts = RenderOptions { color: color() };
    let st = report::Style::for_stream(std::io::IsTerminal::is_terminal(&std::io::stdout()));
    let started = std::time::Instant::now();
    let mut sources = usef_span::SourceMap::new();
    let mut tally = report::Tally::default();
    // implementation files that could not be read or checked
    let mut failed = 0;
    // each assumption the results take on trust, and the operations that do
    let mut assumed: Vec<(String, Vec<String>)> = Vec::new();
    for f in &files {
        let text = match std::fs::read_to_string(f) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("error: cannot read {f}: {e}");
                return ExitCode::from(2);
            }
        };
        let id = sources.add(SourceFile::new(f.clone(), text.clone()));
        let (imp, diags) = usef_verify_ts::parse(id, &text);
        for d in &diags {
            eprint!("{}", render_in(d, &sources, opts));
        }
        let Some(imp) = imp else {
            failed += 1;
            continue;
        };
        if diags.iter().any(|d| d.is_error()) {
            failed += 1;
            continue;
        }
        let result = usef_verify::verify(
            &checked.program,
            &imp,
            &text,
            &contract,
            &solver,
            usef_verify::Options {
                bound,
                unbounded: !bounded_only,
                progress: Some(report::progress),
                only,
                retries: true,
            },
        );
        let (reports, diags) = match result {
            Ok(r) => r,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        };
        for d in &diags {
            eprint!("{}", render_in(d, &sources, opts));
            failed += 1;
        }
        let width = reports
            .iter()
            .map(|r| r.name.chars().count())
            .max()
            .unwrap_or(0);
        print!("{}", report::file_heading(st, f));
        for r in &reports {
            for a in &r.assumes {
                match assumed.iter_mut().find(|(x, _)| x == a) {
                    Some((_, ops)) => ops.push(r.name.clone()),
                    None => assumed.push((a.clone(), vec![r.name.clone()])),
                }
            }
            print!("{}", report::action(st, r, width, &mut tally));
        }
    }
    // not proven by anything: the results hold only if these do
    print!("{}", report::trusted(st, &assumed));
    print!("{}", report::summary(st, &tally, failed, started.elapsed()));
    // anything short of a proof is not a pass
    if tally.passed() && failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
