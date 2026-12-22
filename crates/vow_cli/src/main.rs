//! The `vow` command line tool. It only wires the stages together; each
//! stage lives in its own crate.

use std::process::ExitCode;

use vow_diagnostics::{RenderOptions, render_all, render_in};
use vow_span::SourceFile;

const USAGE: &str = "usage:
  vow check <folder>          check a project: every .vow file and vow.toml
  vow check <file.vow>...     report syntax problems in each file
  vow obligations <folder>    list what the verifier must prove
  vow consistency <folder>    ask Z3 whether the contracts can all hold
      [--bound N]             the most entries in each collection (default 3)
  vow gen ts <folder> <out>   generate TypeScript into the out folder
  vow facts <folder>          run each trusted fact on every case or on
                              samples (needs node 22.7 or later)
  vow verify <folder> <impl.ts>...
                              prove an implementation keeps the contracts
      [--bound N]             the most entries per collection when a path
                              can only be checked up to a size (default 3)
      [--bounded]             skip the proof for every size
  vow smt <folder> <Module.name> [relaxed|pooled|full] [--bound N]
                              print the solver queries about one declaration
  vow parse <file.vow>        print the syntax tree
  vow tokens <file.vow>       print the tokens after layout";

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
    let lexed = vow_syntax::tokenize(file.text());
    print!("{}", vow_syntax::dump_tokens(&file, &lexed.tokens));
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
    let parsed = vow_parser::parse(file.text());
    if parsed.has_errors() {
        eprint!(
            "{}",
            render_all(&parsed.diagnostics, &file, RenderOptions { color: color() })
        );
        return ExitCode::FAILURE;
    }
    print!("{}", vow_syntax::sexpr::file(&parsed.file));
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
        let parsed = vow_parser::parse(file.text());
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
    let (project, mut diags) = vow_project::Project::load(root);
    let checked = vow_check::check(&project);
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
                    vow_hir::ObligationKind::Fits(t) => {
                        format!("fits {}", vow_check::show_ty(program, t))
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
fn load_checked(path: &str) -> Option<(vow_project::Project, vow_check::Checked)> {
    let root = std::path::Path::new(path);
    if !root.is_dir() {
        eprintln!("error: {path} is not a folder");
        return None;
    }
    let (project, mut diags) = vow_project::Project::load(root);
    let checked = vow_check::check(&project);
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

fn describe(p: &vow_hir::Program, q: &vow_logic::Question) -> String {
    use vow_logic::Question as Q;
    match q {
        Q::RulesHold(m) => format!("the rules of {} can hold together", p.module(*m).name),
        Q::ActionSucceeds(a) => format!("{} can succeed", p.qualified_name(*a)),
        Q::FailsLineFires(a, i) => {
            format!("fails line {} of {} can fire", i + 1, p.qualified_name(*a))
        }
        Q::LemmaFalse(l) => format!("lemma {} holds", p.qualified_name(*l)),
        Q::SizeAbove(f, n) => format!("what {} returns holds at most {n}", p.qualified_name(*f)),
    }
}

/// Ask the solver every consistency question of the project.
fn consistency(path: &str, bound: usize) -> ExitCode {
    use vow_diagnostics::{Code, Diagnostic};
    use vow_logic::Question as Q;
    use vow_logic::Verdict;
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let solver = vow_solver::Solver::z3(std::time::Duration::from_secs(10));
    if let Err(e) = solver.version() {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let p = &checked.program;
    let queries = vow_logic::consistency(p, vow_logic::Options { bound });
    let opts = RenderOptions { color: color() };
    let (mut ok, mut problems, mut unknown) = (0, 0, 0);
    // an example with one entry per collection is as real as any, and far
    // quicker to find: ask that first, then the full bound for the rest
    let mut verdicts: Vec<Option<Verdict>> = vec![None; queries.len()];
    let mut real = vec![false; queries.len()];
    if bound > 1 {
        let small = vow_logic::consistency(p, vow_logic::Options { bound: 1 });
        if small.len() == queries.len() {
            let all: Vec<usize> = (0..small.len()).collect();
            let (vs, rs) = match answer(p, &small, &all, &solver) {
                Ok(x) => x,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            for (i, (v, r)) in vs.into_iter().zip(rs).enumerate() {
                if matches!(v, Verdict::Example | Verdict::Proven) {
                    verdicts[i] = Some(v);
                    real[i] = r;
                }
            }
        }
    }
    let rest: Vec<usize> = (0..queries.len())
        .filter(|&i| verdicts[i].is_none())
        .collect();
    match answer(p, &queries, &rest, &solver) {
        Ok((vs, rs)) => {
            for ((i, v), r) in rest.iter().zip(vs).zip(rs) {
                verdicts[*i] = Some(v);
                real[*i] = r;
            }
        }
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    }
    let verdicts: Vec<Verdict> = verdicts.into_iter().map(|v| v.expect("answered")).collect();
    // size bounds: the smallest one proven, per result
    let mut sizes: Vec<(vow_hir::DefId, u64)> = Vec::new();
    let mut asked = 0;
    for ((q, verdict), real) in queries.iter().zip(verdicts).zip(real) {
        let what = describe(p, &q.question);
        if let Q::SizeAbove(f, n) = &q.question {
            asked += 1;
            if verdict == Verdict::Proven && !sizes.iter().any(|(g, _)| g == f) {
                sizes.push((*f, *n));
            }
            continue;
        }
        if real {
            if q.witness.as_ref().is_some_and(|w| w.calls.is_empty()) {
                println!("ok: {what}: a real example, its decimals checked exactly");
            } else {
                println!(
                    "ok: {what}: a real example, from the real results of Std's text functions"
                );
            }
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
                    Q::LemmaFalse(_) | Q::SizeAbove(..) => continue,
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

/// Answer the questions at `which`: the solver first, then, for what is
/// still unknown, an example from the real results of Std's text
/// functions. Each verdict comes with whether it is such a real example.
fn answer(
    p: &vow_hir::Program,
    queries: &[vow_logic::Query],
    which: &[usize],
    solver: &vow_solver::Solver,
) -> Result<(Vec<vow_logic::Verdict>, Vec<bool>), vow_solver::NotFound> {
    use vow_logic::Verdict;
    let mut verdicts = Vec::new();
    for &i in which {
        verdicts.push(queries[i].solve(solver)?);
    }
    let mut real = vec![false; which.len()];
    // what is still unknown may have an example that only calls Std's
    // text functions on strings whose real results are known
    let undecided: Vec<usize> = (0..which.len())
        .filter(|&k| {
            matches!(verdicts[k], Verdict::Unknown { .. }) && queries[which[k]].witness.is_some()
        })
        .collect();
    if !undecided.is_empty() {
        match real_table(
            p,
            undecided
                .iter()
                .filter_map(|&k| queries[which[k]].witness.as_ref()),
        ) {
            Ok(table) => {
                for &k in &undecided {
                    if queries[which[k]].solve_real(solver, &table)? {
                        verdicts[k] = Verdict::Example;
                        real[k] = true;
                    }
                }
            }
            Err(e) => {
                eprintln!("note: no real results to try ({e})");
                // a question that calls no text function needs no table
                for &k in &undecided {
                    let q = &queries[which[k]];
                    if q.witness.as_ref().is_some_and(|w| w.calls.is_empty())
                        && q.solve_real(solver, &[])?
                    {
                        verdicts[k] = Verdict::Example;
                        real[k] = true;
                    }
                }
            }
        }
    }
    Ok((verdicts, real))
}

/// Print the queries about one module (`Todos`) or declaration
/// (`Todos.add`), for looking at what the solver is asked.
fn smt(path: &str, name: &str, mode: &str, bound: usize) -> ExitCode {
    use vow_logic::Question as Q;
    let Some((_, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let p = &checked.program;
    let mut found = false;
    for q in vow_logic::consistency(p, vow_logic::Options { bound }) {
        let subject = match &q.question {
            Q::RulesHold(m) => p.module(*m).name.clone(),
            Q::ActionSucceeds(a)
            | Q::FailsLineFires(a, _)
            | Q::LemmaFalse(a)
            | Q::SizeAbove(a, _) => p.qualified_name(*a),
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
    let source = |file: vow_span::FileId, span: vow_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let (pkg, diags) = vow_codegen::lower(&checked.program, &source);
    if !diags.is_empty() {
        let opts = RenderOptions { color: color() };
        for d in &diags {
            eprint!("{}", render_in(d, &project.files, opts));
        }
        return ExitCode::FAILURE;
    }
    let files = match vow_codegen_ts::generate(&pkg) {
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

/// The real results of Std's text functions on the candidate strings,
/// run with node on the runtime the build ships (see `vow_logic::real`).
fn real_table<'w>(
    p: &vow_hir::Program,
    witnesses: impl IntoIterator<Item = &'w vow_logic::real::Witness>,
) -> Result<Vec<vow_logic::real::Call>, String> {
    use vow_logic::real::{self, Kind, Value};
    let fns = real::real_functions(p);
    let (mut texts, ints) = real::candidates(p, witnesses, std::time::Duration::from_secs(2));
    let mut table: Vec<real::Call> = Vec::new();
    // twice: the second time on what the first returned, too
    for round in 0..2 {
        let jobs = real::jobs(&fns, &texts, &ints);
        let jobs: Vec<_> = jobs
            .into_iter()
            .filter(|(f, args)| !table.iter().any(|c| &c.fun == f && &c.args == args))
            .collect();
        let results = run_real(&jobs)?;
        for ((fun, args), result) in jobs.into_iter().zip(results) {
            let Some(result) = result else { continue };
            let kind = fns.iter().find(|f| f.name == fun).map(|f| f.result);
            let fits = matches!(
                (&result, kind),
                (Value::Text(_), Some(Kind::Text))
                    | (Value::Int(_), Some(Kind::Int))
                    | (Value::Bool(_), Some(Kind::Bool))
            );
            if fits {
                table.push(real::Call { fun, args, result });
            }
        }
        if round == 0 {
            let more: std::collections::BTreeSet<String> = table
                .iter()
                .filter_map(|c| match &c.result {
                    Value::Text(s) if !texts.contains(s) => Some(s.clone()),
                    _ => None,
                })
                .collect();
            if more.is_empty() {
                break;
            }
            texts.extend(more);
        }
    }
    Ok(table)
}

/// Calls each Std function with node: `None` where it threw.
fn run_real(
    jobs: &[(String, Vec<vow_logic::real::Value>)],
) -> Result<Vec<Option<vow_logic::real::Value>>, String> {
    use vow_logic::real::Value;
    const EVAL: &str = r#"import * as $ from "./runtime.ts";
import { readFileSync } from "node:fs";
const dec = (x: string): unknown =>
  x.startsWith("t:")
    ? String.fromCodePoint(...x.slice(2).split(",").filter((h) => h !== "").map((h) => parseInt(h, 16)))
    : x.startsWith("i:")
      ? BigInt(x.slice(2))
      : x === "b:1";
const enc = (v: unknown): string =>
  typeof v === "string"
    ? "t:" + [...v].map((c) => c.codePointAt(0)!.toString(16)).join(",")
    : typeof v === "bigint" || typeof v === "number"
      ? "i:" + String(v)
      : typeof v === "boolean"
        ? "b:" + (v ? "1" : "0")
        : "x:";
const out: string[] = [];
for (const line of readFileSync(process.argv[2]!, "utf8").split("\n")) {
  if (line === "") continue;
  const [fun, ...args] = line.split("\t");
  const [m, f] = fun!.split(".");
  try {
    out.push(enc((($.Std as any)[m!][f!] as (...a: unknown[]) => unknown)(...args.map(dec))));
  } catch {
    out.push("x:");
  }
}
process.stdout.write(out.join("\n") + "\n");
"#;
    let enc = |v: &Value| match v {
        Value::Text(s) => format!(
            "t:{}",
            s.chars()
                .map(|c| format!("{:x}", c as u32))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Value::Int(n) => format!("i:{n}"),
        Value::Bool(b) => format!("b:{}", u8::from(*b)),
    };
    let dec = |x: &str| -> Option<Value> {
        if let Some(t) = x.strip_prefix("t:") {
            let s: Option<String> = t
                .split(',')
                .filter(|h| !h.is_empty())
                .map(|h| u32::from_str_radix(h, 16).ok().and_then(char::from_u32))
                .collect();
            s.map(Value::Text)
        } else if let Some(n) = x.strip_prefix("i:") {
            n.parse().ok().map(Value::Int)
        } else {
            x.strip_prefix("b:").map(|b| Value::Bool(b == "1"))
        }
    };
    let dir = std::env::temp_dir().join(format!("vow-real-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let mut input = String::new();
    for (f, args) in jobs {
        input.push_str(f);
        for a in args {
            input.push('\t');
            input.push_str(&enc(a));
        }
        input.push('\n');
    }
    let wrote = std::fs::create_dir_all(&dir)
        .and_then(|()| std::fs::write(dir.join("runtime.ts"), vow_codegen_ts::RUNTIME))
        .and_then(|()| std::fs::write(dir.join("eval.ts"), EVAL))
        .and_then(|()| std::fs::write(dir.join("jobs.txt"), input));
    if let Err(e) = wrote {
        return Err(format!("cannot write {}: {e}", dir.display()));
    }
    let out = std::process::Command::new("node")
        .args(["--experimental-transform-types", "--no-warnings"])
        .arg(dir.join("eval.ts"))
        .arg(dir.join("jobs.txt"))
        .output();
    let _ = std::fs::remove_dir_all(&dir);
    let out = match out {
        Ok(o) if o.status.success() => o,
        Ok(o) => return Err(String::from_utf8_lossy(&o.stderr).into_owned()),
        Err(e) => return Err(format!("cannot run node (22.7 or later is needed): {e}")),
    };
    let lines: Vec<Option<Value>> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(dec)
        .collect();
    if lines.len() != jobs.len() {
        return Err("node answered a different number of calls".into());
    }
    Ok(lines)
}

/// Run every trusted fact the build can run, and list the ones it can't.
fn facts(path: &str) -> ExitCode {
    let Some((project, checked)) = load_checked(path) else {
        return ExitCode::FAILURE;
    };
    let source = |file: vow_span::FileId, span: vow_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let (pkg, diags) = vow_codegen::lower(&checked.program, &source);
    if !diags.is_empty() {
        let opts = RenderOptions { color: color() };
        for d in &diags {
            eprint!("{}", render_in(d, &project.files, opts));
        }
        return ExitCode::FAILURE;
    }
    let mut files = match vow_codegen_ts::generate(&pkg) {
        Ok(f) => f,
        Err(errors) => {
            for e in errors {
                eprintln!("error: {e}");
            }
            return ExitCode::FAILURE;
        }
    };
    let main = vow_codegen_ts::facts_main(&pkg);
    let mut runs: Vec<(String, String, String, String)> = Vec::new();
    if let Some(main) = main {
        files.push(main);
        let dir = std::env::temp_dir().join(format!("vow-facts-{}", std::process::id()));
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
    use vow_verify::Verdict;
    let mut bound = 3;
    let mut bounded_only = false;
    let mut files = Vec::new();
    let mut it = rest.iter();
    while let Some(a) = it.next() {
        if a == "--bounded" {
            bounded_only = true;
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
    let contract = |file: vow_span::FileId, span: vow_span::Span| {
        project.files.get(file).slice(span).to_string()
    };
    let solver = vow_solver::Solver::z3(std::time::Duration::from_secs(20));
    if let Err(e) = solver.version() {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let opts = RenderOptions { color: color() };
    let mut sources = vow_span::SourceMap::new();
    let (mut proven, mut broken, mut other, mut unverified) = (0, 0, 0, 0);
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
        let (imp, diags) = vow_verify_ts::parse(id, &text);
        for d in &diags {
            eprint!("{}", render_in(d, &sources, opts));
        }
        let Some(imp) = imp else {
            other += 1;
            continue;
        };
        if diags.iter().any(|d| d.is_error()) {
            other += 1;
            continue;
        }
        let result = vow_verify::verify(
            &checked.program,
            &imp,
            &text,
            &contract,
            &solver,
            vow_verify::Options {
                bound,
                unbounded: !bounded_only,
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
            other += 1;
        }
        for r in &reports {
            for a in &r.assumes {
                match assumed.iter_mut().find(|(x, _)| x == a) {
                    Some((_, ops)) => ops.push(r.name.clone()),
                    None => assumed.push((a.clone(), vec![r.name.clone()])),
                }
            }
            match &r.verdict {
                Verdict::Proven {
                    bound,
                    bounded,
                    unexamined,
                } => {
                    let states = if bounded.is_empty() && unexamined.is_empty() {
                        "every state".to_string()
                    } else {
                        format!("every state with up to {bound} entries per collection")
                    };
                    proven += 1;
                    println!("proven: {} ({states})", r.name);
                    for u in bounded {
                        println!("  only up to {bound} entries: {u}");
                    }
                    for u in unexamined {
                        println!("  not reached with up to {bound} entries: {u}");
                    }
                }
                Verdict::Counterexample { broken: b, trace } => {
                    broken += 1;
                    println!("counterexample: {}", r.name);
                    for x in b {
                        println!("  breaks: {x}");
                    }
                    for t in trace {
                        println!("    {t}");
                    }
                }
                Verdict::Unknown { reason } => {
                    other += 1;
                    println!("unknown: {}: {reason}", r.name);
                }
                Verdict::NotVerified { reason } => {
                    unverified += 1;
                    println!("not verified: {}: {reason}", r.name);
                }
            }
        }
    }
    if !assumed.is_empty() {
        // not proven by anything: the results hold only if these do
        println!("trusted, not proven:");
        for (a, ops) in &assumed {
            println!("  trust \"{a}\" ({})", ops.join(", "));
        }
    }
    println!(
        "{proven} proven, {broken} with a counterexample, {other} unknown or unreadable, {unverified} not verified"
    );
    // anything short of a proof is not a pass
    if broken > 0 || other > 0 || unverified > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
