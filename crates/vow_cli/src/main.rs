//! The `vow` command line tool. It only wires the stages together; each
//! stage lives in its own crate.

use std::process::ExitCode;

use vow_diagnostics::{RenderOptions, render_all};
use vow_span::SourceFile;

const USAGE: &str = "usage:
  vow check <file.vow>...   report problems in each file
  vow parse <file.vow>      print the syntax tree
  vow tokens <file.vow>     print the tokens after layout";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, path] if cmd == "tokens" => tokens(path),
        [cmd, path] if cmd == "parse" => parse(path),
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
