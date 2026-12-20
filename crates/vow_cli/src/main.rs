//! The `vow` command line tool. It only wires the stages together; each
//! stage lives in its own crate.

use std::process::ExitCode;

use vow_diagnostics::{RenderOptions, render_all};
use vow_span::SourceFile;

const USAGE: &str = "usage: vow tokens <file.vow>";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, path] if cmd == "tokens" => tokens(path),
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
