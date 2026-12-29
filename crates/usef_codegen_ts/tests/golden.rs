//! Golden files: the TypeScript generated for each sample project is checked
//! in under `tests/codegen/<project>/ts/`. Run with `USEF_UPDATE_GOLDEN=1` to
//! rewrite them after an intended change, then review the diff.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn generate(project: &str) -> Vec<usef_codegen_ts::File> {
    let dir = root().join("tests/projects").join(project);
    let (loaded, diags) = usef_project::Project::load(&dir);
    assert!(
        diags.iter().all(|d| !d.is_error()),
        "{project}: load errors: {diags:?}"
    );
    let checked = usef_check::check(&loaded);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{project}: check errors: {:?}",
        checked.diagnostics
    );
    let source = |file: usef_span::FileId, span: usef_span::Span| {
        loaded.files.get(file).slice(span).to_string()
    };
    let (pkg, diags) = usef_codegen::lower(&checked.program, &source);
    assert!(diags.is_empty(), "{project}: lowering errors: {diags:?}");
    usef_codegen_ts::generate(&pkg).unwrap_or_else(|e| panic!("{project}: {e:?}"))
}

fn files_under(dir: &Path, base: &Path, out: &mut BTreeSet<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            files_under(&p, base, out);
        } else {
            out.insert(
                p.strip_prefix(base)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/"),
            );
        }
    }
}

fn golden(project: &str) {
    let files = generate(project);
    let dir = root().join("tests/codegen").join(project).join("ts");
    let update = std::env::var_os("USEF_UPDATE_GOLDEN").is_some();
    if update {
        let _ = std::fs::remove_dir_all(&dir);
        for f in &files {
            let dest = dir.join(&f.path);
            std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
            std::fs::write(&dest, &f.text).unwrap();
        }
        return;
    }
    let mut on_disk = BTreeSet::new();
    files_under(&dir, &dir, &mut on_disk);
    let made: BTreeSet<String> = files.iter().map(|f| f.path.clone()).collect();
    assert_eq!(
        made, on_disk,
        "{project}: generated file set differs (USEF_UPDATE_GOLDEN=1 to update)"
    );
    for f in &files {
        let want = std::fs::read_to_string(dir.join(&f.path)).unwrap();
        assert!(
            want == f.text,
            "{project}: {} differs from the golden file (USEF_UPDATE_GOLDEN=1 to update)",
            f.path
        );
    }
}

#[test]
fn todo() {
    golden("todo");
}

#[test]
fn shop() {
    golden("shop");
}

#[test]
fn tips() {
    golden("tips");
}

#[test]
fn library() {
    golden("library");
}

#[test]
fn booking() {
    golden("booking");
}

#[test]
fn tickets() {
    golden("tickets");
}

#[test]
fn trips() {
    golden("trips");
}

#[test]
fn output_is_deterministic() {
    let a = generate("shop");
    let b = generate("shop");
    assert!(
        a.iter()
            .zip(&b)
            .all(|(x, y)| x.path == y.path && x.text == y.text)
    );
}
