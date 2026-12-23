//! Lowering a small contract to the target-neutral IR.

use usef_codegen::ir::{IntRepr, Package, Type, TypeBody};

fn lower(src: &str) -> Package {
    let dir =
        std::env::temp_dir().join(format!("usef-codegen-{}-{}", std::process::id(), src.len()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("usef.toml"), "trust = []\n").unwrap();
    std::fs::write(dir.join("m.usef"), src).unwrap();
    let (project, diags) = usef_project::Project::load(&dir);
    assert!(diags.iter().all(|d| !d.is_error()), "{diags:?}");
    let checked = usef_check::check(&project);
    assert!(
        checked.diagnostics.iter().all(|d| !d.is_error()),
        "{:?}",
        checked.diagnostics
    );
    let source =
        |f: usef_span::FileId, s: usef_span::Span| project.files.get(f).slice(s).to_string();
    let (pkg, diags) = usef_codegen::lower(&checked.program, &source);
    assert!(diags.is_empty(), "{diags:?}");
    let _ = std::fs::remove_dir_all(&dir);
    pkg
}

fn base(pkg: &Package, name: &str) -> Type {
    let m = pkg.modules.iter().find(|m| m.name == "M").unwrap();
    match &m.types.iter().find(|t| t.name == name).unwrap().body {
        TypeBody::Refined { base, .. } => base.clone(),
        other => panic!("{name}: {other:?}"),
    }
}

#[test]
fn int_size_follows_the_declared_bounds() {
    let pkg = lower(
        "module M\n\n\
         pub type Small = Int { it >= 0 && it <= 1_000 }\n\
         pub type Edge  = Int { it >= -9_007_199_254_740_991 && it <= 9_007_199_254_740_991 }\n\
         pub type Huge  = Int { it >= 0 && it <= 9_007_199_254_740_992 }\n\
         pub type Open  = Int { it >= 0 }\n",
    );
    assert_eq!(base(&pkg, "Small"), Type::Int(IntRepr::Small));
    assert_eq!(base(&pkg, "Edge"), Type::Int(IntRepr::Small));
    assert_eq!(base(&pkg, "Huge"), Type::Int(IntRepr::Big));
    assert_eq!(base(&pkg, "Open"), Type::Int(IntRepr::Big));
}

#[test]
fn checks_keep_their_source_text() {
    let pkg = lower("module M\n\npub type Name = String { it.length > 0 }\n");
    let m = pkg.modules.iter().find(|m| m.name == "M").unwrap();
    let TypeBody::Refined { checks, .. } = &m.types[0].body else {
        panic!()
    };
    assert_eq!(checks[0].text, "it.length > 0");
}
