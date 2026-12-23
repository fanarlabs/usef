//! Loading a project: its `usef.toml`, its `.usef` files and the Std
//! modules that ship with the compiler.
//!
//! Std modules are ordinary Usef source, embedded here, so they are parsed
//! and checked by exactly the same rules as a project's own modules.

use std::path::{Path, PathBuf};

use usef_diagnostics::{Code, Diagnostic};
use usef_span::{FileId, SourceFile, SourceMap, Span};
use usef_syntax::ast::File;

pub const CONFIG_INVALID: Code = Code("V0001");
pub const READ_FAILED: Code = Code("V0002");

/// The Std modules: (path, file name, source).
pub const STD_MODULES: &[(&str, &str, &str)] = &[
    (
        "Std/Number",
        "std/number.usef",
        include_str!("../std/number.usef"),
    ),
    (
        "Std/Text",
        "std/text.usef",
        include_str!("../std/text.usef"),
    ),
    (
        "Std/Money",
        "std/money.usef",
        include_str!("../std/money.usef"),
    ),
];

/// One parsed `.usef` file.
#[derive(Debug)]
pub struct Unit {
    pub file: FileId,
    /// The folders above the file, relative to the project root, joined
    /// with `/`: `""` for a file at the root, `"Std"` for Std modules. A
    /// module's path is this folder followed by the module's name.
    pub folder: String,
    pub ast: File,
    pub is_std: bool,
}

/// The project's `usef.toml`.
#[derive(Debug, Default)]
pub struct Config {
    /// Every module the project trusts, as written in `trust = [...]`.
    pub trust: Vec<String>,
    /// The config file, when there is one, for diagnostics.
    pub file: Option<FileId>,
}

impl Config {
    pub fn trusts(&self, module_path: &str) -> bool {
        self.trust.iter().any(|t| t == module_path)
    }
}

#[derive(Debug)]
pub struct Project {
    pub root: Option<PathBuf>,
    pub files: SourceMap,
    pub units: Vec<Unit>,
    pub config: Config,
}

impl Project {
    /// A project with only the Std modules.
    fn empty(root: Option<PathBuf>) -> (Project, Vec<Diagnostic>) {
        let mut p = Project {
            root,
            files: SourceMap::new(),
            units: Vec::new(),
            config: Config::default(),
        };
        let mut diags = Vec::new();
        for (_, name, src) in STD_MODULES {
            diags.extend(p.add_source(name, src, "Std", true));
        }
        (p, diags)
    }

    /// Parse one source file into the project.
    pub fn add_source(
        &mut self,
        name: &str,
        text: &str,
        folder: &str,
        is_std: bool,
    ) -> Vec<Diagnostic> {
        let file = self.files.add(SourceFile::new(name, text));
        let parsed = usef_parser::parse(text);
        self.units.push(Unit {
            file,
            folder: folder.to_string(),
            ast: parsed.file,
            is_std,
        });
        parsed
            .diagnostics
            .into_iter()
            .map(|d| d.in_file(file))
            .collect()
    }

    /// Build a project from sources in memory, as tests do. Each source is
    /// `(relative path, text)`; `config` is the text of `usef.toml`.
    pub fn from_sources(
        sources: &[(&str, &str)],
        config: Option<&str>,
    ) -> (Project, Vec<Diagnostic>) {
        let (mut p, mut diags) = Project::empty(None);
        for (path, text) in sources {
            diags.extend(p.add_source(path, text, &folder_of(Path::new(path)), false));
        }
        if let Some(text) = config {
            diags.extend(p.set_config("usef.toml", text));
        }
        (p, diags)
    }

    /// Load every `.usef` file under `root`, and `root/usef.toml`.
    pub fn load(root: &Path) -> (Project, Vec<Diagnostic>) {
        let (mut p, mut diags) = Project::empty(Some(root.to_path_buf()));
        let mut paths = Vec::new();
        collect_usef_files(root, root, &mut paths, &mut diags);
        paths.sort();
        for rel in paths {
            let full = root.join(&rel);
            match std::fs::read_to_string(&full) {
                Ok(text) => {
                    let name = rel.to_string_lossy().replace('\\', "/");
                    diags.extend(p.add_source(&name, &text, &folder_of(&rel), false));
                }
                Err(e) => diags.push(Diagnostic::error(
                    READ_FAILED,
                    format!("cannot read {}: {e}", full.display()),
                )),
            }
        }
        let config = root.join("usef.toml");
        // no usef.toml: nothing is trusted
        if let Ok(text) = std::fs::read_to_string(&config) {
            diags.extend(p.set_config("usef.toml", &text));
        }
        (p, diags)
    }

    fn set_config(&mut self, name: &str, text: &str) -> Vec<Diagnostic> {
        let file = self.files.add(SourceFile::new(name, text));
        self.config.file = Some(file);
        let whole = Span::new(0, text.len());
        let table: toml::Table = match text.parse() {
            Ok(t) => t,
            Err(e) => {
                let span = e.span().map(|r| Span::new(r.start, r.end)).unwrap_or(whole);
                return vec![
                    Diagnostic::error(CONFIG_INVALID, "usef.toml is not valid TOML")
                        .primary(span, e.message().to_string())
                        .in_file(file),
                ];
            }
        };
        let mut diags = Vec::new();
        for (key, value) in &table {
            match (key.as_str(), value) {
                ("trust", toml::Value::Array(items)) => {
                    for item in items {
                        match item {
                            toml::Value::String(s) => self.config.trust.push(s.clone()),
                            _ => diags.push(
                                Diagnostic::error(CONFIG_INVALID, "every entry of `trust` is a module path in quotes")
                                    .primary(whole, "in this file")
                                    .note("for example `trust = [\"Std/Text\", \"Postgres\"]`")
                                    .in_file(file),
                            ),
                        }
                    }
                }
                ("trust", _) => diags.push(
                    Diagnostic::error(CONFIG_INVALID, "`trust` is a list of the modules this project trusts")
                        .primary(whole, "in this file")
                        .note("for example `trust = [\"Std/Text\", \"Postgres\"]`; `trust = []` trusts nothing")
                        .in_file(file),
                ),
                (other, _) => diags.push(
                    Diagnostic::error(CONFIG_INVALID, format!("unknown setting `{other}` in usef.toml"))
                        .primary(whole, "in this file")
                        .note("the only setting is `trust`")
                        .in_file(file),
                ),
            }
        }
        diags
    }
}

/// `a/b/c.usef` → `a/b`.
fn folder_of(rel: &Path) -> String {
    rel.parent()
        .map(|p| {
            p.components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/")
        })
        .unwrap_or_default()
}

fn collect_usef_files(
    root: &Path,
    dir: &Path,
    out: &mut Vec<PathBuf>,
    diags: &mut Vec<Diagnostic>,
) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) => {
            diags.push(Diagnostic::error(
                READ_FAILED,
                format!("cannot read {}: {e}", dir.display()),
            ));
            return;
        }
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let hidden = name.to_string_lossy().starts_with('.');
        if path.is_dir() {
            if !hidden && name != "target" && name != "node_modules" {
                collect_usef_files(root, &path, out, diags);
            }
        } else if path.extension().is_some_and(|e| e == "usef") {
            out.push(path.strip_prefix(root).unwrap_or(&path).to_path_buf());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn std_modules_parse_cleanly() {
        let (p, diags) = Project::from_sources(&[], None);
        assert!(diags.is_empty(), "{diags:?}");
        assert_eq!(p.units.len(), STD_MODULES.len());
    }

    #[test]
    fn reads_the_trust_list() {
        let (p, diags) = Project::from_sources(&[], Some("trust = [\"Std/Text\", \"Clock\"]"));
        assert!(diags.is_empty(), "{diags:?}");
        assert!(p.config.trusts("Clock"));
        assert!(!p.config.trusts("Postgres"));
    }

    #[test]
    fn old_boolean_trust_is_an_error() {
        let (_, diags) = Project::from_sources(&[], Some("trust = false"));
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("list"));
    }

    #[test]
    fn folders_come_from_paths() {
        assert_eq!(folder_of(Path::new("todos.usef")), "");
        assert_eq!(
            folder_of(Path::new("Acme/Billing/invoices.usef")),
            "Acme/Billing"
        );
    }
}
