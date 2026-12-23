//! Diagnostics shared by every compiler stage.
//!
//! A stage reports problems as [`Diagnostic`] values; it never prints.
//! Rendering to text for a terminal happens once, at the edge, with
//! [`render`].

use std::fmt;

use ariadne::{Config, IndexType, Label as ALabel, Report, ReportKind, Source};
use usef_span::{FileId, SourceFile, SourceMap, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

/// A stable, searchable code for each kind of diagnostic, such as `L0001`.
/// The first letter names the stage: L lexer, P parser.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Code(pub &'static str);

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// A span with a short message pointing into the source.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Label {
    pub span: Span,
    pub message: String,
    pub primary: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: Code,
    pub message: String,
    pub labels: Vec<Label>,
    /// Extra lines shown under the source excerpt, such as a hint.
    pub notes: Vec<String>,
    /// The file the labels point into, when there is more than one file.
    pub file: Option<FileId>,
}

impl Diagnostic {
    pub fn error(code: Code, message: impl Into<String>) -> Self {
        Diagnostic {
            severity: Severity::Error,
            code,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
            file: None,
        }
    }

    /// A warning: reported, but it does not stop the build.
    pub fn warning(code: Code, message: impl Into<String>) -> Self {
        Diagnostic {
            severity: Severity::Warning,
            ..Diagnostic::error(code, message)
        }
    }

    /// Say which file the labels point into.
    pub fn in_file(mut self, file: FileId) -> Self {
        self.file = Some(file);
        self
    }

    /// The main place the problem is, with a short message.
    pub fn primary(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary: true,
        });
        self
    }

    /// A related place that helps explain the problem.
    pub fn secondary(mut self, span: Span, message: impl Into<String>) -> Self {
        self.labels.push(Label {
            span,
            message: message.into(),
            primary: false,
        });
        self
    }

    pub fn note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// The span of the first primary label, if any.
    pub fn primary_span(&self) -> Option<Span> {
        self.labels.iter().find(|l| l.primary).map(|l| l.span)
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

/// How rendered text should look.
#[derive(Clone, Copy, Debug, Default)]
pub struct RenderOptions {
    pub color: bool,
}

/// Render one diagnostic as readable text with a source excerpt.
pub fn render(diag: &Diagnostic, file: &SourceFile, opts: RenderOptions) -> String {
    let name = file.name().to_string();
    let anchor = diag
        .primary_span()
        .or_else(|| diag.labels.first().map(|l| l.span));
    let anchor = anchor.unwrap_or_default().range();
    let kind = match diag.severity {
        Severity::Error => ReportKind::Error,
        Severity::Warning => ReportKind::Warning,
        Severity::Note => ReportKind::Advice,
    };
    let mut report = Report::build(kind, (name.clone(), anchor))
        .with_config(
            Config::default()
                .with_color(opts.color)
                .with_index_type(IndexType::Byte),
        )
        .with_code(diag.code)
        .with_message(&diag.message);
    for (order, l) in diag.labels.iter().enumerate() {
        let order = if l.primary { 0 } else { order as i32 + 1 };
        report = report.with_label(
            ALabel::new((name.clone(), l.span.range()))
                .with_message(&l.message)
                .with_order(order),
        );
    }
    for n in &diag.notes {
        report = report.with_note(n);
    }
    let mut out = Vec::new();
    report
        .finish()
        .write((name, Source::from(file.text())), &mut out)
        .expect("writing to a Vec cannot fail");
    String::from_utf8(out).expect("ariadne writes UTF-8")
}

/// Render a diagnostic from a project, finding its file in `files`.
/// A diagnostic with no file is shown without a source excerpt.
pub fn render_in(diag: &Diagnostic, files: &SourceMap, opts: RenderOptions) -> String {
    match diag.file {
        Some(id) => render(diag, files.get(id), opts),
        None => {
            let mut s = format!(
                "[{}] {}: {}\n",
                diag.code,
                severity_word(diag.severity),
                diag.message
            );
            for n in &diag.notes {
                s.push_str(&format!("  Note: {n}\n"));
            }
            s
        }
    }
}

fn severity_word(s: Severity) -> &'static str {
    match s {
        Severity::Error => "Error",
        Severity::Warning => "Warning",
        Severity::Note => "Advice",
    }
}

/// Render many diagnostics, one after another.
pub fn render_all(diags: &[Diagnostic], file: &SourceFile, opts: RenderOptions) -> String {
    diags.iter().map(|d| render(d, file, opts)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_code_message_and_excerpt() {
        let file = SourceFile::new("t.usef", "rule r = a ~ b\n");
        let d = Diagnostic::error(Code("L0001"), "unexpected character `~`")
            .primary(Span::new(11, 12), "not part of any Usef token");
        let text = render(&d, &file, RenderOptions::default());
        assert!(text.contains("[L0001]"), "{text}");
        assert!(text.contains("unexpected character `~`"), "{text}");
        assert!(text.contains("t.usef:1:12"), "{text}");
        assert!(text.contains("not part of any Usef token"), "{text}");
    }
}
