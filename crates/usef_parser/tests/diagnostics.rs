//! Each rejected edge case gets its own code and a hint, and the parser
//! recovers after a mistake.

use std::path::Path;

use usef_span::SourceFile;

fn codes(src: &str) -> Vec<&'static str> {
    usef_parser::parse(src)
        .diagnostics
        .iter()
        .map(|d| d.code.0)
        .collect()
}

#[test]
fn rejected_edge_cases_have_specific_codes() {
    let expected = [
        ("c_trailing_lambda_newline", "P0011"),
        ("d_opt_refined", "P0003"),
        ("e_return_refined", "P0004"),
        ("h_chained_eq", "P0002"),
        ("j_upper_compare", "P0005"),
        ("k_variant_commas", "P0006"),
        ("l_unnamed_record_rule", "P0007"),
        ("m_list_literal", "P0008"),
        ("n_named_args", "P0009"),
        ("q_store_unqualified_place", "P0010"),
        ("s_leading_operator", "P0012"),
        ("t_leading_plus", "P0012"),
    ];
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/edge");
    for (name, code) in expected {
        let src = std::fs::read_to_string(dir.join(format!("{name}.usef"))).unwrap();
        let parsed = usef_parser::parse(&src);
        let first = parsed
            .diagnostics
            .first()
            .unwrap_or_else(|| panic!("{name}: no diagnostic"));
        assert_eq!(first.code.0, code, "{name}: {:?}", parsed.diagnostics);
        assert!(!first.notes.is_empty(), "{name}: no hint");
    }
}

#[test]
fn recovers_and_reports_every_bad_declaration() {
    let src = "rule a = x == y == z\nrule b = 1\nrule c = [1]\nrule d = 2\n";
    let parsed = usef_parser::parse(src);
    assert_eq!(codes(src), ["P0002", "P0008"]);
    let names: Vec<_> = parsed
        .file
        .decls
        .iter()
        .map(|d| match &d.kind {
            usef_syntax::ast::DeclKind::Rule(r) => r.name.text.clone(),
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(names, ["b", "d"]);
}

#[test]
fn recovers_inside_an_action_body() {
    let src =
        "action a() {\n  then { x == y == z }\n  needs { [] }\n  then { ok }\n}\nrule r = 1\n";
    assert_eq!(codes(src), ["P0002", "P0008"]);
    let parsed = usef_parser::parse(src);
    assert_eq!(parsed.file.decls.len(), 2);
}

#[test]
fn lexer_errors_are_not_reported_twice() {
    assert_eq!(codes("rule r = a & b\n"), ["L0001"]);
}

#[test]
fn missing_brace_points_at_the_end() {
    let src = "action a() {\n  then { ok }\n";
    let parsed = usef_parser::parse(src);
    assert_eq!(codes(src), ["P0001"]);
    assert!(
        parsed.diagnostics[0]
            .message
            .contains("the end of the file"),
        "{:?}",
        parsed.diagnostics
    );
}

#[test]
fn rendered_message_reads_well() {
    let file = SourceFile::new("t.usef", "rule r = a == b == c\n");
    let parsed = usef_parser::parse(file.text());
    let text = usef_diagnostics::render_all(&parsed.diagnostics, &file, Default::default());
    assert!(
        text.contains("[P0002] Error: comparisons do not chain"),
        "{text}"
    );
    assert!(text.contains("t.usef:1:17"), "{text}");
    assert!(text.contains("a == b && b == c"), "{text}");
}
