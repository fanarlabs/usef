use usef_span::SourceFile;
use usef_syntax::{TokenKind as T, tokenize};

fn kinds(src: &str) -> Vec<T> {
    let lexed = tokenize(src);
    assert!(lexed.diagnostics.is_empty(), "{:?}", lexed.diagnostics);
    lexed.tokens.iter().map(|t| t.kind).collect()
}

#[test]
fn generic_needs_touching_upper_name() {
    assert_eq!(kinds("Map<K>"), [T::UName, T::LAngle, T::UName, T::RAngle]);
    assert_eq!(kinds("Max <k"), [T::UName, T::Lt, T::Name]);
    assert_eq!(kinds("a<b"), [T::Name, T::Lt, T::Name]);
}

#[test]
fn generic_after_fn_and_lemma_names() {
    assert_eq!(
        kinds("fn f<T>"),
        [T::KwFn, T::Name, T::LAngle, T::UName, T::RAngle]
    );
    assert_eq!(
        kinds("lemma l <T>"),
        [T::KwLemma, T::Name, T::LAngle, T::UName, T::RAngle]
    );
}

#[test]
fn ge_closing_type_args_splits() {
    assert_eq!(
        kinds("Set<Id>= x"),
        [T::UName, T::LAngle, T::UName, T::RAngle, T::Eq, T::Name]
    );
}

#[test]
fn line_breaks_inside_parens_are_dropped() {
    assert_eq!(
        kinds("f(a,\n b)"),
        [T::Name, T::LParen, T::Name, T::Comma, T::Name, T::RParen]
    );
}

#[test]
fn only_a_trailing_operator_continues_a_line() {
    assert_eq!(kinds("a &&\n  b"), [T::Name, T::AndAnd, T::Name]);
    assert_eq!(
        kinds("a\n  && b"),
        [T::Name, T::Newline, T::AndAnd, T::Name]
    );
    assert_eq!(kinds("a\n-b"), [T::Name, T::Newline, T::Minus, T::Name]);
    // method chains may start the next line
    assert_eq!(kinds("a\n  .b"), [T::Name, T::Dot, T::Name]);
}

#[test]
fn comment_lines_count_as_blank_lines() {
    assert_eq!(kinds("a\n  // note\n  .b"), [T::Name, T::Dot, T::Name]);
    assert_eq!(kinds("a\n// note\n\nb"), [T::Name, T::Newline, T::Name]);
}

#[test]
fn line_break_inside_braces_is_kept() {
    assert_eq!(
        kinds("{\n a\n b\n}"),
        [T::LBrace, T::Name, T::Newline, T::Name, T::RBrace]
    );
}

#[test]
fn not_in_needs_word_boundary() {
    assert_eq!(kinds("a !in b"), [T::Name, T::NotIn, T::Name]);
    assert_eq!(kinds("!inner"), [T::Bang, T::Name]);
}

#[test]
fn numbers_and_members() {
    assert_eq!(kinds("1.minute"), [T::Number, T::Dot, T::Name]);
    assert_eq!(kinds("1_000.5"), [T::Number]);
}

#[test]
fn comments_and_keywords() {
    assert_eq!(
        kinds("// hi\nrule r = it // tail"),
        [T::KwRule, T::Name, T::Eq, T::KwIt]
    );
    assert_eq!(kinds("index"), [T::Name]);
}

#[test]
fn bad_character_is_reported_and_skipped() {
    let lexed = tokenize("rule r = a & b");
    assert_eq!(lexed.diagnostics.len(), 1);
    let d = &lexed.diagnostics[0];
    assert_eq!(d.code.0, "L0001");
    assert!(d.notes[0].contains("&&"));
    let k: Vec<_> = lexed.tokens.iter().map(|t| t.kind).collect();
    assert_eq!(k, [T::KwRule, T::Name, T::Eq, T::Name, T::Error, T::Name]);
}

#[test]
fn unterminated_string_is_reported() {
    let src = "rule r = \"abc\nrule s = 1";
    let lexed = tokenize(src);
    assert_eq!(lexed.diagnostics.len(), 1);
    assert_eq!(lexed.diagnostics[0].code.0, "L0002");
    // lexing carries on with the next line
    assert!(lexed.tokens.iter().any(|t| t.kind == T::Number));
}

#[test]
fn nul_in_string_is_reported() {
    let lexed = tokenize("rule r = \"a\0b\"");
    assert_eq!(lexed.diagnostics.len(), 1);
    assert_eq!(lexed.diagnostics[0].code.0, "L0003");
}

#[test]
fn diagnostic_renders_with_position() {
    let file = SourceFile::new("x.usef", "rule r = a ; b\n");
    let lexed = tokenize(file.text());
    let text = usef_diagnostics::render_all(&lexed.diagnostics, &file, Default::default());
    assert!(text.contains("x.usef:1:12"), "{text}");
    assert!(text.contains("line breaks, not `;`"), "{text}");
}
