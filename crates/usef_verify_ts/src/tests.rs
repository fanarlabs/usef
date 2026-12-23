use super::*;

fn read(src: &str) -> (Option<Impl>, Vec<Diagnostic>) {
    parse(FileId(0), src)
}

#[test]
fn reads_the_todo_implementation() {
    let src = include_str!("../../../tests/codegen/todo/impl/todos.ts");
    let (i, d) = read(src);
    assert!(d.is_empty(), "{d:?}");
    let i = i.unwrap();
    assert_eq!(i.module, "Todos");
    assert!(i.imports.contains(&("$".into(), "runtime".into())));
    assert!(i.imports.contains(&("Todos".into(), "todos".into())));
    let names: Vec<&str> = i.methods.iter().map(|m| m.name.as_str()).collect();
    assert_eq!(
        names,
        ["mine", "add", "complete", "remove", "purge", "restore"]
    );
    let add = &i.methods[1];
    assert_eq!(add.params, ["ctx", "title"]);
    assert!(matches!(add.body[1].kind, StmtKind::If { .. }));
    let StmtKind::Loop(body) = &add.body[4].kind else {
        panic!("{:?}", add.body[4]);
    };
    let StmtKind::Let {
        name, ty: Some(ty), ..
    } = &body[2].kind
    else {
        panic!("{:?}", body[2]);
    };
    assert_eq!(name, "todo");
    assert_eq!(ty.path, ["Todos", "Todo"]);
    assert!(matches!(body.last().unwrap().kind, StmtKind::If { .. }));
    let StmtKind::If { then, .. } = &body.last().unwrap().kind else {
        unreachable!()
    };
    assert!(matches!(then[0].kind, StmtKind::Throw(_)));
}

#[test]
fn rejects_what_it_does_not_read() {
    let src = r#"
import * as Todos from "./todos.js";
export const impl: Todos.Api = {
  async add(ctx, title) {
    for (let i = 0; i < 3; i++) {}
    try { return 1; } catch (e) {}
    let n = 0;
    n += 1;
    return `x${n}`;
  },
};
"#;
    let (_, d) = read(src);
    let msgs: Vec<String> = d.iter().map(|d| d.message.clone()).collect();
    assert_eq!(d.len(), 4, "{msgs:?}");
    assert!(d.iter().all(|d| d.code == UNSUPPORTED));
    assert!(msgs[0].contains("loops other than"));
    assert!(msgs[1].contains("catching exceptions"));
    assert!(msgs[2].contains("compound assignment"));
    assert!(msgs[3].contains("template strings"));
}

#[test]
fn reports_syntax_errors_and_missing_impl() {
    let (_, d) = read("const x = ;");
    assert_eq!(d[0].code, SYNTAX);
    let (_, d) = read("import * as $ from './runtime.js';\n");
    assert_eq!(d[0].code, NO_IMPL);
}
