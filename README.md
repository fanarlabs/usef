# Vow

Compiler and verifier for Vow, a behaviour-first contract language. ("Vow" is a working name.)

## Layout

A Cargo workspace with one crate per compiler stage. A stage depends only on the stages before it.

| Crate | What it does |
|---|---|
| `vow_span` | Source files, byte spans, line and column lookup |
| `vow_diagnostics` | The shared error type and readable rendering (ariadne) |
| `vow_syntax` | Tokens, the lexer, the layout rules and the syntax tree |
| `vow_parser` | Recursive-descent parser with error recovery and specific diagnostics |
| `vow_project` | Loads a project: its `.vow` files, `vow.toml`, and the Std modules (Vow source embedded from `crates/vow_project/std/`) |
| `vow_hir` | The checked program: every name resolved, every expression typed, and the proof obligations for the verifier |
| `vow_check` | The type checker: names, `use` lists, types, actions, stores, systems and trust |
| `vow_cli` | The `vow` command; wiring only |

Planned, in build-plan order: `vow_logic` (logic core), `vow_codegen` (TypeScript + Effect), `vow_verify` (verifier).

### The type checker

`vow_check` runs in phases, one file each: `collect` (modules, names, `use` lines), `decls` (signatures, then function bodies, refinements, rules and lemmas), `actions` (locals, slots, errors against fails, changes against then, call locals), `stores`, `systems` and `trust`. `types` resolves written types and decides how one type fits another; `expr` and `builtins` type expressions.

Narrowing is by proof, as the spec says: where a value fits only if the verifier proves something (it isn't null, it meets a refinement, a divisor isn't zero, it is a given variant), the checker records a proof obligation instead of an error. `vow obligations <folder>` lists them.

## Tests

    cargo test --workspace

`tests/corpus/` holds every example from the spec and the standard library doc (all must parse). `tests/edge/` holds edge cases (see `tests/reference/README.md` for which must be rejected). `tests/reference/` holds the frozen v0.3 grammar and the Python reference parser. For each `.vow` file, the `.tokens` file is the reference token stream and the `.tree` file is the reference syntax tree (or `REJECT`). The Rust lexer and parser must reproduce both exactly. To regenerate them (Python 3, `pip install lark`):

    python3 tests/reference/dump_tokens.py tests/corpus/*.vow tests/edge/*.vow
    python3 tests/reference/dump_tree.py tests/corpus/*.vow tests/edge/*.vow

`tests/projects/todo/` is the spec's complete example; it must check with no problems.

## Diagnostic codes

`L` codes come from the lexer (`crates/vow_syntax/src/lexer.rs`), `P` codes from the parser (`crates/vow_parser/src/codes.rs`), `V` codes from project loading (`crates/vow_project/src/lib.rs`) and `C` codes from the type checker (`crates/vow_check/src/codes.rs`). Common mistakes, such as chained comparisons or a lambda on the next line, have their own code and a hint.

## Try it

    cargo run -p vow_cli -- check tests/projects/todo
    cargo run -p vow_cli -- obligations tests/projects/todo
    cargo run -p vow_cli -- check tests/corpus/*.vow
    cargo run -p vow_cli -- parse tests/corpus/spec-13.vow
    cargo run -p vow_cli -- tokens tests/corpus/spec-13.vow
