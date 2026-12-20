# Vow

Compiler and verifier for Vow, a behaviour-first contract language. ("Vow" is a working name.)

## Layout

A Cargo workspace with one crate per compiler stage. A stage depends only on the stages before it.

| Crate | What it does |
|---|---|
| `vow_span` | Source files, byte spans, line and column lookup |
| `vow_diagnostics` | The shared error type and readable rendering (ariadne) |
| `vow_syntax` | Tokens, the lexer, the layout rules, and (soon) the syntax tree |
| `vow_parser` | Recursive-descent parser with error recovery (next) |
| `vow_cli` | The `vow` command; wiring only |

Planned, in build-plan order: `vow_types` (type checker), `vow_logic` (logic core), `vow_codegen` (TypeScript + Effect), `vow_verify` (verifier).

## Tests

    cargo test --workspace

`tests/corpus/` holds every example from the spec and the standard library doc (all must parse). `tests/edge/` holds edge cases (see `tests/reference/README.md` for which must be rejected). `tests/reference/` holds the frozen v0.3 grammar and the Python reference parser. Each `.tokens` file is that parser's token stream for the matching `.vow` file, and the Rust lexer must reproduce it exactly. To regenerate them (Python 3, `pip install lark`):

    python3 tests/reference/dump_tokens.py tests/corpus/*.vow tests/edge/*.vow

## Try it

    cargo run -p vow_cli -- tokens tests/corpus/spec-13.vow
