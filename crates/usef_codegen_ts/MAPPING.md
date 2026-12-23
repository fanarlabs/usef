# How a contract becomes TypeScript

`usef gen ts <folder> <out>` reads the checked program, lowers it to the target-neutral IR in `usef_codegen`, and prints that IR as TypeScript. The output is plain TypeScript: no framework, no npm dependencies, no globals. It typechecks under `strict`, `noUncheckedIndexedAccess` and `exactOptionalPropertyTypes`.

## Files

| Output | What it holds |
|---|---|
| `runtime.ts` | `Result`, brands, `Decimal`, text and collection helpers, the input parsers and their `wire` writers, `Defect` and `stored`, and the Std functions that have no body |
| `<module>.ts` | One per contract module (and per Std module a project reaches, under `std/`): its types, checks, errors, pure functions, its store blocks' conversions and `Api` |
| `<system>.ts` | One per system: its door, which parses raw input and calls the implementation |

## Types

| Contract | TypeScript |
|---|---|
| `Bool`, `String` | `boolean`, `string` (lengths and order count code points, not UTF-16 units) |
| `Int` | `number` when the type's own refinement keeps it within ±(2^53 − 1), otherwise `bigint` |
| `Decimal` | the runtime's exact `Decimal` (scaled bigint); division keeps 34 places, half-even |
| `Id`, `Time`, `Duration` | branded `string`, and branded milliseconds as `number` |
| `T?` | `T \| null` |
| `List<T>`, `Set<T>`, `Map<K, V>` | `ReadonlyArray`, `ReadonlySet`, `ReadonlyMap`; the runtime helpers compare by value |
| record type | `readonly` interface; with rules, also `makeX` and `parseX` that check them |
| variants | union tagged by `_tag`, the variant's name |
| refined type | `Brand<Base, "Module.Name">`, with `makeX(value)` returning a `Result` and `parseX` for raw input |
| every type | `wireX`, which writes a value in the JSON form `parseX` reads back |
| opaque type | `Opaque<"Module.Name">`; only its module's implementation makes one |
| `error E { ... }` | interface tagged `"Module.E"`, and a function `E(...)` that builds one |

## Operations

| Contract | TypeScript |
|---|---|
| pure `fn` with a body | an exported function, generated from the body |
| `fn` without a body | a method of the module's `Api`, written by the implementation (Std ones come from the runtime) |
| `fn` that reads state | a query on `Api`: `name(ctx, ...): Promise<R>` |
| `action` | a method on `Api`: `name(ctx, ...): Promise<Result<R, E1 \| E2>>`; it never throws for a contract error |
| `state` with a `store` block | `todosStore(db)`: conversions only (see below) |
| `state` without one (an external module's) | a field of the module's `Store`: `MapStore`, `SetStore` or `ValueStore` |
| what an action reaches | `ctx`: one field per module it reads or calls (`Api`); for its own state, the storage modules its store blocks name |
| external module | an `Api` the provider implements; its methods take no `ctx` |
| system | `XDeps { impl, ctx }`, an interface `X` with one door method per exposed operation, and `x(deps)` |
| door method | takes `raw: unknown` (a JSON object of the parameters), parses it, and adds `Invalid` to the errors |

## Input at the door

Parsers check, they never convert: text with U+0000 or a lone surrogate is rejected; an `Nfc` value that is not normalised is rejected, not normalised. Maps arrive as lists of `[key, value]` pairs, sets as lists without repeats, variants as `{ "_tag": "Name", ...fields }`, `Decimal` as a string, and a `bigint` as a JSON number or, beyond 2^53, a string of digits. `Invalid` says where (`input.lines[2].qty`) and what was expected (the fact's source text).

## Trusted facts

A module whose trusted lemmas can run exports `facts: ReadonlyArray<$.Fact>`, one entry per fact: its name and reason, each parameter's domain (`bool`, `tags`, `range`, `char`, `int`, `text`, `decimal`, `list`), the door's parser for each parameter, and `check`, the lemma's body as a function. `$.runFact` runs one on every case or on samples and returns the first input it fails at. `usef facts` generates a small `facts-main.ts` that runs them all.

## Known limits

- Maps keyed by records: the native `ReadonlyMap.get` uses identity; the runtime's `get` and `has` fall back to value equality.
- `Text.fold`, `lower`, `upper` and `normalize` use the JavaScript Unicode tables, and `fold` is upper-then-lower, close to but not exactly Unicode case folding.
- A pure function that calls a bodiless function of a non-Std module is reported as `G0001`: it would need that module's `Api`.
- Results of exposed queries are returned as values, not serialised.
- Runtime checks for trusted facts are not generated yet.

## A second target: Rust, on paper

The IR has nothing TypeScript-specific, and each IR construct has a direct Rust counterpart:

| IR | Rust |
|---|---|
| `Type::Int(Small/Big)` | `i64` / `i128` or a bigint crate |
| `Decimal` | `rust_decimal::Decimal` or a scaled `i128` |
| `Record` | `struct` |
| `Union` | `enum` with struct variants |
| `Refined` | newtype `struct Name(Base)` with `TryFrom<Base>` running the checks |
| `Opaque` | newtype with a private field |
| `Optional` | `Option<T>` |
| `List`, `Set`, `Map` | `Vec`, `BTreeSet`, `BTreeMap` (the IR types derive an order, which value equality needs) |
| error declarations | one `struct` per error, and an `enum` per action's error list |
| `Operation` | `async fn` on a trait per module, returning `Result<R, ActionError>` |
| `needs` | a `Ctx` struct of `&dyn` trait objects, or a generic bound per module |
| `Check` expressions | the same expression tree printed as Rust, `it` as `self.0` |

## Store blocks

A state kept in a storage module has no interface of its own: the implementation reads and saves through the storage module's `Api` (`ctx.Postgres.get`, `search`, `transaction`), as with any external module. The store block becomes a function that only converts, `todosStore(db: Postgres.Api)`:

| Member | What it is |
|---|---|
| `place`, `columns` | the block's place (`Postgres.table("todos")`) and each line's column |
| `ref(key)` | where the value at a key is kept: `{ table, key: cell }` |
| `row(key, value)` | the row a value is saved as: each column's name and cell, written with the module's `write` |
| `value(row)` | the value a row holds, read with the module's `read` and then checked like input at the door (`$.stored`): a cell that is missing, or a value that breaks its type, is a `Defect` |
| `values(rows)` | the values of the rows in a map of reads (`ref` to row or null), skipping the nulls, in no particular order; for a read that fetched each row a search found |
| `keyOf(ref)` | the key a ref holds, checked the same way |
| `where.<column>(v)` | a filter for `search` and for a transaction's scans |

Rows, refs and filters are generated when the storage module keeps tables: it has `Ref = { table, key: Cell }`, `Row = Map<Name, Cell>`, and columns and a place with a `name`. Any storage module works by shape: `pub type Column<T>`, `pub fn write<T>(c: Column<T>, v: T): Cell` and `pub fn read<T>(c: Column<T>, cell: Cell): T?` (checked as `C0502`).

`Defect` is for what a correct implementation never meets: a stored value that breaks its type, a storage module that can't answer, or a transaction whose outcome is unknown. It is thrown, never returned: the contract's errors are only the ones it names.
