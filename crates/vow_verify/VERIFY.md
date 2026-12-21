# How the verifier works

`vow verify <folder> <impl.ts>...` checks each action's implementation against its contract. This file describes the method, the TypeScript it reads, what it assumes and what it doesn't do yet.

## Pipeline

1. `vow_verify_ts` parses each implementation file with oxc and lowers the exported `const impl: Mod.Api = { async op(ctx, ...) { ... } }` object into the body IR in `src/ir.rs`. Anything outside the subset below is a `T0002` error at its exact place; nothing is skipped silently.
2. `src/prove.rs` matches each method to its action and runs the body symbolically over the logic core's encoding (`vow_logic`), once per path through the body.
3. Each path is asked twice (see "Two passes"): can the goals below fail on this path, first for collections of every size, then for collections of up to N entries (3 by default).

## Two passes

**For every size.** Collections have no bound: an operation over a map's entries is a quantifier over its keys, and a count is a function with facts about it (`crates/vow_logic/ENCODING.md`, "Without a bound"). Here only "no example" is used: it proves the path for every state. Z3's examples with quantifiers can be partial, so any other answer just moves on to the second pass.

**Up to N entries.** The bounded encoding, with no quantifiers. "No example" proves the path for states with up to N entries per collection; an example is a real counterexample and is shown as a trace. A path no such state reaches (such as `TooMany`, which needs 100 todos) is listed as not reached.

So the answer is "proven" for every state only when every path passed the first pass. Otherwise it says which paths hold only up to N entries, or weren't reached, and never claims more. A bug that needs a big state (an off-by-one at the 100th todo) therefore shows up as a bounded answer, never as a proof for every state; finding its counterexample needs a bigger bound.

## What is assumed on entry

For each path: the states before the action, with every invariant and module rule; the parameters, with their types' facts; the contract's `needs` lines and its local definitions; and the auto `on` lines.

## Goals

- When the body returns an error, it is the error of the first `fails` line that fires, and no state changed.
- When the body returns ok, no `fails` line fires.
- Frame: every state equals its old value except at the places `changes` names. A field-level change (`todos[id].done`) allows only those fields of that one entry to differ.
- Every `then` line holds, reading `old` values from the states before.
- Every invariant and every module rule holds after. Rules that mention `eventually` are left to a later step.
- Obligations inside the body: a cast `x as T` must meet `T`'s facts, a `!` unwrap must not be null, and a record literal must meet its type's facts and rules.

Before a path is checked, the verifier asks whether it is reachable at all within the bound. A path that is not (for example `TooMany` when the limit is 100 and the bound is 3) is listed as "not reached with up to N entries", so nothing passes for an untested reason without it being visible.

A counterexample is reported only when the solver's model is exact for the encoding: string values are valid ids, and no approximated operation decided it. Otherwise the answer is unknown. The verifier never reports a counterexample that the encoding could have made up. In a trace, long strings from the solver are shown as `‹text N›`: the same name is the same string.

## The TypeScript subset

- `const`/`let` locals (with optional type annotations), assignment, `if`/`else`, `return`.
- `await` on `ctx` calls: state reads and writes (`ctx.todos.get/put/remove`, `entries`) and other modules' queries such as `ctx.Clock.now()`.
- Result objects through the runtime: `$.ok(v)`, `$.err(e)`, error constructors such as `Todos.NotFound(...)`.
- Record literals and spreads, field access, optional chaining, `??`, `!`, `as T`.
- `===`/`!==` on primitives, `== null` (after `if (x === null) return ..`, `x` is known to hold a value, as in TypeScript), `&&`, `||`, `!`, `+ - *`, comparisons on numbers.
- Collection helpers over state entries: `$.count`, `$.any`, `$.all`, `.filter`, `.some`, `.every`, `.map`.

Rejected on purpose, because their JavaScript meaning differs from the contract's: `==` with anything but `null`, `===` on records, `/`, string `.length` and string `<`/`>`, and writes used as values.

## Assumptions

- External reads (`Clock.now()`, the session) return the same value within one request.
- `$.newId()` returns an id that is valid and not yet used in any id-keyed state. This is a trust: it holds for random 128-bit ids but is not proven.
- One request at a time: no interleaving with other requests.

## Limits of this first slice

- Counterexamples come from the bounded pass only, so one that needs more than N entries is reported as a bounded proof (and named as such), not found.
- Without a bound, sums, `.find`, `.sortedBy` and counting a set built by `map` aren't stated yet; a path that needs them falls back to the bounded pass.
- Queries are skipped; only actions are verified.
- Calls to other modules' actions, loops and helper functions are not read yet.
- Number overflow is not modelled.
