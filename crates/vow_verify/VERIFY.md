# How the verifier works

`vow verify <folder> <impl.ts>...` checks each action's implementation against its contract. This file describes the method, the TypeScript it reads, what it assumes and what it doesn't do yet.

## Pipeline

1. `vow_verify_ts` parses each implementation file with oxc and lowers the exported `const impl: Mod.Api = { async op(ctx, ...) { ... } }` object into the body IR in `src/ir.rs`. Anything outside the subset below is a `T0002` error at its exact place; nothing is skipped silently.
2. `src/prove.rs` matches each method to its action and runs the body symbolically over the logic core's encoding (`vow_logic`), with collections bounded to N entries (3 by default).
3. Each path through the body becomes one Z3 question: "can the goals below fail on this path?". No answer means proven for that path; an answer is a counterexample; a timeout or an approximated part makes it unknown.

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
- `===`/`!==` on primitives, `== null`, `&&`, `||`, `!`, `+ - *`, comparisons on numbers.
- Collection helpers over state entries: `$.count`, `$.any`, `$.all`, `.filter`, `.some`, `.every`, `.map`.

Rejected on purpose, because their JavaScript meaning differs from the contract's: `==` with anything but `null`, `===` on records, `/`, string `.length` and string `<`/`>`, and writes used as values.

## Assumptions

- External reads (`Clock.now()`, the session) return the same value within one request.
- `$.newId()` returns an id that is valid and not yet used in any id-keyed state. This is a trust: it holds for random 128-bit ids but is not proven.
- One request at a time: no interleaving with other requests.

## Limits of this first slice

- Proofs are bounded: "proven" means for every state with up to N entries per collection. Unbounded proofs (collection lemmas and induction) come next.
- Queries are skipped; only actions are verified.
- Calls to other modules' actions, loops and helper functions are not read yet.
- Number overflow is not modelled.
