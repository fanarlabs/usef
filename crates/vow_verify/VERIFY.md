# How the verifier works

`vow verify <folder> <impl.ts>...` checks each action's implementation against its contract. This file describes the method, the TypeScript it reads, what it assumes and what it doesn't do yet.

## Pipeline

1. `vow_verify_ts` parses each implementation file with oxc and lowers the exported `const impl: Mod.Api = { async op(ctx, ...) { ... } }` object into the body IR in `src/ir.rs`. Anything outside the subset below is a `T0002` error at its exact place; nothing is skipped silently.
2. `src/prove.rs` matches each method to its action and runs the body symbolically over the logic core's encoding (`vow_logic`), once per path through the body.
3. Each path is asked twice (see "Two passes"): can the goals below fail on this path, first for collections of every size, then for collections of up to N entries (3 by default).

## Three passes

**For every size.** Collections have no bound: an operation over a map's entries is a quantifier over its keys, and a count is a function with facts about it (`crates/vow_logic/ENCODING.md`, "Without a bound"). Here only "no example" is used: it proves the path for every state. Z3's examples with quantifiers can be partial, so any other answer just moves on to the second pass.

**Up to N entries.** The bounded encoding, with no quantifiers. "No example" proves the path for states with up to N entries per collection; an example is a real counterexample and is shown as a trace. A path no such state reaches (such as `TooMany`, which needs 100 todos) is listed as not reached.

**Replay on a big state.** When the first pass found an example and the bounded pass found none, the example may need a bigger state: its counts say how big (for the off-by-one at the 100th todo, a count of 100). The path is then replayed on a state of exactly that size: each map state before holds that many copies of one value the solver picks, under plain keys `k0`, `k1`, ... (a text field equal to the first key follows each copy's key), and `$.newId()` gives a plain new id. Everything in a replay is exact: counts are sums over the listed entries, the `Id` check is spelled out, and a replay that needs a count over an unlisted collection or any loose part is not trusted. So an example there is a real counterexample, shown as a trace with the state summarised (`(100 entries) {"k0": ..., … and 97 more}`). A replay that finds nothing leaves the bounded answer as it was.

So the answer is "proven" for every state only when every path passed the first pass. Otherwise it says which paths hold only up to N entries, or weren't reached, and never claims more.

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

None of these is proven, so the report lists each one an action relies on under "trusted, not proven", with the actions that take it on trust, the way a `trust` line in a contract is shown:

- External reads (`Clock.now()`, the session) return the same value within one request.
- `$.newId()` returns an id that is valid and not yet used in any id-keyed state. This is a trust: it holds for random 128-bit ids but is not proven.
- One request at a time: no interleaving with other requests. Until other requests are modelled, `vow verify` reports every action's proof as "not verified: proven for one request at a time" and fails, because a proof that ignores concurrent requests isn't a pass.

## Limits of this first slice

- A replay builds its big state from copies of one value, so a counterexample that needs many different entries at once is not found; the answer then stays a bounded proof, named as such. Replays go up to 300 entries.
- Without a bound, sums, `.find`, `.sortedBy` and counting a set built by `map` aren't stated yet; a path that needs them falls back to the bounded pass.
- Reads (`pub fn`) are not verified yet. Each one is reported as "not verified" and makes `vow verify` fail, so a read that leaks data can never come back clean.
- Calls to other modules' actions, loops and helper functions are not read yet.
- Number overflow is not modelled.
