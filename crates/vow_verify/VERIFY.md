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

## Other requests, and storage

Storage is an ordinary external module (`Postgres`), and the verifier uses one rule for every external module: other requests may run between any two calls. So each call to the storage module (`get`, `search`, `transaction`) is a step of its own, where the module's states are new: all that is known about them is their types and their module's rules, and that a new id from `$.newId()` is still unused.

The code converts with the store block's generated functions (`todosStore(ctx.Postgres)`: `ref`, `row`, `value`, `where`). A row is a state's entry under the block's key; `get` gives the entry at a key, and `search` the keys whose field holds a value (`found.size` is how many).

`transaction(reads, scans, writes)` splits the path three ways:

- **Committed**: at a new step where every read still gives the row the code passed (or none) and every scan still finds the same keys (so the same number of them); the writes are applied there. That step is where the contract is checked: `fails`, the contract's local definitions and `needs` are read there, and `before` is that step's state, `after` the state with the writes.
- **Conflict**: nothing changes. The code looks again.
- **Unknown**: the commit may or may not have happened. The request must stop (`throw`); returning or trying again is reported.

A path without a committed transaction changed nothing, so it is checked at its last storage call, as if the whole action ran there. An error path must not have committed.

`while (true)` is read once: every time round starts with new steps, and nothing declared outside the loop may change inside it, so the next time round is like this one. A path that reaches the end of the body tries again; it must not have committed or met an unknown outcome. A `throw` stops the request with a defect: allowed anywhere except after a commit, since the change would then go unreported.

An automatic action's `on` facts must hold where its transaction commits; on a path that commits nothing they decide whether anything was due: where they don't hold, doing nothing is right.

A rule that reads another module's state through a function, such as one comparing a stored time with `Clock.now()`, can break while nobody acts: one action can't keep it. Such a rule isn't checked after an action, and the action is reported "not verified", naming the rule.

## What is assumed on entry

For each path: the parameters, with their types' facts; at each step, the states with their types and module rules; and, at the step the contract is checked at, the contract's `needs` lines.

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

- `const`/`let` locals (with optional type annotations), assignment, `if`/`else`, `return`, `while (true)`, `throw`.
- `await` on `ctx` calls: the storage module's `get`, `search` and `transaction` (reads and writes as `new Map([[ref, row]])`, scans as `[{ table, filter, found }]`), and other modules' queries such as `ctx.Clock.now()`.
- The store block's conversions: `todosStore(ctx.Postgres)` and its `place.name`, `ref`, `row`, `value`, `keyOf` and `where.<column>`; a transaction's result through `r.ok && r.value._tag === "Committed"`.
- Result objects through the runtime: `$.ok(v)`, `$.err(e)`, error constructors such as `Todos.NotFound(...)`.
- Record literals and spreads, field access, optional chaining, `??`, `!`, `as T`.
- `===`/`!==` on primitives, `== null` (after `if (x === null) return ..`, `x` is known to hold a value, as in TypeScript), `&&`, `||`, `!`, `+ - *`, comparisons on numbers.
- Collection helpers over state entries: `$.count`, `$.any`, `$.all`, `.filter`, `.some`, `.every`, `.map`.

Rejected on purpose, because their JavaScript meaning differs from the contract's: `==` with anything but `null`, `===` on records, `/`, string `.length` and string `<`/`>`, and writes used as values.

## Assumptions

None of these is proven, so the report lists each one an action relies on under "trusted, not proven", with the actions that take it on trust, the way a `trust` line in a contract is shown:

- External reads (`Clock.now()`, the session) return the same value within one request.
- `$.newId()` returns an id that is valid and not yet used in any id-keyed state. This is a trust: it holds for random 128-bit ids but is not proven.
- The storage module is read through its contract's shape: a table's rows are a state's entries under its store block's key, and `get`, `search` and `transaction` mean what the Postgres contract says of them (`rows[r]`, `matching`, `stillTrue` and `applies`). The contract's own `trust` lines (SERIALIZABLE isolation, cells that keep values exactly) are what make that so.

## Limits of this first slice

- A replay builds its big state from copies of one value, so a counterexample that needs many different entries at once is not found; the answer then stays a bounded proof, named as such. Replays go up to 300 entries.
- Without a bound, sums, `.find`, `.sortedBy` and counting a set built by `map` aren't stated yet; a path that needs them falls back to the bounded pass.
- Reads (`pub fn`) are not verified yet. Each one is reported as "not verified" and makes `vow verify` fail, so a read that leaks data can never come back clean.
- Calls to other modules' actions, helper functions, `for` loops and a second transaction after a commit are not read yet.
- When the check without a bound runs out of time, a replay is still tried at the sizes the code's own numbers name (a limit of 100 gives a replay on 100 entries), so a counterexample such as the 101st todo let in by a missing scan is still found and confirmed.
- Number overflow is not modelled.
