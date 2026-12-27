# How the verifier works

`usef verify <folder> <impl.ts>...` checks each action's implementation against its contract. This file describes the method, the TypeScript it reads, what it assumes and what it doesn't do yet.

## Pipeline

1. `usef_verify_ts` parses each implementation file with oxc and lowers the exported `const impl: Mod.Api = { async op(ctx, ...) { ... } }` object into the body IR in `src/ir.rs`. Anything outside the subset below is a `T0002` error at its exact place; nothing is skipped silently.
2. `src/prove.rs` matches each method to its action and runs the body symbolically over the logic core's encoding (`usef_logic`), once per path through the body.
3. Each path is asked twice (see "Two passes"): can the goals below fail on this path, first for collections of every size, then for collections of up to N entries (3 by default).

## Three passes

**For every size.** Collections have no bound: an operation over a map's entries is a quantifier over its keys, and a count is a function with facts about it (`crates/usef_logic/ENCODING.md`, "Without a bound"). Here only "no example" is used: it proves the path for every state. Z3's examples with quantifiers can be partial, so any other answer just moves on to the second pass.

**Up to N entries.** The bounded encoding, with no quantifiers. "No example" proves the path for states with up to N entries per collection; an example is a real counterexample and is shown as a trace. A path no such state reaches (such as `TooMany`, which needs 100 todos) is listed as not reached.

**Replay on a big state.** When the first pass found an example and the bounded pass found none, the example may need a bigger state: its counts say how big (for the off-by-one at the 100th todo, a count of 100). The path is then replayed on a state of exactly that size: each map state before holds that many copies of one value the solver picks, under plain keys `k0`, `k1`, ... (a text field equal to the first key follows each copy's key), and `$.newId()` gives a plain new id. Everything in a replay is exact: counts are sums over the listed entries, the `Id` check is spelled out, and a replay that needs a count over an unlisted collection or any loose part is not trusted. So an example there is a real counterexample, shown as a trace with the state summarised (`(100 entries) {"k0": ..., … and 97 more}`). A replay that finds nothing leaves the bounded answer as it was.

So the answer is "proven" for every state only when every path passed the first pass. Otherwise it says which paths hold only up to N entries, or weren't reached, and never claims more.

## Speed

The questions are the same as when they are asked one at a time, and so are the answers; only the waiting is shorter.

- **Paths in parallel.** An action's paths are checked side by side, one Z3 process per core at most (`USEF_JOBS` sets another number). A process waiting for a core hasn't started its clock, so a time limit means what it means for a query run alone.
- **Passes overlap.** When the pass for every size hasn't answered within a second, the bounded pass starts beside it. If the first pass proves the path, the bounded one is stopped; otherwise its answer is used as before.
- **Attempts in parallel.** A path's bounded pass asks whether the path is reached and then up to three versions of its question (plain names, the relaxation, everything in full). They run at once and are read in that order: an answer counts only once every one before it has answered without settling the path. A full "no example" settles it at once, since then none of the others can have an example that fits its ids. Whether the path is reached is still known before any answer is given.
- **Replays build only what they read.** A replay is refused when anything in it is encoded loosely or ids are pooled, so those are checked before its queries are written out, and only the relaxed query is written when it will be asked.
- **Answers are cached.** Each "example" or "no example" Z3 gives is kept under `~/.cache/usef/z3` (`$XDG_CACHE_HOME` if set, or the folder `USEF_CACHE` names; `USEF_CACHE=off` turns it off), keyed by the Z3 version and the exact query, and an entry is used only if its stored query matches byte for byte. "Couldn't decide" is never kept, so a time-out is always asked again.

On a terminal, `usef verify` shows each action's progress as it runs (`⋯ Shop.place  5/14 paths  12s`). `USEF_DEBUG_VERIFY=1` prints each query's answer and time, and writes the queries to the temporary folder.

## Other requests, and storage

Storage is an ordinary external module, and the verifier uses one rule for every external module: other requests may run between any two calls. So each call to the storage module is a step of its own, where the module's states are new: all that is known about them is their types and their module's rules, and that a new id from `$.newId()` is still unused.

Nothing about a storage module is built in: not its name, and not the names of its functions. What a call does is what the module's own contract says, and the verifier asks the solver for that once per module, before it reads any code (see "What a storage module's contract means" below). The rest of this section uses the names of the Postgres contract in the examples, and says what was proven of it.

The code converts with the store block's generated functions (`todosStore(ctx.Postgres)`: `ref`, `row`, `value`, `where`). A row is a state's entry under the block's key; `get` gives the entry at a key, and `search` the keys whose field holds a value (`found.size` is how many).

`transaction(reads, scans, writes)` splits the path once for each outcome its contract lists:

- **Committed**: at a new step where every read still gives the row the code passed (or none) and every scan still finds the same keys (so the same number of them); the writes are applied there. That step is where the contract is checked: `fails`, the contract's local definitions and `needs` are read there, and `before` is that step's state, `after` the state with the writes.
- **Conflict**: nothing changes. The code looks again.
- **Unknown**: the commit may or may not have happened. The request must stop (`throw`); returning or trying again is reported.

A path without a committed transaction changed nothing, so it is checked at its last storage call, as if the whole action ran there. An error path must not have committed.

`while (true)` is read once: every time round starts with new steps, and nothing declared outside the loop may change inside it, so the next time round is like this one. A path that reaches the end of the body tries again; it must not have committed or met an unknown outcome. A `throw` stops the request with a defect: allowed anywhere except after a commit, since the change would then go unreported.

An automatic action's `on` facts must hold where its transaction commits; on a path that commits nothing they decide whether anything was due: where they don't hold, doing nothing is right.

## What a storage module's contract means

A storage module is any module a store block names (`store todos in Postgres.table("todos")`). Its contract is about its own rows (`state rows : Map<Ref, Row>`), and the verifier works with the app's states. So for each public function and action of the module it asks the solver what the contract promises about the rows, in a form it can use. Each question is a proof from the contract's own text, for any number of rows; a promise that isn't proven isn't used. (`src/meaning.rs`; `crates/usef_verify_ts/tests/storage.rs` runs all of this.)

A function with a body is

- a **read of one row**, when it takes a ref and its definition is proven to be the row at that ref: `get(r) == rows[r]`;
- a **search**, when it takes a table and an optional filter and is proven to give exactly the refs in that table whose row is there and holds the filter's value in the filter's column.

An action is a **commit**, when it takes two maps from a ref to a row or none and a list of searches, and for some outcome its `then` lines are proven to say that each row it was asked to write holds what it was given. Which of the two maps is the one written is settled by that proof, not by a name or a position. Then each outcome (each variant of its result) is asked about on its own:

| Proven of the outcome | The verifier takes it as |
|---|---|
| the rows to write are written, and no other row changed | the commit. Two more promises are asked, and each is assumed at the commit only if it was proven: every row the code said it read is still what it read; every search the code said it made still finds the same refs |
| no row changed | nothing happened: the code may look again |
| one of the two above | it may or may not have saved: with anything to write, the request must stop |
| the rows to write are written, but nothing about the others | not verified: a call with this outcome is reported, with the promise that is missing |
| none of these | not verified, the same way |

So a storage module that promises less gets less. Take the todo example on a copy of the Postgres contract, under other names:

- every function, outcome, parameter and field renamed, and the commit's parameters in another order: every answer is the same;
- `stillTrue` without its line about scans: `add` gets a counterexample, the 101st todo, because another request can add a todo between the search and the commit. `complete`, `remove` and `restore`, which read one row, are proven as before;
- `stillTrue` without its line about reads: `complete` is not proven;
- `applies` without its two lines about the other rows: nothing is verified, and the message says the contract doesn't promise that the rows it wasn't asked to write stay as they were;
- a read that gives some other row, or a search that ignores its filter: calls to it are reported as not readable from the contract.

Any other function of a storage module is called like any other module's function.

Proving these takes about half a second for one storage module the first time, and nothing after that: the answers are cached like every other answer (see "Speed").

## Reads

A read (`pub fn` with a body) must return exactly what its definition says, at one step: as if the whole read ran there, between other requests. The step is where a transaction it made committed, or else its last storage call. A read that makes no storage call is checked against the state it started with.

A read that needs many rows searches, then gets each row found, and every `get` is a step of its own. So the rows it got needn't be the state at any one moment. The pattern the verifier reads:

    const found = await ctx.Postgres.search(s.place.name, s.where.owner(user));
    const rows = new Map<Postgres.Ref, Postgres.Row | null>();
    for (const r of found) rows.set(r, await ctx.Postgres.get(r));
    const t = await ctx.Postgres.transaction(rows, [{ table, filter, found }], new Map());
    if (t.ok && t.value._tag === "Committed") return s.values(rows);

The `for` body runs once, for any one ref the search found. Each row its `get` gave is any value of the row's type: what the other requests left at that moment. The read-only transaction commits only where the search still finds the same keys and each of them still holds the row read for it. There `s.values(rows)` is the found values exactly. On a conflict, or an unknown outcome (with no writes, nothing changed either way), the read looks again.

The goal: the result has the same elements as the definition. A map's values have no order, so a list from `m.values` is compared without one. Each element comes from a key on both sides, and both sides must have the same keys with the same values there. Without a bound this is one quantified statement. With one, each listed element must be on the other side at the same key.

## Loops in actions

An action may read a row per input element the same way, with a `for` over an input list or set: shop's `place` gets each line's price, then commits only where every price it read is still there.

    for (const line of lines) {
      const ref = prices.ref(line.sku);
      rows.set(ref, await ctx.Postgres.get(ref));
    }
    const missing = lines.find((l) => $.get(rows, prices.ref(l.sku)) === null) ?? null;

With a bound, the list's elements are listed and each gets its own case; without one, the body is read once for any element. A row is looked up with `$.get(rows, ref)`, which finds a key by value. `rows.get(ref)` is refused: a JavaScript `Map` finds an object key by identity, so a ref built again finds nothing (the node tests caught exactly this). `.find` and `.any` over an input list work at any size: `find` gives the first matching element, stated with a first index.

Two things in that code are tied to the contract by facts the encoding states for every size (`usef_logic/BUILTIN.md`, each proven there, not assumed):

- The code counts what its search returned (`$.count(orders.values(rows), ...)`), and the contract counts over the whole state (`before.openFor(user)`). Where the transaction confirms the search and the rows, both count the same keys, so they are the same number (SUBSET).
- `missing` is the first line whose row the loop read as missing, and the contract's `lines.find { it.sku !in before.prices }` is the first line missing from the state. Where the transaction confirms the rows, the same lines match, so they are the same line (FIRST).

Neither fact is about shop: any two counts, and any two finds, are compared the same way. With them shop's `place` is proven for every state, and so is `borrow` in the library example (`tests/projects/library`, at most 2 loans out per reader, the first book not in the catalog reported). Take away what the facts rest on and nothing is proven: counting something else, a limit one too high, a transaction that doesn't confirm the search or the rows, a find for the wrong thing (`crates/usef_verify_ts/tests/library.rs` and `shop.rs` plant each).

A record built from the code's own values, such as `{ id, owner: user, lines, tags, status }`, needs only the facts of the fields that aren't already of the field's type, plus the type's rules (`distinctSkus` here, which follows from the input's own type `Cart`).

A rule that reads another module's state through a function, such as one comparing a stored time with `Clock.now()`, can break while nobody acts: one action can't keep it. Such a rule isn't checked after an action, and the action is reported "not verified", naming the rule.

## Calls to another module's action

A contract calls another module's action through a call local, `outcome : Payments.Outcome = Payments.charge(id, amount)`. The code makes that call through `ctx` (`await ctx.Payments.charge(id, amount)`), and the call is one step of its own, like a storage call: other requests may run around it, so the states are read afresh after it. Its `needs` are goals at the call. The callee's `trust` line is listed under "trusted, not proven".

After the call the code knows what the callee's contract promises, the same way for every module. The callee's own states at the call are new (as other requests left them, with their types and its module's rules). Where the call gave a result, none of the callee's `fails` lines fired there, its states changed only where its `changes` says, and its `then` lines hold. Where it failed with an error, the first `fails` line that fired there is one that gives that error, with that value. (A callee whose own locals call another action is the exception for now: only its result's type is known.) In the bounded pass the callee's own states are tried with at most one entry each, which keeps a planted bug quick to show; the proof for every size has no such limit.

So a caller may rely on a promise of the action it calls. In `crates/usef_verify_ts/tests/calls.rs` the booking's contract says the hold it saves is the booking's own id, which is proven once `Seats.hold` promises `hold.token == key`, and gets a counterexample without that line. The same for `fails`: a rule that a booking's id is never its seat's id is proven once the venue refuses such a key, because a hold that was given means that line didn't fire.

Goals:

- The code calls it at most once on a path, never in a `for`, and never inside a `while (true)` that tries again (that would call it again); a call after the commit is refused.
- Where it calls it, the arguments are the contract's, as they are at the step the contract is checked at, and the contract's local is the result the code got.
- It calls it exactly when every `fails` line that doesn't use the result passes: a path that returns such an error after calling, or one that succeeds or fails on the result without calling, is a counterexample.
- A field of one variant, such as `outcome.reason`, is read only where the value is that variant.

A called action that can fail passes its error through: the caller fails with that same error and changes nothing, and its `errors` line lists it (the checker asks for that). The verifier takes one path where the call gives its result and one for each error the callee lists, with what the callee's `fails` lines say about that error.

- Where the call failed, the code returns that very error: another error, one built anew, or a success is a counterexample.
- The contract is still checked at one step, the last storage call. So a path that returns the callee's error looks once more after the call (the booking example reads its row again), or a request that got in between gives a counterexample.

The booking example (`tests/projects/booking`) holds a seat through `Seats.hold`, which fails with `NoSuchSeat` or `SeatTaken`, then saves the booking. `book` is proven for every state.

The tips example (`tests/projects/tips`) charges through Payments with the tip's id as the idempotency key, then saves the tip in a loop that retries only the save. `give` is proven for every state.

When a counterexample leans only on `.scale` (decimals with more places than encoded exactly), it is asked again with every number kept to 12 places; a model there is real, so the counterexample is reported.

## What is assumed on entry

For each path: the parameters, with their types' facts; at each step, the states with their types and module rules; and, at the step the contract is checked at, the contract's `needs` lines.

## Goals

- When the body returns an error, it is the error of the first `fails` line that fires, and no state changed.
- When the body returns ok, no `fails` line fires.
- Frame: every state equals its old value except at the places `changes` names. A field-level change (`todos[id].done`) allows only those fields of that one entry to differ.
- Every `then` line holds, reading `old` values from the states before.
- Every invariant and every module rule holds after. Rules that mention `eventually` are left to a later step.
- Obligations inside the body: a cast `x as T` must meet `T`'s facts, a `!` unwrap must not be null, and a record literal must meet its type's facts and rules. A record built by spreading a value of its own type (`{ ...order, status }`) checks only the fields it sets and the rules that read them: the fields it copies have their facts already.
- After a commit, a stored state keeps its type when every key written has the key's type and every value written has the value's; a value is checked where the code built it.
- Code whose every path stops with a defect is reported "not verified": it keeps every contract by doing nothing.

Before a path is checked, the verifier asks whether it is reachable at all within the bound. A path that is not (for example `TooMany` when the limit is 100 and the bound is 3) is listed as "not reached with up to N entries", so nothing passes for an untested reason without it being visible.

A counterexample is reported only when the solver's model is exact for the encoding: string values are valid ids, and no approximated operation decided it. Otherwise the answer is unknown. The verifier never reports a counterexample that the encoding could have made up. In a trace, long strings from the solver are shown as `‹text N›`: the same name is the same string.

## The TypeScript subset

- `const`/`let` locals (with optional type annotations), assignment, `if`/`else`, `return`, `while (true)`, `throw`, `[]`.
- `for (const r of found)` over what `search` found, or `for (const x of list)` over an input list or set, whose body fills a map of reads: `rows.set(ref, await ctx.Postgres.get(ref))`, looked up with `$.get(rows, ref)`. Branches, checks and returns inside it are not read yet.
- `await` on `ctx` calls: another module's action (see above), with its result through `r.ok` and `r.value`; the storage module's read of one row, search and commit, whatever they are called (reads and writes as `new Map([[ref, row]])`, scans as a list of records with the fields the module's contract gives them, `[{ table, filter, found }]` for Postgres), and other modules' queries such as `ctx.Clock.now()`.
- The store block's conversions: `todosStore(ctx.Postgres)` and its `place.name`, `ref`, `row`, `value`, `values`, `keyOf` and `where.<column>`; a transaction's result through `r.ok && r.value._tag === "Committed"`.
- Result objects through the runtime: `$.ok(v)`, `$.err(e)`, error constructors such as `Todos.NotFound(...)`.
- Record literals and spreads, field access, optional chaining, `??`, `!`, `as T`.
- Variants of contract types: `{ _tag: "Cancelled", reason }` builds one, and `x._tag === "Open"` tests one.
- `===`/`!==` on primitives, `== null` (after `if (x === null) return ..`, `x` is known to hold a value, as in TypeScript), `&&`, `||`, `!`, `+ - *`, comparisons on numbers.
- Collection helpers over state entries and input lists: `$.count`, `$.any`, `$.all`, `.filter`, `.some`, `.every`, `.map`, `.find`, `.length`.

Rejected on purpose, because their JavaScript meaning differs from the contract's: `==` with anything but `null`, `===` on records, `/`, string `.length` and string `<`/`>`, and writes used as values.

## Assumptions

None of these is proven, so the report lists each one an action relies on under "trusted, not proven", with the actions that take it on trust, the way a `trust` line in a contract is shown:

- External reads (`Clock.now()`, the session) return the same value within one request.
- `$.newId()` returns an id that is valid and not yet used in any id-keyed state. This is a trust: it holds for random 128-bit ids but is not proven.
- The storage module is read through its store block's shape: a table's rows are a state's entries under the block's key, a `where` filter on a column is a test of the field kept in it, and `Ref { table, key }`, `Row` and `Filter { col, value }` are the types the generated conversions build. This link between the app's state and the module's rows is not proven yet. What the module's functions do to the rows is proven from its contract (see "What a storage module's contract means"), and the contract's own `trust` lines (SERIALIZABLE isolation, cells that keep values exactly) are what make the contract true of a real database.

## Limits of this first slice

- Counterexamples involving Std text types such as `Text.Nfc` (shop's `Label`) are often out of reach in time: the solver must find strings for which the trusted text lemmas hold. Such a bug is answered "unknown", never "proven".
- A replay builds its big state from copies of one value, so a counterexample that needs many different entries at once is not found; the answer then stays a bounded proof, named as such. Replays go up to 300 entries.
- Without a bound, sums and sorts over lists are stated (see `usef_logic/ENCODING.md`), but sums over sets and maps, sorting a filtered list and counting a set built by `map` aren't yet; a path that needs them falls back to the bounded pass.
- A read's result is compared with its definition when both are a collection found by key (like a map's values, filtered), or a single value. An ordered result (`.sortedBy`) is reported as unreadable, never as proven. An opaque read (no body) is reported "not verified".
- Helper functions and a second transaction after a commit are not read yet.
- A commit's outcome must be a variant type, and it takes exactly the rows read, the searches made and the rows to write. A storage module shaped another way (a key-value store with one `put`, say) is not read yet: calls to it are reported, never guessed at.
- A planted bug in an action like shop's `place` or the library's `borrow` is never proven, but the solver usually can't build the example in time either (many storage steps, each with its own state), so the answer is "unknown" and not a counterexample with a trace.
- When the check without a bound runs out of time, a replay is still tried at the sizes the code's own numbers name (a limit of 100 gives a replay on 100 entries), so a counterexample such as the 101st todo let in by a missing scan is still found and confirmed.
- Number overflow is not modelled.
