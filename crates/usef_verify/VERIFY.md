# How the verifier works

`usef verify <folder> <impl.ts>...` checks each action's implementation against its contract. This file describes the method, the TypeScript it reads, what it assumes and what it doesn't do yet.

## Pipeline

1. `usef_verify_ts` parses each implementation file with oxc and lowers the exported `const impl: Mod.Api = { async op(ctx, ...) { ... } }` object into the body IR in `src/ir.rs`. Anything outside the subset below is a `T0002` error at its exact place; nothing is skipped silently.
2. `src/prove.rs` matches each method to its action and runs the body symbolically over the logic core's encoding (`usef_logic`), once per path through the body.
3. Each path is asked whether the goals below can fail on it (see "Passes"): first for collections of every size, then for collections of up to N entries (3 by default).

## One rule for every module

The verifier knows no module by name: not Postgres, not an id generator, not the clock. After a call through `ctx` it knows what the called module's own contract says, and nothing else.

- **A function that reads state** (`ctx.Postgres.get(at)`, `ctx.Clock.now()`, `ctx.Ids.fresh()`) is a step of its own: other requests may have run since the last call. At the step, the called module's states are new values, known only by their types and the module's rules. The answer is the function's body, read on those states. A function without a body gives a value of its type, and its `trust` line is listed.
- **An action** (`ctx.Postgres.transaction(..)`, `ctx.Payments.charge(..)`) is a step too. Where it gave a result, none of its `fails` lines fired, its states changed only where its `changes` says, and its `then` lines hold. Where it failed, the first `fails` line that fired gives that error. Its `trust` line is listed.
- **The store line** ties the app's state to the storage module's. `store Postgres.table("todos") = todos.map { (id, todo) -> List.of(Postgres.key(..), Postgres.put(..)) }.toSet` says: at every moment, what `Postgres.table("todos")` gives is that set of rows. At each step the app's stored states are new values too, and this equation between them and the storage module's state is what is known. The logic core proves each store line sound on its own (different entries give rows with different keys, and the rows fit the storage module's types).

So a todo's row is not a notion the verifier has. The code builds a list of fields and reads one back, column by column, and the proof that the row written is the todo the contract asks for goes through the store line and what `Postgres.transaction` promises. A storage module written another way, under other names, is read the same way (`crates/usef_verify_ts/tests/storage.rs`): one that promises less proves less.

An id is no different: `Ids` is an external module with a state `next`, a function `fresh()` and a `trust` line. The contract says `todo.id == Ids.fresh()`, the code calls `ctx.Ids.fresh()`. That the id is unused is not assumed: the code reads the new row as "not there" in its transaction, and the transaction commits only if that still holds.

## Passes

**For every size.** Collections have no bound: an operation over a map's entries is a quantifier over its keys, and a count is a function with facts about it (`crates/usef_logic/ENCODING.md`, "Without a bound"). Here only "no example" is used: it proves the path for every state.

**Each check alone.** Beside the question with every goal in it, each goal is asked on its own, with the same facts and only its own definition (30 seconds each, several at once). Whichever way proves the path first stops the other: the whole question is answered at once or not at all, and most goals alone take well under a second. A goal is asked from only the facts known where it was raised and from all of them, side by side, because which of the two finds the proof can't be told ahead (fewer facts are a shorter search, unless the one that was needed is among those left out); the first proof stops the other. A goal neither decides is asked without the facts that pair two counts. A goal that is an `and` of several things is then asked part by part. Last, the same questions are asked with other solver seeds: the solver's search takes many arbitrary turns, a seed changes them, and a proof found with any seed is a proof. The path is proven when every goal is. Otherwise the answer names the first goal that wasn't decided, in the contract's words, which is where to look:

    ? Tickets.cancel  unknown
        the path succeeding at line 115: the solver couldn't decide: `fails` line
        `NotYours(seat) when ticket == null || ticket.holder != me` doesn't fire

**Up to N entries.** The bounded encoding, with no quantifiers over collections: each state has at most N entries (3 by default), the same number for every module's states. "No example" proves the path for states that small; an example is a real counterexample and is shown as a trace. A path no such state reaches is listed as not reached.

**Replay on a big state.** When the first pass found an example and the bounded pass found none, the path is replayed on a state of the size the example's counts name, and only a confirmed example is reported.

The answer is "proven" for every state only when every path passed for every size. It never claims more than was shown.

**An example by a second solver.** Z3 rarely settles the bounded question when a storage module is in it: it is asked with the trusted facts as "for every" statements, and on a database state (names that match their pattern, rows as lists of fields, the store line) it finds neither a proof nor an example in time. So when Z3 leaves a path undecided and [cvc5](https://cvc5.github.io) is installed, the question goes to cvc5 in another form: each "for every" fact is stated once for every value in the question it applies to (`crates/usef_logic/src/ground.rs`), which leaves a question with no "for every" in it. That question says less than the original, never more, so "no example" there is final. An example is only a candidate, because a fact might apply to a value nobody stated it for. So it gets a second look: its values are put into the question as first asked, facts in full, and an example cvc5 can refute there is thrown away. What is left is reported as a counterexample with its trace. The second look is a filter and not a proof: on the examples seen so far cvc5 refutes a false one or answers "unknown", it does not confirm. An example is as exact as the bounded question it answers, so that question may not leave a known fact out: where it has to (the facts of a type nested more than 12 levels deep are not written out), the path says so and no example is reported for it. cvc5 gets five minutes to find an example and 60 for the second look.

cvc5 is optional. Without it nothing changes for correct code, which the first two passes prove; wrong code then gets "couldn't decide", naming the check. `usef` looks for `cvc5` on the `PATH`, or at `USEF_CVC5` (`USEF_CVC5=off` turns it off). It needs cvc5 1.5 or later.

A counterexample found on any path is the answer, even when an earlier path was left undecided.

**Where this stands.** Most wrong code now gets a counterexample: a wrong write, a missing check, a call made too early or twice, a read that drops or adds values. It takes one to four minutes. Mistakes whose smallest example needs a fuller state still get "couldn't decide", naming the check: a limit that is passed only once several entries exist (two tickets each, 100 todos). `--bounded` on its own still decides little, because Z3 alone rarely settles the bounded question.

## Speed

The questions are the same as when they are asked one at a time, and so are the answers; only the waiting is shorter.

- **Paths in parallel.** An action's paths are checked side by side, one Z3 process per core at most (`USEF_JOBS` sets another number). A process waiting for a core hasn't started its clock, so a time limit means what it means for a query run alone.
- **Passes overlap.** When the pass for every size hasn't answered within a second, the bounded pass starts beside it. If the first pass proves the path, the bounded one is stopped; otherwise its answer is used as before. The bounded pass is work that a proof makes useless, so it runs in the background: its solvers have places of their own (as many again as there are cores), so they never keep a proof waiting for a place. They run at the same priority as the proof: their time limits are by the clock, and at the lowest priority a busy machine left them too little time to find a counterexample.
- **Attempts in parallel.** A path's bounded pass asks whether the path is reached and then up to three versions of its question (plain names, the relaxation, everything in full). They run at once and are read in that order: an answer counts only once every one before it has answered without settling the path. A full "no example" settles it at once, since then none of the others can have an example that fits its ids. Whether the path is reached is still known before any answer is given.
- **Replays build only what they read.** A replay is refused when anything in it is encoded loosely or ids are pooled, so those are checked before its queries are written out, and only the relaxed query is written when it will be asked.
- **Answers are cached.** Each "example" or "no example" Z3 gives is kept under `~/.cache/usef/z3` (`$XDG_CACHE_HOME` if set, or the folder `USEF_CACHE` names; `USEF_CACHE=off` turns it off), keyed by the Z3 version and the exact query, and an entry is used only if its stored query matches byte for byte. "Couldn't decide" is never kept, so a time-out is always asked again.

On a terminal, `usef verify` shows each action's progress as it runs (`⋯ Shop.place  5/14 paths  12s`). `--only NAME` verifies one operation. `USEF_DEBUG_VERIFY=1` prints each query's answer and time, and writes the queries to the temporary folder.

How long it takes, on 4 cores: an action that reads a row and commits takes 25 to 45 seconds; the whole todo example about two and a half minutes; shop's `place`, with its two loops, six minutes. The general rule costs this: every call brings new states and the store line's equation, and the solver has to find its way through all of them.

## Other requests

Other requests may run between any two calls, to any module. That is why each call is a step with new states (see "One rule for every module"). What ties two steps together is only what a contract says: a transaction that commits where "every row the code read is still what it read, and every search still finds the same refs" is how the code gets one moment to be checked at.

The code of an action that saves:

    const at = ref(ctx, id);
    while (true) {
      const r = await ctx.Postgres.get(at);
      if (r === null) return $.err(Todos.NotFound(id));
      const todo = todoOf(ctx, r);
      if (todo.owner !== user) return $.err(Todos.NotYours(id));
      const t = await ctx.Postgres.transaction(
        new Map([[at, r]]), [], new Map([[at, row(ctx, { ...todo, done: true })]]));
      if (t.ok && t.value._tag === "Committed") return $.ok(undefined);
      if (t.ok && t.value._tag === "Unknown") throw new $.Defect("lost the connection during COMMIT");
    }

`ref`, `row` and `todoOf` are the file's own functions, written by whoever writes the implementation; the verifier reads them like any code.

- **The step the contract is checked at.** On a path that returns a result, it is the last action the code called on a module that keeps this module's state: `fails`, the contract's locals and `needs` are read there, `before` is that step's state and `after` the state the action left. On a path that changed nothing, it is the last call into such a module, as if the whole action ran there.
- **Every other action call on the path** must have left this module's states as they were (a goal), and an error path must have changed nothing.
- **An outcome that may or may not have saved** (Postgres's `Unknown`): the contract's `then` says either happened. The request must stop (`throw`); returning or trying again is reported.

`while (true)` is read once: every time round starts with new steps, and nothing declared outside the loop may change inside it, so the next time round is like this one. A path that reaches the end of the body tries again; it must not have changed anything. A `throw` stops the request with a defect: allowed anywhere except after a change, which would then go unreported.

An automatic action's `on` facts must hold at the step where its change is made; on a path that changes nothing they decide whether anything was due: where they don't hold, doing nothing is right.

## Reads

A read (`pub fn` with a body) must return exactly what its definition says, at one step: as if the whole read ran there, between other requests. The step is its last call into a module that keeps this module's state. A read that makes no such call is checked against the state it started with.

The simplest read asks the storage module for everything at once, which is one step, and builds its answer from that:

    const rows = await ctx.Postgres.table("todos" as Postgres.Name);
    return $.filter($.map($.toList(rows), (r) => todoOf(ctx, r)), (t) => t.owner === user);

By the store line, the rows are the todos' rows at that step, and reading each back gives the todos.

The goal: the result has the same elements as the definition. A map's values have no order, so a list from `m.values` is compared without one. Each element comes from a key on both sides, and both sides must have the same keys with the same values there. Without a bound this is one quantified statement. With one, each listed element must be on the other side at the same key.

## Loops in actions

An action may read a row for each element of a list or set with a `for`, into a map it holds in a variable. Shop's `place` reads the user's orders to count the open ones, then each line's price, and commits only where everything it read is still there:

    const found = await ctx.Postgres.search("orders" as Postgres.Name, mine);
    const rows: Map<Postgres.Ref, Postgres.Row | null> = new Map();
    for (const r of found) $.put(rows, r, await ctx.Postgres.get(r));
    const open = $.count(found, (r) => $.get(rows, r) !== null && orderOf(ctx, $.get(rows, r)!).status._tag === "Open");
    for (const line of lines) $.put(rows, priceRef(ctx, line.sku), await ctx.Postgres.get(priceRef(ctx, line.sku)));
    const missing = lines.find((l) => $.get(rows, priceRef(ctx, l.sku)) === null) ?? null;

- Over elements that are listed (the bounded pass), the body runs once for each.
- Over any number of elements, the body is read once, for any one element. Each element has its own moment: the states its call saw are functions of the element. After the loop the modules it read are entered again with new states. The map gets a summary: at a key some element set, it holds what that element's call gave; anywhere else, what it held before.
- A `for` body may set the map and call functions. Branches, action calls and returns inside it are not read yet.
- `$.put(rows, key, value)`, `$.get(rows, key)` and `$.has(rows, key)` find a key by value, as a contract's map does. On a map whose keys are objects, `rows.set`, `rows.get` and `rows.has` are refused: a JavaScript `Map` finds an object key by identity, so a ref built again finds nothing, and setting one keeps both.

Two things in that code are tied to the contract by facts the encoding states for every size (`usef_logic/BUILTIN.md`, each proven there by induction, not assumed):

- The code counts what its search returned, and the contract counts over the whole state (`before.openFor(user)`). Where the transaction confirms the search and the rows, both count the same keys (SUBSET), and through the store line a count of rows is a count of orders (INJ: different orders have rows with different keys).
- `missing` is the first line whose row the loop read as missing, and the contract's `lines.find { it.sku !in before.prices }` is the first line missing from the state (FIRST).

Neither fact is about shop: any two counts, and any two finds, are compared the same way.

Where this stands: every path of `place` that refuses is proven for every state (not signed in, an empty cart, an unknown SKU, 100 open orders), and so are the paths that try again or stop. On the path that saves, the solver doesn't decide every check yet, so `place` as a whole is "couldn't decide". The library's `borrow` (`tests/projects/library`), which has the same shape, stands the same. No planted bug in either is ever proven (`crates/usef_verify_ts/tests/library.rs` and `shop.rs`).

A record built from the code's own values, such as `{ id, owner: user, lines, tags, status }`, needs only the facts of the fields that aren't already of the field's type, plus the type's rules (`distinctSkus` here, which follows from the input's own type `Cart`).

A rule that reads another module's state through a function, such as one comparing a stored time with `Clock.now()`, can break while nobody acts: one action can't keep it. Such a rule isn't checked after an action, and the action is reported "not verified", naming the rule.

## Calls to another module's action

A contract calls another module's action through a call local, `outcome : Payments.Outcome = Payments.charge(id, amount)`. The code makes that call through `ctx` (`await ctx.Payments.charge(id, amount)`), and the call is one step of its own, like every call: other requests may run around it, so the states are new after it. Its `needs` are goals at the call. The callee's `trust` line is listed under "trusted, not proven".

After the call the code knows what the callee's contract promises, the same way for every module. The callee's own states at the call are new (as other requests left them, with their types and its module's rules). Where the call gave a result, none of the callee's `fails` lines fired there, its states changed only where its `changes` says, and its `then` lines hold. Where it failed with an error, the first `fails` line that fired there is one that gives that error, with that value. (A callee whose own locals call another action is the exception for now: only its result's type is known.)

So a caller may rely on a promise of the action it calls. In `crates/usef_verify_ts/tests/calls.rs` the booking's contract says the hold it saves is the booking's own id, which is proven once `Seats.hold` promises `hold.token == key`, and is not proven without that line. The same for `fails`: a rule that a booking's id is never its seat's id is proven once the venue refuses such a key, because a hold that was given means that line didn't fire.

Goals:

- The code calls it at most once on a path, never in a `for`, and never inside a `while (true)` that tries again (that would call it again); a call after the commit is refused.
- Where it calls it, the arguments are the contract's, as they are at the step the contract is checked at, and the contract's local is the result the code got.
- It calls it exactly when every `fails` line that doesn't use the result passes: a path that returns such an error after calling, or one that succeeds or fails on the result without calling, breaks a goal.
- A field of one variant, such as `outcome.reason`, is read only where the value is that variant.

A called action that can fail passes its error through: the caller fails with that same error and changes nothing, and its `errors` line lists it (the checker asks for that). The verifier takes one path where the call gives its result and one for each error the callee lists, with what the callee's `fails` lines say about that error.

- Where the call failed, the code returns that very error: another error, one built anew, or a success breaks a goal.
- The contract is still checked at one step, the last call into a module that keeps this module's state. So a path that returns the callee's error looks once more after the call (the booking example reads its row again), or a request that got in between breaks a goal.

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
- Code whose every path stops with a defect is reported "not verified": it keeps every contract by doing nothing.

Before a path is checked, the verifier asks whether it is reachable at all within the bound. A path that is not (for example `TooMany` when the limit is 100 and the bound is 3) is listed as "not reached with up to N entries", so nothing passes for an untested reason without it being visible.

A counterexample is reported only when the solver's model is exact for the encoding: string values are valid ids, and no approximated operation decided it. Otherwise the answer is unknown. The verifier never reports a counterexample that the encoding could have made up. In a trace, long strings from the solver are shown as `‹text N›`: the same name is the same string.

## The TypeScript subset

- `const`/`let` locals (with optional type annotations, `Map<K, V>`, `Set<T>` and `Array<T>` included), assignment, `if`/`else`, `return`, `while (true)`, `throw`, `[]`.
- The file's own top-level functions, called like any function: `function ref(ctx: Ctx, id: Todos.TodoId): Postgres.Ref { return { .. }; }`.
- `await` on `ctx` calls, to any module: an action, with its result through `r.ok` and `r.value`; a function, such as `ctx.Postgres.get(at)` or `ctx.Clock.now()`. A contract's function with a body may also be called directly (`Postgres.key(ctx, id, Postgres.id("id" as Postgres.Name))`), with type arguments when it has them (`Postgres.json<Shop.Cart>("lines" as Postgres.Name)`).
- `for (const x of xs)` over a list or set, whose body sets a map held in a variable (see "Loops in actions").
- Result objects through the runtime: `$.ok(v)`, `$.err(e)`, error constructors such as `Todos.NotFound(...)`.
- Record literals and spreads, array literals, `a[i]`, `new Map([[k, v]])`, `new Map()`, `new Set(..)`, `.size`, field access, optional chaining, `??`, `!`, `as T`.
- Variants of contract types: `{ _tag: "Cancelled", reason }` builds one, and `x._tag === "Open"` tests one.
- `===`/`!==` on primitives, `== null` (after `if (x === null) return ..`, `x` is known to hold a value, as in TypeScript), `&&`, `||`, `!`, `+ - *`, comparisons on numbers.
- Collection helpers: `$.count`, `$.any`, `$.all`, `$.toList`, `$.toSet`, `$.map`, `$.filter`, `$.find`, `$.get`, `$.has`, `$.put`, `$.equal`, and `.filter`, `.some`, `.every`, `.map`, `.find`, `.length` on lists.

Rejected on purpose, because their JavaScript meaning differs from the contract's: `==` with anything but `null`, `===` on records, `/`, string `.length` and string `<`/`>`, writes used as values, and a `Map`'s own `set`, `get` and `has` when its keys are objects.

## Assumptions

None of these is proven, so the report lists each one an action relies on under "trusted, not proven", with the actions that take it on trust:

- Every `trust` line of a function or action the code calls, and of a lemma the proof used. For Postgres these are SERIALIZABLE isolation, and that a cell keeps the value written to it; for `Ids`, that the generator gives an id it has not given before.
- External reads (`Clock.now()`, the session) return the same value within one request.

## Limits

- **One moment across modules.** A contract is a statement about one moment. The verifier reads each module at the step where the code last asked it, and doesn't check that those steps could have been one moment. Code that answers with another module's error after its own state may have changed (the booking example without its second look) is proven. A transaction ties the steps of one storage module together; nothing ties two modules together yet.

- The verifier takes each store line as given. That a store line is sound is `usef consistency`'s question, and for three store lines one half of it is undecided: that the rows fit the storage module's types (shop's `prices` and `orders`, the library's `loans`). The other half, that nothing is lost, is proven for every store line. So the proofs of the shop and of the library's loans stand on that open question.
- Wrong code whose smallest example needs several entries (a limit being passed) gets "couldn't decide", naming the check, and not a counterexample; so does any wrong code when cvc5 isn't installed (see "Where this stands" under "Passes").
- An action that loops over a list of any length is not decided yet on the path that saves (shop's `place`, the library's `borrow`).
- "Couldn't decide" names the first check that wasn't decided; there may be others.
- A stored row that breaks a rule of its type is not stopped when it is read: the code reads rows itself, and the proof is about the rows the verified code writes. (The store helper that used to be generated checked each row it read.)
- A filter or map over a list longer than the bound is known only by its name: its elements are stated for lists up to the bound. This can cost a proof, never fake one.
- Without a bound, sums and sorts over lists are stated (see `usef_logic/ENCODING.md`), but sums over sets and maps, sorting a filtered list and counting a set built by `map` aren't yet.
- A read's result is compared with its definition when both are a collection found by key (like a map's values, filtered), or a single value. An ordered result (`.sortedBy`) is reported as unreadable, never as proven. An opaque read (no body) is reported "not verified".
- A `for` inside a `for`, and branches, action calls or returns inside a `for`, are not read yet.
- Number overflow is not modelled.
