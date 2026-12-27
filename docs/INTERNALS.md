# How Usef works inside

For people working on the compiler and the verifier. To use the tool, start with the [README](../README.md).

## Layout

A Cargo workspace with one crate per compiler stage. A stage depends only on the stages before it.

| Crate | What it does |
|---|---|
| `usef_span` | Source files, byte spans, line and column lookup |
| `usef_diagnostics` | The shared error type and readable rendering (ariadne) |
| `usef_syntax` | Tokens, the lexer, the layout rules and the syntax tree |
| `usef_parser` | Recursive-descent parser with error recovery and specific diagnostics |
| `usef_project` | Loads a project: its `.usef` files, `usef.toml`, and the Std modules (Usef source embedded from `crates/usef_project/std/`) |
| `usef_hir` | The checked program: every name resolved, every expression typed, and the proof obligations for the verifier |
| `usef_check` | The type checker: names, `use` lists, types, actions, stores, systems and trust |
| `usef_logic` | The logic core: checked contracts as solver queries (SMT-LIB), and what the answers mean |
| `usef_solver` | Runs Z3 as a separate process and reads its answers |
| `usef_codegen` | The target-neutral code IR: what any backend generates, lowered from the checked program |
| `usef_codegen_ts` | The TypeScript backend: plain TypeScript, with a small runtime and no npm dependencies |
| `usef_verify` | The verifier: a small body IR for implementations, and the engine that proves each action body against its contract with Z3 |
| `usef_verify_ts` | Reads TypeScript implementations into the verifier's IR (oxc parser) |
| `usef_cli` | The `usef` command; wiring only |


### The type checker

`usef_check` runs in phases, one file each: `collect` (modules, names, `use` lines), `decls` (signatures, then function bodies, refinements, rules and lemmas), `actions` (locals, slots, errors against fails, changes against then, call locals), `stores`, `systems` and `trust`. `types` resolves written types and decides how one type fits another; `expr` and `builtins` type expressions.

Narrowing is by proof, as the spec says: where a value fits only if the verifier proves something (it isn't null, it meets a refinement, a divisor isn't zero, it is a given variant), the checker records a proof obligation instead of an error. `usef obligations <folder>` lists them.

### The logic core

`usef_logic` turns the checked program into SMT-LIB queries, and `usef consistency <folder>` asks Z3 four kinds of question about the contracts alone: can each module's rules hold together, can each action succeed, can each `fails` line fire, and does each lemma without `trust` follow from the contract. A clash is reported with the contract lines that cause it. A lemma is proven for every state where the rules hold (collections of any size) and is never assumed, so a false one is an error (`S0004`); one that holds only up to the collection bound is reported as unknown. A collection that an exposed action or read takes or returns needs a known size bound, as the spec says. One it takes, or one inside a value, must be written on its type (`List<Line> { it.size <= 100 }`, else `C0607`). A function's whole result may instead have its bound proven from the rules: `Todos.mine` is proven to return at most 100 todos by `limitPerUser`, and `Shop.open` at most 100 orders by `openPerUser`. When no bound can be proven, that is an error (`S0005`). An action may call another module's action through a call local (`outcome : Payments.Outcome = Payments.charge(id, amount)`); the question about it uses the callee's own contract for the result and the callee's state after. `tests/projects/tips` is a small example: it charges a tip through Payments, and `usef verify` proves its implementation makes the call once, with the contract's arguments, and only after the checks that don't need its result (see `crates/usef_verify/VERIFY.md`). When the called action can fail, its error passes through: the caller fails with the same error, changes nothing, and lists the error in its own `errors` line. `tests/projects/booking` holds a seat through a venue that can refuse, and its implementation is proven to pass each refusal on as it came. A lemma about any string is also tried by induction: it holds for `""`, and if it holds for `t` it holds for `c + t` with `c` one character. That is how Std/Text's `foldTwice` and `upperTwice` are proven from the per-character facts `foldJoins`, `foldCharTwice`, `upperJoins` and `upperCharTwice` (which `usef facts` runs on every character). Std's plain lemmas are the one exception to "never assumed": each is proven from the trusted facts and the Std lemmas before it (in `usef consistency` for each Std module a project uses, and in `usef_logic`'s tests), so the other queries may assume them.

When a question about text comes back unknown (usually because Z3 can't use a trusted fact "for every" string), it is asked once more with the real results of Std's text functions (`fold`, `lower`, `upper`, `trim`, `normalize`, `truncate`) on a set of candidate strings: the contract's own strings, a few that fit each string type, known troublemakers, all in upper and lower case, and the functions' results on those. Node runs the functions from the runtime the build ships. Z3 is asked for an example that calls them only on those strings, so every call in it is real, and the answer is reported as "ok: ... a real example". Finding none settles nothing: the answer stays unknown. This needs Node 22.7 or later; without it the answers stay as they were.

Collections are bounded: each map, set and list holds at most 3 entries (`--bound N` to change it). Each question is first asked with one entry per collection, since a small example is as real as a big one and far quicker to find; what that doesn't settle is asked again at the full bound. Shop's 12 questions (Money amounts, `Label` text) are all answered this way. That keeps every query free of quantifiers, so every collection operation is encoded exactly. An answer of "ok" rests on a real example; "no example" means none exists with up to that many entries; anything else is "unknown", never "ok". `crates/usef_logic/ENCODING.md` has the details.

Z3 must be installed (`brew install z3`, or `pip install z3-solver`); set `USEF_Z3` to use one that isn't on the `PATH`.

### Code generation

`usef gen ts <folder> <out>` writes TypeScript for a checked project: one file per module, one per system, and `runtime.ts`. It generates the types, the refinement and rule checks (as branded types with `makeX` and `parseX`), the error types, conversions for each store block (`todosStore(ctx.Postgres)`: refs, rows and checked values, with no reading or saving of their own), the `Api` interface each module's implementation provides, and each system's door, which parses raw input before calling the implementation. Action bodies are not generated: they are the implementation the verifier checks.

Actions return `{ ok: true, value } | { ok: false, error }` and never throw. What an action reaches (other modules, its own state) arrives in a plain `ctx` argument; everything async is a Promise. `crates/usef_codegen_ts/MAPPING.md` has the full mapping.

### Tested facts

`usef facts <folder>` runs every trusted fact (a `trust` line on a `lemma`) that the build can run, with no new syntax: the compiler works out how from the parameter types. When every parameter can be listed (`Bool`, variants without fields, an `Int` with both bounds written, one character) and there are at most 2,000,000 combinations, it runs every case. Otherwise it runs samples, the same ones every time: every single character the door lets in, a list of known troublemakers (`ß`, `İ`, final sigma, combining accents and more), then 100,000 mixed strings from a fixed seed, with the first few of each parameter tried in every combination. Inputs the door would reject are skipped, since no request can hold them. Each fact is reported as `tested (every case: N inputs)`, `tested (samples: N inputs)` or `FAILED at "ẞ" (U+1E9E)`, and a failure fails the run. Facts that can't run stay `trusted` and the report says why: a fact about the outside world (it reads state or calls a function without a body outside Std), one with type parameters, or one over a type it can't make inputs for yet. It needs Node 22.7 or later. `tests/projects/facts/` plants a wrong fact to show a failure.

Trust lines are also checked where they can be, in every build. Each external module gets `checked(api)`, and a system's door wraps every provider in `ctx` with it. So every answer a provider gives is checked against its contract: a time past 9999, a session id the `Id` type rules out, or a transaction outcome the contract doesn't list. Such an answer stops the request with a `$.Defect` that names the call and the trust line it broke. Answers that hold a type only the provider can look inside (such as a Postgres `Cell`), or a type parameter, pass through unchecked. A trusted fact about what a provider does, such as `read(text(n), write(text(n), v)) == v` in Postgres, becomes `Postgres.providerFacts(api)`: tests the package runs against its own provider before publishing, and a project can run against its own setup (the node tests run them against the in-memory Postgres, and against one that trims text, which fails). `usef facts` lists these as trusted, with how to run them.

    cargo run -p usef_cli -- facts tests/projects/shop

### Verification

`usef verify <folder> <impl.ts>...` proves that each action's implementation keeps its contract: it fails with the first `fails` line that fires (and changes nothing), it writes only what `changes` allows, and on success every `then` line, every invariant and every rule holds. Each answer is one of four:

- **proven**, for every state. A path the proof for every size can't settle is checked for states with up to 3 entries per collection (`--bound N`), and the answer says which paths that covers;
- **counterexample**, with the contract line it breaks and a line-by-line trace of the input, the state before, the values along the path and the result;
- **unknown**, with the reason. Unknown never counts as proven;
- **not verified**, for what the verifier can't check yet, such as an action that must keep a rule about `Clock.now()`. Like unknown, it fails the run.

A read (`pub fn`) is proven to return exactly what its definition says, at one moment, though other requests run between its storage calls.

    cargo run -p usef_cli -- verify tests/projects/todo tests/codegen/todo/impl/todos.ts

The report has one line per action, with ✓ (green for every state, yellow up to a bound), ✗ or ?, the details under it, what is trusted, and a summary with the time taken. On a terminal it is in colour (not with `NO_COLOR`) and shows each action's progress while it runs. Paths and solver queries run in parallel, one Z3 per core (`USEF_JOBS`), and Z3's definite answers are cached by exact query in `~/.cache/usef/z3` (`USEF_CACHE=off` turns that off); see "Speed" in `crates/usef_verify/VERIFY.md`.

The shop example (`tests/codegen/shop/impl/shop.ts`) has `cancel` and the read `open` proven for every state, with variants (`Status.Open`) and json columns. `place`, which counts the user's open orders through a search and gets a price per cart line in a `for`, is proven for every state too: two facts about counts and finds tie what the code computed to what the contract says (`crates/usef_logic/BUILTIN.md`; each is proven by Z3 in the tests, not assumed). The library example (`tests/codegen/library/impl/library.ts`) uses the same two facts for `borrow`. The tickets example (`tests/codegen/tickets/impl/tickets.ts`) keeps its limit at 2, within the bounded pass, so its planted bugs get counterexamples and not only an unknown.

The verifier has no storage module built in. For each module a store block names, it first proves from that module's own contract what its functions do to its rows (a read of one row, a search, a commit and what each outcome of the commit promises), and then uses only what was proven, whatever the functions are called (`crates/usef_verify/src/meaning.rs`). A copy of the Postgres contract under other names gives the same answers, and a copy that promises less loses exactly the proofs that needed the missing promise (`crates/usef_verify_ts/tests/storage.rs`). After a call to any module's action, the code knows that action's `then` lines, and what its `fails` lines say about the result or the error it got (`tests/calls.rs`).

All five todo actions and the read `mine` are proven for every state, including `TooMany`, which needs 100 todos, with other requests running between any two calls. The todo implementation reads and saves through `Postgres` like any external module: it searches, then commits a transaction that holds only if what it read is still true, tries again on a conflict, and stops on an unknown outcome. Each storage call is a step where other requests may have changed anything the rules allow, and the contract is checked at the step where the transaction commits. Without the scan in `add`, another request can slip in the 100th todo between the search and the commit; the verifier shows that with 100 real todos. When an example needs a big state, the path is replayed exactly on one that big, and only a confirmed example is reported. The read `Todos.mine` is proven too: it searches the user's todos, gets each one, and then commits a read-only transaction that holds only if the search and every row read are still true, so what it returns is the user's todos at that moment. Returning other users' todos, dropping some, searching the wrong column, or skipping that check each give a counterexample. It assumes that external reads such as `Clock.now()` are stable within one request and that `$.newId()` returns a fresh id, and lists each under "trusted, not proven" with the actions that rely on it. `crates/usef_verify/VERIFY.md` has the method, the subset and the limits.

## Tests

    cargo test --workspace

The logic core's and the verifier's tests run Z3 and are skipped when it isn't installed (CI sets `USEF_REQUIRE_Z3=1` so they can't be skipped there). The `usef facts` tests need Node 22.7 or later and are skipped without it (CI sets `USEF_REQUIRE_NODE=1`).

`tests/corpus/` holds every example from the spec and the standard library doc (all must parse). `tests/edge/` holds edge cases (see `tests/reference/README.md` for which must be rejected). `tests/reference/` holds the frozen v0.3 grammar and the Python reference parser. For each `.usef` file, the `.tokens` file is the reference token stream and the `.tree` file is the reference syntax tree (or `REJECT`). The Rust lexer and parser must reproduce both exactly. To regenerate them (Python 3, `pip install lark`):

    python3 tests/reference/dump_tokens.py tests/corpus/*.usef tests/edge/*.usef
    python3 tests/reference/dump_tree.py tests/corpus/*.usef tests/edge/*.usef

`tests/projects/todo/` is the spec's complete example and `tests/projects/shop/` a second one that uses more of the language; both must check with no problems.

`tests/codegen/<project>/ts/` holds the TypeScript generated for each sample project, and `cargo test` fails if the output changes. After an intended change, run `USEF_UPDATE_GOLDEN=1 cargo test -p usef_codegen_ts` and review the diff. The same folder typechecks that output under strict settings and runs it against small hand-written implementations (Node 22):

    cd tests/codegen && npm ci && npm run check && npm test

## Diagnostic codes

`L` codes come from the lexer (`crates/usef_syntax/src/lexer.rs`), `P` codes from the parser (`crates/usef_parser/src/codes.rs`), `V` codes from project loading (`crates/usef_project/src/lib.rs`), `C` codes from the type checker (`crates/usef_check/src/codes.rs`) `S` codes from the consistency check (`crates/usef_cli/src/main.rs`), `G` codes from code generation (`crates/usef_codegen/src/lower.rs`), `T` codes from reading TypeScript implementations (`crates/usef_verify_ts/src/lib.rs`) and `I` codes from the verifier (`crates/usef_verify/src/prove.rs`). Common mistakes, such as chained comparisons or a lambda on the next line, have their own code and a hint.

