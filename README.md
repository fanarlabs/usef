# Usef

**Read the contract, not the code.**

Usef is a small language for saying what your backend must do. You write a short contract, with your AI's help. Your AI writes ordinary TypeScript. Usef then proves that the code keeps the contract, and when it can't, it tells you which line of the contract the code doesn't live up to.

Say it like "Yousef".

> **Research preview.** Try it, break it, tell us what you think. Don't use it in production.

## Why

AI can write code faster than anyone can review it, and tests only cover the cases somebody thought of. A contract is short enough to read in full and precise enough to check the code against.

Take a todo app where each user may have at most 100 todos. Someone has 99, and their phone and laptop each add one at the same moment. Both requests count 99, both save, and now there are 101. A simple test runs one request after the other, so it never sees this. Usef does.

## What a contract looks like

This is the action that adds a todo, from [`todos.usef`](tests/projects/todo/todos.usef):

```
rule limitPerUser = todos.values.all { t -> countFor(t.owner) <= 100 }

pub action add(title: Title)
  -> todo: Todo
  errors NotSignedIn | TooMany
{
  user : Session.UserId? = Session.user()

  fails {
    NotSignedIn() when user == null
    TooMany(100)  when before.countFor(user) >= 100
  }
  changes { todos[todo.id] }
  then {
    todo.id          == Ids.fresh()
    todo.id !in before.todos
    todo.owner       == user
    todo.title       == title
    todo.done        == false
    todo.createdAt   == Clock.now()
    todo.completedAt == null
    after.todos[todo.id] == todo
  }
}
```

- `fails` says when it refuses, and with which error. The first line that fits wins.
- `changes` lists everything it may touch. All else must stay as it was.
- `then` says what is true afterwards.
- `rule` must hold after every action, whatever else is running.

It says nothing about how. That's the code's job, and the code is what gets checked.

## Build it

You need:

- [Rust](https://rustup.rs) 1.88 or later
- [Z3](https://github.com/Z3Prover/z3), the solver that does the proofs: `brew install z3`, or `pip install z3-solver`
- [cvc5](https://github.com/cvc5/cvc5/releases) 1.5 or later, optional: a second solver that finds the example when code is wrong. Without it wrong code is still refused, with the check it fails and no example
- [Node](https://nodejs.org) 22.7 or later, only for `usef facts` and the TypeScript tests

```sh
git clone https://github.com/fanarlabs/usef
cd usef
cargo install --path crates/usef_cli --locked
```

That puts `usef` on your `PATH`. If Z3 isn't on your `PATH`, set `USEF_Z3` to where it is; the same goes for cvc5 and `USEF_CVC5`.

## Try it on the todo app

Check the contract, then prove the code:

```sh
usef check tests/projects/todo
usef verify tests/projects/todo tests/codegen/todo/impl/todos.ts
```

```
  ✓ Todos.mine      proven for every state
  ✓ Todos.add       proven for every state
  ✓ Todos.complete  proven for every state
  ✓ Todos.remove    proven for every state
  ✓ Todos.purge     proven for every state
  ✓ Todos.restore   proven for every state
```

Now put the bug in. In `add`, in [`todos.ts`](tests/codegen/todo/impl/todos.ts), stop the transaction from checking that the search it relied on is still true:

```diff
         new Map([[at, null]]),
-        [{ table: "todos" as Postgres.Name, filter: mine, found }],
+        [],
```

Run `usef verify` again (`--only add` checks just that action). It is no longer proven, and the answer names the check that doesn't hold up:

```
  ? Todos.add  unknown
      the path succeeding at line 90: the solver couldn't decide:
      `fails` line `TooMany(100) when before.countFor(user) >= 100` doesn't fire
```

That is the bug: the code can no longer show that the user had fewer than 100 todos at the moment it saved. For now `usef` says which check it couldn't decide and not yet the steps that break it; see "Where this stands" in [`VERIFY.md`](crates/usef_verify/VERIFY.md).

## Use it in your own project

A project is a folder of `.usef` files, one module per file, with a `usef.toml` that lists the outside modules you trust:

```toml
trust = ["Clock", "Session", "Postgres", "Ids"]
```

The easiest start is to copy [`tests/projects/todo`](tests/projects/todo) and change `todos.usef`.

1. **Write the contract.** Describe what you want to your AI and let it draft the `.usef` file, with the examples in [`tests/projects`](tests/projects) to follow. Read it closely. This is the part that has to be right.
2. **Check it.** `usef check my-app` finds mistakes in the contract. `usef consistency my-app` looks for rules that contradict each other and actions that can never succeed.
3. **Generate the TypeScript.** `usef gen ts my-app my-app/ts` writes the types, the input checks and the interface to implement. It has no npm dependencies.
4. **Let your AI write the code.** It fills in that interface. Give it [`VERIFY.md`](crates/usef_verify/VERIFY.md), which describes the TypeScript the verifier can read, and [`todos.ts`](tests/codegen/todo/impl/todos.ts) as an example.
5. **Prove it.** `usef verify my-app path/to/code.ts`. If something isn't proven, paste the answer back to your AI and run it again.

To run the app, you also supply the code behind each outside module, such as `Postgres`, `Clock` and `Ids`. For now this repo only has an in-memory Postgres, meant for tests.

## Commands

| Command | What it does |
|---|---|
| `usef check <folder>` | Checks the contracts: names, types, errors, trust |
| `usef consistency <folder>` | Asks whether the contracts can hold together at all |
| `usef gen ts <folder> <out>` | Writes the TypeScript types, input checks and interfaces |
| `usef verify <folder> <impl.ts>...` | Proves the code keeps the contracts |
| `usef facts <folder>` | Runs the trusted facts that can be tested, on every case or on samples |
| `usef obligations <folder>` | Lists what the verifier has to prove |

Run `usef` on its own for the full list and the options.

## What the answers mean

| Answer | Meaning |
|---|---|
| **proven for every state** | Holds for any amount of data, with other requests running in between |
| **proven up to 3 entries** | Holds for small states only. The run still passes, so read the report |
| **counterexample** | The code breaks the contract, and here are the steps |
| **unknown** | It couldn't decide, and names the check it is stuck on. This fails the run. Wrong code gets this answer for now |
| **not verified** | It can't check this yet. This fails the run |

The report ends with what was trusted and not proven, such as "`Clock.now()` gives the same answer throughout one request".

A proof shows that the code keeps the contract. It can't show that the contract says what you meant. You also still trust Usef itself, Z3, your runtime and your database.

## What doesn't work yet

- The verifier reads a limited set of TypeScript. It tells you where it can't follow.
- For a bug in a bigger action it often answers "unknown", without the steps.
- Promises about the future (`eventually`) can be written but aren't proven.
- There's no ready-made adapter for a real Postgres database.
- There's no one-step install and no built-in integration for AI tools.
- TypeScript is the only language it generates and checks.

## Examples

Each has a contract in `tests/projects` and code in `tests/codegen`.

| Example | Shows |
|---|---|
| [`todo`](tests/projects/todo) | A limit per user that holds when requests overlap |
| [`shop`](tests/projects/shop) | Orders with prices, reading one row per cart line |
| [`library`](tests/projects/library) | Loans, with a limit per reader |
| [`booking`](tests/projects/booking) | Calling another service that can fail |
| [`tickets`](tests/projects/tickets) | A seat sold once and at most 2 tickets each, when requests overlap |
| [`tips`](tests/projects/tips) | Charging through a payment provider at most once |

## Work on Usef

```sh
cargo test --workspace
cd tests/codegen && npm ci && npm run check && npm test
```

The Rust suite runs many real proofs and takes about half an hour on GitHub's machines. [`docs/INTERNALS.md`](docs/INTERNALS.md) explains the crates, the verifier and the tests.

The website is in [`site`](site).

## License

Usef is open source under the [Apache License 2.0](LICENSE). Copyright 2026 Fanar, LLC.
