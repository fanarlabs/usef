# How contracts become solver queries

`usef_logic` writes SMT-LIB text; `usef_solver` runs Z3 on it. This file says what each part of a contract becomes, and what the answers mean.

## Answers

Each query asks whether an example exists: a state (and, for an action, inputs and an outcome) that meets every fact in the query.

| Z3 says | Reported as | Why it can be trusted |
|---|---|---|
| sat, nothing loose | ok | The model is a real example: every operation below is exact, and every `Id` in it was checked (see "Ids"). |
| sat, something loose | unknown | The model may break a part that was encoded loosely (listed in the message), so it isn't shown as an example. |
| unsat | problem | Loose parts only drop facts, so they can't cause unsat. The clash is shrunk to the facts it needs, and those lines are shown. |
| unsat, and a clashing fact counts entries | unknown | With at most N entries, `size >= 100` can't hold, but a bigger example may exist. |
| unknown or timeout | unknown | |

"No example" always means no example with up to N entries in each collection (`--bound`, default 3), and the message says so.

## Bounded collections

Every map, set or list that is state, an input, a result or a local gets N symbolic entries: for entry i, a presence flag `has_i`, a key `key_i` and (for a map) a value `val_i`. Present keys are distinct, and the collection *is* those entries: the array equals the chain of `store`s of the present entries over an empty array. A list is a `Seq` of length at most N. A collection reached through another (a map's value that is a set) gets its own N entries the first time it is used.

So nothing needs a quantifier: an operation over a collection is a formula over its N entries. A collection built by an operation (`filter`, `map`, `keys`, `values`, `List.of`) is a list of (guard, key, element) items over the same entries, turned into an array or sequence only when something needs one.

| Operation | Encoding (exact, given the bound) |
|---|---|
| `x in s`, `m[k]` | `select` on the array; on a built collection, `or` over items of `guard and elem = x` |
| `.all { p }` | `and` over items of `guard => p(elem)` |
| `.any { p }` / `.none { p }` | `or` over items of `guard and p(elem)`, negated for `none` |
| `.filter { p }` | the same items, guard `guard and p(elem)` |
| `.map { f }` | the same items, element `f(elem)` |
| `.keys`, `.values` | the same items, element the key or the value |
| `.toSet`, `.toList` | the same items, as a set (equal ones count once) or as a list (each element once) |
| `.indexed` | the list's items, each under its position as key |
| `.flatMap { f }` | for each item, the items of `f(elem)`, guard `guard and inner guard` |
| `.count { p }` | sum over items of `ite(guard and p(elem), 1, 0)`; for a set, an item equal to an earlier present one counts 0 |
| `.size` | `seq.len` for a list; otherwise as `count` with `p = true` |
| `.sum` | sum over items of `ite(guard, elem, 0)` (Decimal sums are Real) |
| `.find { p }` | the first item with `guard and p(elem)`, as an `ite` chain ending in none |
| `.isDistinct` | pairwise: two present items differ |
| `.sortedBy { k }` | a fresh list with the same number of elements, each from the source, each source element as often as in the source, and `k` non-decreasing |
| `.take(n)`, `.takeLast(n)` | `seq.extract` with `n` clamped to `0..len` |
| `List.of`, `Set.of`, `.empty()` | items with guard `true`, or none |
| `==` on collections | array or sequence equality (extensional, exact) |

## Without a bound

The verifier (`usef verify`) first tries to prove each path for collections of every size, with `Enc::new_unbounded` (`src/enc/unbounded.rs`). Only "no example" is used there; everything else falls back to the bounded encoding above.

- A map, set or list is its array or sequence, with no entries made up. An operation over its elements has one bound variable (a key, a set element or a list index): `.all` is `forall`, `.any` and `in` on a built collection are `exists`, `.filter` and `.map` change the item's guard and element as before, and a built set or map is a `lambda`.
- A set built from other collections (`m.map { .. }.toSet`, `m.values.toSet`, a `.flatMap`) is a function of everything it reads, `set!n(m, ..)`, so two sets built the same way from equal parts are equal. Two facts say what is in it, for every argument: each element of the source that passes puts its value in the set, matched where the source is read at that element (`select m k`); and each value in the set comes from an element that a function of the value names (`from!n(m, y)`). Stated this way the solver never has to search for the element: a plain "for every value, some element gives it" in both directions sends it round in circles, and never finishes.
- A list built from a list by `.filter` and `.map` is the solver's own fold over the source, `seq.foldl`, appending each element that passes. It works through equalities: once a list is known to be `List.of(a, b, c)`, its filter is known too. A list built from a map or a set has no order of its own and isn't stated.
- `.flatMap` has one bound variable for the outer collection and one for each inner one; `.all`, `.any`, `in` and a built set quantify over all of them. Counting, summing, sorting or `.find` over what it built isn't stated (loose). `.indexed` is the list's index as the key. `.toList` of a set built by `map` isn't stated either: one value may come from two elements.
- `.count` and `.size` are functions. The condition is kept with the bound variable as a hole, and every other part becomes an argument, so `m.values.count { it.owner == u }` is `count!3(m, u)`, and two counts of the same shape are one function. Its facts: never negative; an element that counts makes it at least 1; and for each write `x = store(y, k, v)` the verifier made, `count(x, ..) = count(y, ..) - [k counted in y] + [k counts in x]`, which holds because the condition reads the map only at the bound key. Two more: a count of at least 1 names an element that counts (`witness!n`, the same arguments); and a count against an optional value, `it.owner == Session.user()`, equals the count of the same shape against a plain value when that one is used too, at `some(x)`. The size of a filtered collection is the count of what passes, and a function with no parameters is looked through to its body, so `mine().size` is a count.
- A value made up inside a quantifier (a part encoded loosely) is a function of the bound variables, never one value for all of them.
- `Id` is a free predicate plus its length, which is weaker than the regular expression and keeps it out of quantifiers.
- `.sum` over a list is a recursive function per term shape, `sum!n(args, j)`: the sum over the indices below `j` (`define-fun-rec`), applied at the list's length. The solver unfolds it as far as a proof needs.
- `.find` over a list is a new value with a first matching index: that index matches, no earlier one does.
- `.isDistinct` over a list is one `forall` over two indices.
- `.sortedBy { k }` over a list is a new list as long as the source, with index maps both ways (`from!n`, `to!n`, so no `exists`), and `k` non-decreasing over every pair of indices. A sort written twice over the same list and key is one list. That equal elements appear equally often is not stated, which only loses facts.
- Two counts written outside any quantifier are compared: one is at most the other, or some key counts in the first only (a new constant names it). Two finds over lists are compared the same way: the same result, or some index where their matches or elements differ. `BUILTIN.md` has both facts and their proofs, which the tests run.
- Still loose: sums over sets and maps, sorting a filtered list, and counting a set built by `map`.
- `USEF_DEBUG_PROOF=<folder>` writes each consistency question's proof query there.

`Enc::new_pinned(p, n)` is the verifier's replay: the same encoding, but each map state before is exactly `n` copies of one value under plain keys, listed as its entries, so operations over it are exact sums and conjunctions; the `Id` check is spelled out; and a count over any other collection is marked loose. An example there is a real one.

## Size bounds

An exposed function that returns a whole collection with no written size bound gets one question per candidate `N`: can its result hold more than `N` elements, in a state where the rules hold? Only the proof without a bound settles it; the bounded script would say nothing about `N` above the bound. The candidates are the numbers that a rule compares a count or a size with (`countFor(t.owner) <= 100` gives 100), smallest first; the smallest one proven is reported. For `Todos.mine`, a count above 100 names a todo of the user (the witness), and `limitPerUser` at that todo caps the same count at 100.

## Types

| Usef | SMT |
|---|---|
| `Int`, `Time`, `Duration` | `Int` (milliseconds); `Time` within year 0..9999, `Duration` within ±10,000 years |
| `Decimal` | `Real` |
| `String`, `Id` | `String` |
| `Bool` | `Bool` |
| `T?` | a datatype per inner sort: `none` or `some(val)` |
| records, errors, variants, `{ a: T }` | datatypes, one per type and type arguments |
| `List<T>`, `Set<T>`, `Map<K, V>` | `Seq T`, `Array T Bool`, `Array K (Opt V)` |
| opaque types | uninterpreted sorts |

Every value gets its type's facts: refinements, record rules, field types, and those of its entries.

### Ids

An `Id` is 1 to 128 characters from `[A-Za-z0-9_.:-]`. Z3 is slow on that check when strings meet other strings, so it starts as a free flag per `Id`, and a query is asked up to three times:

1. every `Id` one of a few plain names (`id0`, `id1`, ...) or a valid literal from the contract: any example is real;
2. each flag free: no example here means none at all; an example counts only if each flag matches its string;
3. the check written in full.

## Functions, lemmas and the rest

- A function with a body is inlined at each call (the checker rules out recursion). A function without one is an uninterpreted function; only the trusted lemmas of its module say anything about it, as `forall` facts. Lemmas that are generic or about collections are left out (listed as loose). Std's plain lemmas are stated the same way, once proven: when a lemma is being proven, only the Std lemmas before it (and those of other Std modules) are, so none is used to prove itself.
- A plain lemma is asked as "can it be false", first for collections of any size, then by induction on its first parameter of type `String` (two queries: the parameter is `""`; the parameter is `c ++ t` with `str.len c = 1`, and the lemma holds for `t` with the other parameters the same). Unsat for both proves it for every string. Induction on a refined string isn't tried: the shorter string may not be of the type.
- `it.matches("...")` becomes a Z3 regular expression (classes, ranges, `\s`, escapes, quantifiers, `{m,n}`). A pattern it can't read is loose.
- `.scale` is exact for up to 12 decimal places.
- `eventually(c, d)` is about later states, so any state now can still meet it: it is a free flag.
- Calling another action in a local: only the type of its result is known (loose).

## Real results

`real.rs`. A query that calls Std's text functions also keeps a second form (`Query::witness`): the same assertions without the trusted lemmas about those functions, and the list of its calls of them. Given a table of real results (`real::Call`), each call becomes a fresh constant held to one row of the table: `(or (and (= arg "A") (= r "a")) ...)`. The solver then sees no function at all, only strings, and any model is real. The first 8 rows a call are tried first, then 32, then all: a smaller search is far faster and its examples are as real. `.scale` is made exact by asking every scaled number to have at most 12 places. Unsat here means nothing.

## Actions

"Can it succeed" holds: the types and rules before, the inputs' and locals' types and values, `needs` (and `on` for an auto action), no `fails` line firing, the result's type, the frame, `then`, and the types and rules after.

The frame says what `changes` allows:

- a state not named is unchanged: after is before;
- `x[k]`: after is `store(before, k, v)` for a fresh `v` (any value, or none);
- `x[k].f`: as above, but `v` keeps the entry's presence and its other fields;
- `x`: after is any value of its type;
- a deeper place, or `.each`: any value of its type (loose).

The after map's entries are the before entries at their after values, plus each changed key that wasn't there.

"Can this `fails` line fire" holds the before part, `needs`, the earlier lines not firing, and this line firing. A line that can't fire is a warning.

Migrations are not checked yet.

After a field change (`changes { orders[id].status }`), only the changed fields of the changed entry and its type's rules are asserted again for the after state; every other part kept its type from before. That keeps the after state's facts as small as the change.
