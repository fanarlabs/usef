# Facts the encoding states, and why each is true

Without a bound, a count is a function the solver knows little about, and a `.find` is a value with a first matching index (`ENCODING.md`, "Without a bound"). Some true things about them need a step the solver doesn't take by itself, so the encoding states them. This file lists those facts. None is assumed: each has a proof in `src/builtin.rs` as solver queries, and a test asks Z3 every one of them. Each proof also has controls, the same query with a needed assumption dropped, which must fail, so a proof can't pass by being empty.

A fact stated here can only add true things. If it were false, a wrong "proven" could follow, which is why each one is proven first and why they are few.

## SUBSET: what is counted by one count and also by another

**In words.** If every key that count A counts is also counted by count B, then A is at most B. Both ways round: if they count the same keys, they are equal.

**Why it is needed.** Code often counts what a search returned (`$.count(s.values(rows), ...)`), and the contract counts over the whole state (`orders.values.count { ... }`). Once a transaction confirms the search and the rows, both count the same keys. The solver can see "the same keys" at any one key, but not "so the same number": that takes an argument one key at a time.

**How it is stated.** For each ordered pair of counts written outside any quantifier, over keys of one sort, with `d` a new constant:

    count_a <= count_b   or   d counts in a and not in b

So the solver has only to look at one key `d`. If A's keys are all B's, the second part is impossible and `count_a <= count_b` follows. If they aren't, the fact says nothing. At most 8 counts are paired; past that the fact is left out, which only loses facts.

**Proof.** Number any finite list of keys from 0. `countA(i)` is how many of the first `i` are in A, written as the loop it is, and `countB` the same for B, for any two conditions at all. Claim: if every key in A is in B, `countA(n) <= countB(n)`. By induction on `n`:

- no keys: both are 0;
- one more key: if it held for the first `k` and the next key is in B whenever it is in A, both sides grow by the same amount or B's grows alone.

Control: without "A is inside B", the step has an example.

Counts in the encoding are of finite collections (a map's entries, a set's elements, a list's indices), so a count is `countA(n)` for some list of its keys.

## FIRST: two finds over the same matches

**In words.** `.find` gives the element at the first index that matches, or nothing. If two finds have the same matching indices, and the same element at each match, they give the same answer.

**Why it is needed.** Code reads a row per element in a loop and then finds the first element whose row is missing; the contract finds the first element missing from the state. After the transaction confirms the rows, the same indices match. The solver has the facts to conclude the two firsts are the same index, but in a real query it doesn't find the instances in time.

**How it is stated.** For each pair of finds over lists with results of one type, with `d` a new constant:

    find_a = find_b   or   d matches in one only   or   d matches and the elements there differ

**Proof.** Straight from how a find is stated (the two forms the logic core and the verifier write: by a first index, or by its element): if the same indices match with the same elements, the results can't differ. All three pairings of the two forms are proven. Controls: without "the same indices match", and without "the same elements", there is an example.

## INJ: two counts over different kinds of keys

**In words.** Count A counts keys of one kind (rows, found by where they are kept) and count B keys of another (orders, found by their id). If every key A counts can be sent to a key B counts, and no two are sent to the same one, A counts at most as many as B. Both ways round: as many.

**Why it is needed.** Code counts rows of a table; the contract counts entries of a state. A store line says the table holds exactly one row for each entry, which is a way to send each row to its entry and back. SUBSET can't say this: its two counts are over the same keys.

**How it is stated.** The way to send keys comes from a known fact that two built sets are equal, `setA(..) == setB(..)` (a store line is one): an element of A's source gives a member, and that member names the element of B's source it came from. For each such fact, and each pair of counts written outside any quantifier over the two sources' sorts, with `d1` and `d2` new constants:

    count_a <= count_b   or   d1 counts in a and where it is sent doesn't count in b
                         or   d1 and d2 both count in a, differ, and are sent to the same key

If A's keys are all sent into B's and no two to the same key, the last two parts are impossible and `count_a <= count_b` follows. If not, the fact says nothing.

**Proof.** In two parts, each by induction, for any conditions and any way of sending keys at all.

REMOVE: take a key `c` that B counts out of B. Then B counts exactly one fewer. Along B's keys numbered from 0: after the first `t` keys the two counts differ by one if `c` is among them and are equal if not; one more key keeps that.

INJ, along A's keys numbered from 0, for every B at once. No keys: A counts 0. One more key `k`: if A doesn't count it, nothing changes. If it does, take the key it is sent to out of B. Every earlier key A counts is sent into what is left, because no two keys are sent to the same one. So by the claim for the earlier keys, they are at most one fewer than B counts (REMOVE), and with `k` at most as many.

Controls: when two keys may be sent to the same key, and when a key may be sent outside B, the step has an example.

## What these facts can't do

They never make a wrong program pass. A count over the wrong filter, a transaction that doesn't confirm the search, or a find for the wrong thing leaves a key or an index where the two sides differ, and the fact then says nothing about them. `crates/usef_verify_ts/tests` plants each of those bugs in the shop and the library examples and checks that none is proven.
