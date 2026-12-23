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

## What these facts can't do

They never make a wrong program pass. A count over the wrong filter, a transaction that doesn't confirm the search, or a find for the wrong thing leaves a key or an index where the two sides differ, and the fact then says nothing about them. `crates/usef_verify_ts/tests` plants each of those bugs in the shop and the library examples and checks that none is proven.
