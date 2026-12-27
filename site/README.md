# Landing page

`index.html` is the whole page: no build step and no dependencies apart from two Google Fonts. Open it in a browser to see it. The live site serves this folder from `main`, so a merge publishes it.

The page teaches one example from start to finish, so update it when these change:

- The contract is `tests/projects/tickets/tickets.usef`, all of it, a few lines at a time.
- The code is `buy` from `tests/codegen/tickets/impl/tickets.ts`, lines 46 to 74, with line 66 changed from `new Map([[at, null]])` to `new Map()`. The line numbers on the page and in the output are that file's.
- The output is what `usef verify` prints for that code, for the correct code, and for the code with line 67 changed to `[]`, on 4 cores with cvc5 1.5.0 and the answer cache off. Cuts are marked with "…" or said in a note.
- "60 of 70 orders" comes from running two `buy` calls for one free seat, with line 66 changed, in every order their four calls each can take, as `tests/codegen/tickets.test.ts` does. `RUNS` in the page's script holds the result of each order.
- "What works today" describes the code with the tickets example in it.
