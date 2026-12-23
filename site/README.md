# Landing page

`index.html` is the whole page: no build step and no dependencies apart from two Google Fonts. Open it in a browser to see it.

`NAME` and `CMD` at the top of its script set the product name and the command. The name is also written in the meta tags and the "Say it like Yousef" line. The GitHub address appears three times in the HTML.

The page makes claims about the tool, so update it when they change:

- The contract and TypeScript come from `tests/projects/todo/todos.usef` and `tests/codegen/todo/impl/todos.ts`.
- The bug is that same `add` with `[]` in place of `[{ table: s.place.name, filter: mine, found }]` in its transaction. The counterexample is what `usef verify` prints for it, shortened.
- "60 of 70 orders" comes from running two `add` calls from 99 todos in every order their four calls each can take, against `postgres-memory.ts`.
- "Works now" and "Not yet" describe the code as of commit 14c5d6c.
