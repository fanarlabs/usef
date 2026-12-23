// The implementation of the Todos contract, as an AI would write it
// against the generated code. `usef verify` checks it against todos.usef.
//
// Other requests can run between any two calls to Postgres, so each action
// reads, then commits a transaction that holds only if what it read is
// still true. On a conflict it looks again; when the outcome is unknown it
// stops, because retrying could apply the change twice.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Todos from "../ts/todos.js";

export const impl: Todos.Api = {
  async mine(ctx) {
    const user = await ctx.Session.user();
    if (user === null) return [];
    const s = Todos.todosStore(ctx.Postgres);
    const mine = s.where.owner(user);
    while (true) {
      // each get may see another moment: a read-only transaction then
      // checks that the search and every row read still hold together
      const found = await ctx.Postgres.search(s.place.name, mine);
      const rows = new Map<Postgres.Ref, Postgres.Row | null>();
      for (const r of found) rows.set(r, await ctx.Postgres.get(r));
      const t = await ctx.Postgres.transaction(rows, [{ table: s.place.name, filter: mine, found }], new Map());
      if (t.ok && t.value._tag === "Committed") return s.values(rows);
    }
  },

  async add(ctx, title) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const s = Todos.todosStore(ctx.Postgres);
    const mine = s.where.owner(user);
    while (true) {
      const found = await ctx.Postgres.search(s.place.name, mine);
      if (found.size >= 100) return $.err(Todos.TooMany(100 as Todos.Limit));
      const todo: Todos.Todo = {
        id: $.newId(),
        owner: user,
        title,
        done: false,
        createdAt: await ctx.Clock.now(),
        completedAt: null,
      };
      const ref = s.ref(todo.id);
      const r = await ctx.Postgres.transaction(
        new Map([[ref, null]]),
        [{ table: s.place.name, filter: mine, found }],
        new Map([[ref, s.row(todo.id, todo)]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(todo);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async complete(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const s = Todos.todosStore(ctx.Postgres);
    const ref = s.ref(id);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Todos.NotFound(id));
      const todo = s.value(row);
      if (todo.owner !== user) return $.err(Todos.NotYours(id));
      const completedAt = todo.completedAt ?? (await ctx.Clock.now());
      const r = await ctx.Postgres.transaction(
        new Map([[ref, row]]),
        [],
        new Map([[ref, s.row(id, { ...todo, done: true, completedAt })]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async remove(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const s = Todos.todosStore(ctx.Postgres);
    const ref = s.ref(id);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Todos.NotFound(id));
      const todo = s.value(row);
      if (todo.owner !== user) return $.err(Todos.NotYours(id));
      const r = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async purge(ctx, id) {
    const s = Todos.todosStore(ctx.Postgres);
    const ref = s.ref(id);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.ok(undefined);
      const todo = s.value(row);
      // the `on` facts, checked again: they hold for the row the transaction relies on
      const completedAt = todo.completedAt;
      if (completedAt === null) return $.ok(undefined);
      if ((await ctx.Clock.now()) - completedAt < 30 * 24 * 60 * 60 * 1000) return $.ok(undefined);
      const r = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async restore(ctx, todo) {
    const s = Todos.todosStore(ctx.Postgres);
    const ref = s.ref(todo.id);
    while (true) {
      const r = await ctx.Postgres.transaction(new Map(), [], new Map([[ref, s.row(todo.id, todo)]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
