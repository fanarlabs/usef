// The implementation of the Todos contract, as an AI would write it
// against the generated code. `usef verify` checks it against todos.usef.
//
// The contract's store line says how todos are kept in Postgres:
//
//   store Postgres.table("todos") = todos.map { (id, todo) -> List.of(..) }.toSet
//
// The code below builds and reads those rows itself. Nothing tells the
// verifier what a row means: it proves, from the store line and from
// what Postgres promises, that the rows written are the todos the
// contract asks for.
//
// Other requests can run between any two calls to Postgres, so each action
// reads, then commits a transaction that holds only if what it read is
// still true. On a conflict it looks again; when the outcome is unknown it
// stops, because retrying could apply the change twice.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Todos from "../ts/todos.js";

type Ctx = { readonly Postgres: Postgres.Api };

// where the todo with this id is kept
function ref(ctx: Ctx, id: Todos.TodoId): Postgres.Ref {
  return {
    table: "todos" as Postgres.Name,
    key: [Postgres.key(ctx, id, Postgres.id("id" as Postgres.Name))],
  };
}

// a todo as a row, column by column, as the store line says
function row(ctx: Ctx, todo: Todos.Todo): Postgres.Row {
  return [
    Postgres.key(ctx, todo.id, Postgres.id("id" as Postgres.Name)),
    Postgres.put(ctx, todo.owner, Postgres.id("owner_id" as Postgres.Name)),
    Postgres.put(ctx, todo.title, Postgres.text("title" as Postgres.Name)),
    Postgres.put(ctx, todo.done, Postgres.bool("done" as Postgres.Name)),
    Postgres.put(ctx, todo.createdAt, Postgres.timestamp("created_at" as Postgres.Name)),
    Postgres.put(ctx, todo.completedAt, Postgres.nullable(Postgres.timestamp("completed_at" as Postgres.Name))),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
}

// a row back as a todo
function todoOf(ctx: Ctx, r: Postgres.Row): Todos.Todo {
  return {
    id: ctx.Postgres.read(Postgres.id("id" as Postgres.Name), r[0]!.cell)!,
    owner: ctx.Postgres.read(Postgres.id("owner_id" as Postgres.Name), r[1]!.cell)!,
    title: ctx.Postgres.read(Postgres.text("title" as Postgres.Name), r[2]!.cell)! as Todos.Title,
    done: ctx.Postgres.read(Postgres.bool("done" as Postgres.Name), r[3]!.cell)!,
    createdAt: ctx.Postgres.read(Postgres.timestamp("created_at" as Postgres.Name), r[4]!.cell)!,
    completedAt: ctx.Postgres.read(Postgres.nullable(Postgres.timestamp("completed_at" as Postgres.Name)), r[5]!.cell),
  };
}

export const impl: Todos.Api = {
  async mine(ctx) {
    const user = await ctx.Session.user();
    if (user === null) return [];
    const rows = await ctx.Postgres.table("todos" as Postgres.Name);
    return $.filter($.map($.toList(rows), (r) => todoOf(ctx, r)), (t) => t.owner === user);
  },

  async add(ctx, title) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const mine: Postgres.Filter = {
      col: "owner_id" as Postgres.Name,
      value: ctx.Postgres.write(Postgres.id("owner_id" as Postgres.Name), user),
    };
    while (true) {
      const found = await ctx.Postgres.search("todos" as Postgres.Name, mine);
      if (found.size >= 100) return $.err(Todos.TooMany(100 as Todos.Limit));
      const todo: Todos.Todo = {
        id: await ctx.Ids.fresh(),
        owner: user,
        title,
        done: false,
        createdAt: await ctx.Clock.now(),
        completedAt: null,
      };
      const at = ref(ctx, todo.id);
      // reading the new id's row as "not there" makes the transaction
      // fail if the id is taken after all
      const r = await ctx.Postgres.transaction(
        new Map([[at, null]]),
        [{ table: "todos" as Postgres.Name, filter: mine, found }],
        new Map([[at, row(ctx, todo)]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(todo);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async complete(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const at = ref(ctx, id);
    while (true) {
      const r = await ctx.Postgres.get(at);
      if (r === null) return $.err(Todos.NotFound(id));
      const todo = todoOf(ctx, r);
      if (todo.owner !== user) return $.err(Todos.NotYours(id));
      const completedAt = todo.completedAt ?? (await ctx.Clock.now());
      const t = await ctx.Postgres.transaction(
        new Map([[at, r]]),
        [],
        new Map([[at, row(ctx, { ...todo, done: true, completedAt })]]),
      );
      if (t.ok && t.value._tag === "Committed") return $.ok(undefined);
      if (t.ok && t.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async remove(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const at = ref(ctx, id);
    while (true) {
      const r = await ctx.Postgres.get(at);
      if (r === null) return $.err(Todos.NotFound(id));
      const todo = todoOf(ctx, r);
      if (todo.owner !== user) return $.err(Todos.NotYours(id));
      const t = await ctx.Postgres.transaction(new Map([[at, r]]), [], new Map([[at, null]]));
      if (t.ok && t.value._tag === "Committed") return $.ok(undefined);
      if (t.ok && t.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async purge(ctx, id) {
    const at = ref(ctx, id);
    while (true) {
      const r = await ctx.Postgres.get(at);
      if (r === null) return $.ok(undefined);
      const todo = todoOf(ctx, r);
      // the `on` facts, checked again: they hold for the row the transaction relies on
      const completedAt = todo.completedAt;
      if (completedAt === null) return $.ok(undefined);
      if ((await ctx.Clock.now()) - completedAt < 30 * 24 * 60 * 60 * 1000) return $.ok(undefined);
      const t = await ctx.Postgres.transaction(new Map([[at, r]]), [], new Map([[at, null]]));
      if (t.ok && t.value._tag === "Committed") return $.ok(undefined);
      if (t.ok && t.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },

  async restore(ctx, todo) {
    const at = ref(ctx, todo.id);
    while (true) {
      const t = await ctx.Postgres.transaction(new Map(), [], new Map([[at, row(ctx, todo)]]));
      if (t.ok && t.value._tag === "Committed") return $.ok(undefined);
      if (t.ok && t.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
