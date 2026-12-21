// The implementation of the Todos contract, as an AI would write it
// against the generated code. `vow verify` checks it against todos.vow.

import * as $ from "../ts/runtime.js";
import * as Todos from "../ts/todos.js";

export const impl: Todos.Api = {
  async mine(ctx) {
    const user = await ctx.Session.user();
    const rows = await ctx.Todos.todos.entries();
    return rows.map(([, t]) => t).filter((t) => t.owner === user);
  },

  async add(ctx, title) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const rows = await ctx.Todos.todos.entries();
    if ($.count(rows, ([, t]) => t.owner === user) >= 100) {
      return $.err(Todos.TooMany(100 as Todos.Limit));
    }
    const todo: Todos.Todo = {
      id: $.newId(),
      owner: user,
      title,
      done: false,
      createdAt: await ctx.Clock.now(),
      completedAt: null,
    };
    await ctx.Todos.todos.put(todo.id, todo);
    return $.ok(todo);
  },

  async complete(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const todo = await ctx.Todos.todos.get(id);
    if (todo === null) return $.err(Todos.NotFound(id));
    if (todo.owner !== user) return $.err(Todos.NotYours(id));
    const completedAt = todo.completedAt ?? (await ctx.Clock.now());
    await ctx.Todos.todos.put(id, { ...todo, done: true, completedAt });
    return $.ok(undefined);
  },

  async remove(ctx, id) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Todos.NotSignedIn());
    const todo = await ctx.Todos.todos.get(id);
    if (todo === null) return $.err(Todos.NotFound(id));
    if (todo.owner !== user) return $.err(Todos.NotYours(id));
    await ctx.Todos.todos.remove(id);
    return $.ok(undefined);
  },

  async purge(ctx, id) {
    await ctx.Todos.todos.remove(id);
    return $.ok(undefined);
  },

  async restore(ctx, todo) {
    await ctx.Todos.todos.put(todo.id, todo);
    return $.ok(undefined);
  },
};
