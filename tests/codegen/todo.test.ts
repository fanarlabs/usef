// Runs the generated todo code with the implementation in todo/impl, the
// one `vow verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./todo/ts/runtime.js";
import * as Todos from "./todo/ts/todos.js";
import { mobileApp } from "./todo/ts/mobile-app.js";
import { impl } from "./todo/impl/todos.js";

class Memory<K, V> implements $.MapStore<K, V> {
  readonly rows = new Map<K, V>();
  async get(k: K) { return this.rows.get(k) ?? null; }
  async put(k: K, v: V) { this.rows.set(k, v); }
  async remove(k: K) { this.rows.delete(k); }
  async entries() { return [...this.rows]; }
}

function app(user: string | null) {
  const store = new Memory<Todos.TodoId, Todos.Todo>();
  const api = mobileApp({
    impl: { Todos: impl },
    ctx: {
      Clock: { now: async () => 1_700_000_000_000 as $.Time },
      Session: { user: async () => user as $.Id | null },
      Todos: { todos: store },
    },
  });
  return { api, store };
}

test("the door parses input and runs the action", async () => {
  const { api, store } = app("ana");
  const r = await api["Todos.add"]({ title: "buy milk" });
  assert.ok(r.ok);
  assert.equal(r.value.title, "buy milk");
  assert.equal(store.rows.size, 1);
  const done = await api["Todos.complete"]({ id: r.value.id });
  assert.deepEqual(done, { ok: true, value: undefined });
  const mine = await api["Todos.mine"](undefined);
  assert.ok(mine.ok && mine.value[0]?.done === true);
});

test("the door rejects input that breaks a refinement", async () => {
  const { api, store } = app("ana");
  assert.deepEqual(await api["Todos.add"]({ title: "" }), {
    ok: false,
    error: { _tag: "Invalid", at: "input.title", expected: "it.length > 0 && it.length <= 200" },
  });
  assert.deepEqual(await api["Todos.add"]({ title: "x".repeat(201) }), {
    ok: false,
    error: { _tag: "Invalid", at: "input.title", expected: "it.length > 0 && it.length <= 200" },
  });
  const bad = await api["Todos.add"]({ title: 7 });
  assert.ok(!bad.ok && bad.error._tag === "Invalid" && bad.error.at === "input.title");
  assert.equal(store.rows.size, 0);
});

test("length counts code points, not UTF-16 units", async () => {
  const { api } = app("ana");
  assert.ok((await api["Todos.add"]({ title: "😀".repeat(200) })).ok);
  assert.ok(!(await api["Todos.add"]({ title: "😀".repeat(201) })).ok);
});

test("the door rejects U+0000 and lone surrogates", async () => {
  const { api } = app("ana");
  assert.ok(!(await api["Todos.add"]({ title: "a\u0000b" })).ok);
  assert.ok(!(await api["Todos.add"]({ title: "a\uD800b" })).ok);
});

test("ids are checked at the door", async () => {
  const { api } = app("ana");
  const r = await api["Todos.complete"]({ id: "no spaces allowed" });
  assert.ok(!r.ok && r.error._tag === "Invalid" && r.error.at === "input.id");
});

test("errors are typed results, not exceptions", async () => {
  const { api } = app(null);
  assert.deepEqual(await api["Todos.add"]({ title: "x" }), { ok: false, error: { _tag: "Todos.NotSignedIn" } });
});

test("record rules are checked by make", () => {
  const r = Todos.makeTodo({
    id: "t1" as Todos.TodoId, owner: "ana" as $.Id, title: "x" as Todos.Title,
    done: true, createdAt: 0 as $.Time, completedAt: null,
  });
  assert.deepEqual(r, { ok: false, error: { _tag: "Invalid", at: "value", expected: "done == (completedAt != null)" } });
});
