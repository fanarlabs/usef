// Runs the generated todo code with the implementation in todo/impl, the
// one `usef verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./todo/ts/runtime.js";
import * as Todos from "./todo/ts/todos.js";
import * as Postgres from "./todo/ts/postgres.js";
import { mobileApp } from "./todo/ts/mobile-app.js";
import { impl } from "./todo/impl/todos.js";
import { MemoryPostgres } from "./todo/impl/postgres-memory.js";

function app(user: string | null, db = new MemoryPostgres()) {
  const api = mobileApp({
    impl: { Todos: impl },
    ctx: {
      Clock: { now: async () => 1_700_000_000_000 as $.Time },
      Session: { user: async () => user as $.Id | null },
      Ids: { fresh: async () => crypto.randomUUID().replace(/-/g, "") as $.Id },
      Postgres: db,
    },
  });
  return { api, store: { get rows() { return db.rows; } }, db };
}

test("the door parses input and runs the action", async () => {
  const { api, store } = app("ana");
  const r = await api["Todos.add"]({ title: "buy milk" });
  assert.ok(r.ok);
  assert.equal(r.value.title, "buy milk");
  assert.equal(store.rows.length, 1);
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
  assert.equal(store.rows.length, 0);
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

test("rows are saved in the store block's columns", async () => {
  const { api, db } = app("ana");
  const r = await api["Todos.add"]({ title: "buy milk" });
  assert.ok(r.ok);
  const [ref, row] = db.rows[0]!;
  assert.deepEqual(ref, { table: "todos", key: [{ column: "id", key: true, cell: { v: r.value.id } }] });
  assert.deepEqual(row.map((f) => f.column), ["id", "owner_id", "title", "done", "created_at", "completed_at"]);
  assert.deepEqual(row.map((f) => f.key), [true, false, false, false, false, false]);
});

// The implementation reads rows itself now, so nothing generated checks a
// stored row against its type when it is read. The proof covers every row
// the verified code writes; a row something else left in the table, one
// that breaks a rule of its type, is passed on as it is. (The store helper
// that used to be generated stopped such a row with a defect.)
test("a stored row that breaks its type is not checked when read", async () => {
  const db = new MemoryPostgres();
  const field = (column: string, v: unknown, key = false) =>
    ({ column, key, cell: { v } }) as unknown as Postgres.Field;
  const row = (title: string, done: boolean) => [
    field("id", "t1", true), field("owner_id", "ana"), field("title", title),
    field("done", done), field("created_at", 0), field("completed_at", null),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
  const ref = { table: "todos", key: [field("id", "t1", true)] } as unknown as Postgres.Ref;
  // done without a completion time, and an empty title
  db.rows.push([ref, row("", true)]);
  const mine = await app("ana", db).api["Todos.mine"](undefined);
  assert.ok(mine.ok);
  assert.deepEqual(mine.value.map((t) => [t.title, t.done, t.completedAt]), [["", true, null]]);
  // the type's own check still refuses it when asked
  assert.equal(Todos.makeTodo(mine.value[0]!).ok, false);
});

test("a conflict is retried: the action looks again", async () => {
  const { api, db } = app("ana");
  db.next.push("Conflict");
  const r = await api["Todos.add"]({ title: "x" });
  assert.ok(r.ok);
  assert.equal(db.transactions, 2);
  assert.equal(db.rows.length, 1);
});

test("an unknown outcome stops the request and is never retried", async () => {
  const { api, db } = app("ana");
  db.next.push("Unknown, committed");
  await assert.rejects(api["Todos.add"]({ title: "x" }), $.Defect);
  assert.equal(db.transactions, 1);
  assert.equal(db.rows.length, 1);
});

test("two requests that overlap never pass the limit of 100", async () => {
  const db = new MemoryPostgres();
  const { api } = app("ana", db);
  for (let i = 0; i < 99; i++) assert.ok((await api["Todos.add"]({ title: `t${i}` })).ok);
  // the second add runs between the first one's search and its commit
  let second: Promise<unknown> | null = null;
  db.between = async () => {
    db.between = async () => { second = api["Todos.add"]({ title: "b" }); await second; };
  };
  const first = await api["Todos.add"]({ title: "a" });
  assert.ok(second !== null, "the second request ran in between");
  const other = await second;
  const oks = [first, other].filter((r) => (r as { ok: boolean }).ok).length;
  assert.equal(oks, 1);
  assert.equal(db.rows.length, 100);
});

test("complete after a remove in between finds nothing", async () => {
  const { api, db } = app("ana");
  const r = await api["Todos.add"]({ title: "x" });
  assert.ok(r.ok);
  db.between = async () => { await api["Todos.remove"]({ id: r.value.id }); };
  assert.deepEqual(await api["Todos.complete"]({ id: r.value.id }), { ok: false, error: { _tag: "Todos.NotFound", id: r.value.id } });
});

test("mine returns only the signed-in user's todos", async () => {
  const db = new MemoryPostgres();
  const ana = app("ana", db).api;
  const bo = app("bo", db).api;
  assert.ok((await ana["Todos.add"]({ title: "a" })).ok);
  assert.ok((await bo["Todos.add"]({ title: "b" })).ok);
  const mine = await ana["Todos.mine"](undefined);
  assert.ok(mine.ok);
  assert.deepEqual(mine.value.map((t) => t.title), ["a"]);
  const nobody = await app(null, db).api["Todos.mine"](undefined);
  assert.deepEqual(nobody, { ok: true, value: [] });
});

test("mine never mixes moments: it reads the todos in one call", async () => {
  const { api, db } = app("ana");
  const a = await api["Todos.add"]({ title: "a" });
  assert.ok((await api["Todos.add"]({ title: "b" })).ok);
  assert.ok(a.ok);
  // mine asks for the whole table in one call, so nothing can get in
  // between its reads; a change right before that call is simply seen
  db.between = async () => { await api["Todos.complete"]({ id: a.value.id }); };
  const before = db.transactions;
  const mine = await api["Todos.mine"](undefined);
  assert.ok(mine.ok);
  const got = new Map(mine.value.map((t) => [t.title, t.done]));
  assert.deepEqual(got, new Map([["a", true], ["b", false]]));
  // complete's commit only: the read needs no transaction of its own
  assert.equal(db.transactions - before, 1);
});

// Trust lines are checked at the door's edge: every answer an external
// module gives is checked against its contract, and one it rules out stops
// the request with a defect that names the trust line.
test("a provider answer the contract rules out stops the request", async () => {
  const run = (ctx: Partial<{ Clock: object; Session: object }>) =>
    mobileApp({
      impl: { Todos: impl },
      ctx: {
        Clock: { now: async () => 1_700_000_000_000 as $.Time },
        Session: { user: async () => "ana" as $.Id | null },
        Ids: { fresh: async () => "t1" as $.Id },
        Postgres: new MemoryPostgres(),
        ...ctx,
      } as never,
    })["Todos.add"]({ title: "buy milk" });
  // a session id the Id type doesn't allow
  await assert.rejects(run({ Session: { user: async () => "not an id!" } }), (e: Error) =>
    e instanceof $.Defect && /Session\.user/.test(e.message) && /the auth layer sets current/.test(e.message));
  // a time past the year 9999
  await assert.rejects(run({ Clock: { now: async () => 9e15 } }), (e: Error) =>
    e instanceof $.Defect && /Clock\.now/.test(e.message) && /never goes backwards/.test(e.message));
  // an outcome the contract doesn't list
  const db = new MemoryPostgres();
  const odd = Object.assign(Object.create(Object.getPrototypeOf(db)), db, {
    transaction: async () => ({ ok: true, value: { _tag: "Maybe" } }),
  });
  await assert.rejects(
    mobileApp({
      impl: { Todos: impl },
      ctx: { Clock: { now: async () => 1_700_000_000_000 as $.Time }, Session: { user: async () => "ana" as $.Id }, Ids: { fresh: async () => "t1" as $.Id }, Postgres: odd },
    })["Todos.add"]({ title: "buy milk" }),
    (e: Error) => e instanceof $.Defect && /Postgres\.transaction/.test(e.message) && /SERIALIZABLE/.test(e.message),
  );
});

// A trust line about what a provider does becomes a test to run against
// one: here the in-memory Postgres, as a project would run it against its
// own database.
test("the in-memory Postgres keeps every trusted fact about a provider", () => {
  const facts = Postgres.providerFacts(new MemoryPostgres());
  assert.ok(facts.length >= 6, `${facts.length}`);
  for (const f of facts) {
    const r = $.runFact(f);
    assert.equal(r.failed, null, `${f.name} failed at ${r.failed}`);
  }
});

test("a provider that breaks a trusted fact fails its test, naming the input", () => {
  const db = new MemoryPostgres();
  const lossy = Object.assign(Object.create(Object.getPrototypeOf(db)), db, {
    // trims text, as a careless adapter might
    read: (_c: unknown, cell: unknown) => {
      const v = (cell as { v: unknown }).v;
      return typeof v === "string" ? v.trim() : v;
    },
  });
  const f = Postgres.providerFacts(lossy).find((x) => x.name === "Postgres.textKeeps")!;
  assert.notEqual($.runFact(f).failed, null);
});
