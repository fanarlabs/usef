// Runs the generated shop code with the implementation in shop/impl, the
// one `usef verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import { inspect } from "node:util";
import * as $ from "./shop/ts/runtime.js";
import * as Shop from "./shop/ts/shop.js";
import * as Postgres from "./shop/ts/postgres.js";
import { api } from "./shop/ts/api.js";
import { impl } from "./shop/impl/shop.js";
import { MemoryPostgres } from "./shop/impl/postgres-memory.js";

function app(user: string | null, db = new MemoryPostgres()) {
  return api({
    impl: { Shop: impl },
    ctx: { Ids: { fresh: async () => crypto.randomUUID().replace(/-/g, "") as $.Id }, Session: { user: async () => user as $.Id | null }, Postgres: db },
  });
}

// A row written by hand, as an earlier request left it: the tests say
// what the store line means on their own, not through the implementation.
const field = (column: string, v: unknown, key = false) =>
  ({ column, key, cell: { v } }) as unknown as Postgres.Field;
function save(db: MemoryPostgres, table: string, fields: ReadonlyArray<Postgres.Field>) {
  const ref = { table, key: fields.filter((f) => f.key) } as unknown as Postgres.Ref;
  db.rows.push([ref, fields as Postgres.Row]);
}

/** An order saved straight into the store, as an earlier request left it. */
function seed(db: MemoryPostgres, id: string, owner: string, status: Shop.Status): Shop.Order {
  const order = {
    id,
    owner,
    lines: [{ sku: "apple", qty: 2, price: "1.50" }],
    tags: new Set<string>(),
    status,
  } as unknown as Shop.Order;
  save(db, "orders", [
    field("id", order.id, true),
    field("owner_id", order.owner),
    field("lines", order.lines),
    field("tags", order.tags),
    field("status", order.status),
  ]);
  return order;
}

test("cancel cancels the user's own open order, and open no longer lists it", async () => {
  const db = new MemoryPostgres();
  seed(db, "o1", "ana", { _tag: "Open" });
  seed(db, "o2", "ana", { _tag: "Open" });
  const ana = app("ana", db);
  assert.deepEqual(await ana["Shop.cancel"]({ id: "o1", reason: "changed my mind" }), { ok: true, value: undefined });
  const open = await ana["Shop.open"](undefined);
  assert.ok(open.ok);
  assert.deepEqual(open.value.map((o) => o.id), ["o2"]);
});

test("cancel refuses someone else's order, one that isn't open, and a missing one", async () => {
  const db = new MemoryPostgres();
  seed(db, "o1", "bo", { _tag: "Open" });
  seed(db, "o2", "ana", { _tag: "Paid", at: 1 as $.Time });
  const ana = app("ana", db);
  assert.deepEqual(await ana["Shop.cancel"]({ id: "o1", reason: "x" }), { ok: false, error: { _tag: "Shop.NotYours", id: "o1" } });
  assert.deepEqual(await ana["Shop.cancel"]({ id: "o2", reason: "x" }), { ok: false, error: { _tag: "Shop.NotOpen", id: "o2" } });
  assert.deepEqual(await ana["Shop.cancel"]({ id: "o9", reason: "x" }), { ok: false, error: { _tag: "Shop.NotOpen", id: "o9" } });
  assert.deepEqual(await app(null, db)["Shop.cancel"]({ id: "o1", reason: "x" }), { ok: false, error: { _tag: "Shop.NotSignedIn" } });
});

test("open reads the orders at one moment: a cancel just before it is seen whole", async () => {
  const db = new MemoryPostgres();
  seed(db, "o1", "ana", { _tag: "Open" });
  seed(db, "o2", "ana", { _tag: "Open" });
  const ana = app("ana", db);
  // open asks for the whole table in one call, so nothing can get in
  // between its reads; a cancel right before that call is simply seen
  db.between = async () => { await ana["Shop.cancel"]({ id: "o1", reason: "x" }); };
  const before = db.transactions;
  const open = await ana["Shop.open"](undefined);
  assert.ok(open.ok);
  assert.deepEqual(open.value.map((o) => o.id), ["o2"]);
  // the cancel's commit only: the read needs no transaction of its own
  assert.equal(db.transactions - before, 1);
});

function price(db: MemoryPostgres, sku: string, amount: string) {
  save(db, "prices", [field("sku", sku, true), field("price", amount)]);
}

const apple = { sku: "apple", qty: 2, price: "1.50" };
const pear = { sku: "pear", qty: 1, price: "0.80" };

test("place saves an open order for the signed-in user, and open lists it", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  price(db, "pear", "0.80");
  const ana = app("ana", db);
  const placed = await ana["Shop.place"]({ lines: [apple, pear], tags: ["gift"] });
  assert.ok(placed.ok, inspect(placed));
  assert.equal(placed.value.owner, "ana");
  assert.deepEqual(placed.value.status, { _tag: "Open" });
  const open = await ana["Shop.open"](undefined);
  assert.ok(open.ok);
  assert.deepEqual(open.value.map((o) => o.id), [placed.value.id]);
});

test("place refuses a signed-out user, an empty cart and an unknown SKU", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  assert.deepEqual(await app(null, db)["Shop.place"]({ lines: [apple], tags: [] }), { ok: false, error: { _tag: "Shop.NotSignedIn" } });
  const ana = app("ana", db);
  assert.deepEqual(await ana["Shop.place"]({ lines: [], tags: [] }), { ok: false, error: { _tag: "Shop.EmptyCart" } });
  assert.deepEqual(await ana["Shop.place"]({ lines: [apple, pear], tags: [] }), { ok: false, error: { _tag: "Shop.UnknownSku", sku: "pear" } });
  assert.equal(db.rows.length, 1);
});

test("place rejects a cart with the same SKU twice at the door", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  const r = await app("ana", db)["Shop.place"]({ lines: [apple, apple], tags: [] });
  assert.equal(r.ok, false);
  assert.equal(db.rows.length, 1);
});

test("place tries again after a conflict, and saves one order", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  db.next.push("Conflict");
  const placed = await app("ana", db)["Shop.place"]({ lines: [apple], tags: [] });
  assert.ok(placed.ok);
  assert.equal(db.rows.length, 2);
});

test("open lists only the signed-in user's open orders", async () => {
  const db = new MemoryPostgres();
  seed(db, "o1", "ana", { _tag: "Open" });
  seed(db, "o2", "bo", { _tag: "Open" });
  seed(db, "o3", "ana", { _tag: "Cancelled", reason: "x" } as Shop.Status);
  const open = await app("ana", db)["Shop.open"](undefined);
  assert.ok(open.ok);
  assert.deepEqual(open.value.map((o) => o.id), ["o1"]);
  const none = await app(null, db)["Shop.open"](undefined);
  assert.deepEqual(none, { ok: true, value: [] });
});

test("place refuses a 101st open order, and cancelled ones don't count", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  for (let i = 0; i < 99; i++) seed(db, `o${i}`, "ana", { _tag: "Open" });
  seed(db, "c1", "ana", { _tag: "Cancelled", reason: "x" } as Shop.Status);
  seed(db, "b1", "bo", { _tag: "Open" });
  const ana = app("ana", db);
  const hundredth = await ana["Shop.place"]({ lines: [apple], tags: [] });
  assert.ok(hundredth.ok, inspect(hundredth));
  assert.deepEqual(await ana["Shop.place"]({ lines: [apple], tags: [] }), {
    ok: false,
    error: { _tag: "Shop.TooManyOpen", limit: 100n },
  });
  // another user is not held back
  assert.ok((await app("bo", db)["Shop.place"]({ lines: [apple], tags: [] })).ok);
});

test("the door rejects a cart of 101 lines and 21 tags", async () => {
  const db = new MemoryPostgres();
  price(db, "apple", "1.50");
  const lines = Array.from({ length: 101 }, (_, i) => ({ sku: `s${i}`, qty: 1, price: "1.00" }));
  assert.equal((await app("ana", db)["Shop.place"]({ lines, tags: [] })).ok, false);
  const tags = Array.from({ length: 21 }, (_, i) => `t${i}`);
  assert.equal((await app("ana", db)["Shop.place"]({ lines: [apple], tags })).ok, false);
  assert.equal(db.rows.length, 1);
});
