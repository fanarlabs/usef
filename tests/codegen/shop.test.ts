// Runs the generated shop code with the implementation in shop/impl, the
// one `vow verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./shop/ts/runtime.js";
import * as Shop from "./shop/ts/shop.js";
import { api } from "./shop/ts/api.js";
import { impl } from "./shop/impl/shop.js";
import { MemoryPostgres } from "./shop/impl/postgres-memory.js";

function app(user: string | null, db = new MemoryPostgres()) {
  return api({
    impl: { Shop: impl },
    ctx: { Session: { user: async () => user as $.Id | null }, Postgres: db },
  });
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
  const s = Shop.ordersStore(db);
  db.rows.push([s.ref(order.id), s.row(order.id, order)]);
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

test("open lists the open orders at one moment, though a cancel runs between its reads", async () => {
  const db = new MemoryPostgres();
  seed(db, "o1", "ana", { _tag: "Open" });
  seed(db, "o2", "ana", { _tag: "Open" });
  const ana = app("ana", db);
  // search, get o1, then o1 is cancelled before get o2
  db.between = async () => {
    db.between = async () => {
      db.between = async () => { await ana["Shop.cancel"]({ id: "o1", reason: "x" }); };
    };
  };
  const open = await ana["Shop.open"](undefined);
  assert.ok(open.ok);
  assert.deepEqual(open.value.map((o) => o.id), ["o2"]);
});
