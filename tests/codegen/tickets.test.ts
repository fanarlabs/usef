// Runs the generated tickets code with the implementation in
// tickets/impl, the one `usef verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import { inspect } from "node:util";
import * as $ from "./tickets/ts/runtime.js";
import * as Postgres from "./tickets/ts/postgres.js";
import * as Tickets from "./tickets/ts/tickets.js";
import { api } from "./tickets/ts/api.js";
import { impl } from "./tickets/impl/tickets.js";
import { MemoryPostgres } from "./tickets/impl/postgres-memory.js";

function app(user: string | null, db = new MemoryPostgres()) {
  return api({
    impl: { Tickets: impl },
    ctx: { Session: { user: async () => user as $.Id | null }, Postgres: db },
  });
}

const refused = (_tag: string, more = {}) => ({ ok: false, error: { _tag: `Tickets.${_tag}`, ...more } });

/** Who holds each seat. */
function holders(db: MemoryPostgres): Record<string, string> {
  const cell = (row: Postgres.Row, column: string) =>
    (row.find((f) => f.column === column)!.cell as unknown as { v: string }).v;
  return Object.fromEntries(db.rows.map(([, row]) => [cell(row, "seat"), cell(row, "holder_id")]));
}

test("buy saves a ticket for the signed-in user, once per seat, and at most 2 each", async () => {
  const db = new MemoryPostgres();
  const ana = app("ana", db);
  const r = await ana["Tickets.buy"]({ seat: "A1" });
  assert.ok(r.ok, inspect(r));
  assert.deepEqual({ ...r.value }, { seat: "A1", holder: "ana" });
  assert.deepEqual(await app("bo", db)["Tickets.buy"]({ seat: "A1" }), refused("SeatTaken", { seat: "A1" }));
  assert.ok((await ana["Tickets.buy"]({ seat: "A2" })).ok);
  assert.deepEqual(await ana["Tickets.buy"]({ seat: "A3" }), refused("TooMany", { limit: 2n }));
  assert.deepEqual(await ana["Tickets.buy"]({ seat: "A1" }), refused("SeatTaken", { seat: "A1" }));
  assert.deepEqual(await app(null, db)["Tickets.buy"]({ seat: "A3" }), refused("NotSignedIn"));
  assert.deepEqual(holders(db), { A1: "ana", A2: "ana" });
});

test("give moves a ticket, but not to someone who holds 2", async () => {
  const db = new MemoryPostgres();
  const [ana, bo] = [app("ana", db), app("bo", db)];
  for (const seat of ["A1", "A2"]) assert.ok((await ana["Tickets.buy"]({ seat })).ok);
  assert.ok((await bo["Tickets.buy"]({ seat: "B1" })).ok);
  assert.deepEqual(await bo["Tickets.give"]({ seat: "A1", to: "bo" }), refused("NotYours", { seat: "A1" }));
  assert.ok((await ana["Tickets.give"]({ seat: "A1", to: "ana" })).ok);
  assert.ok((await ana["Tickets.give"]({ seat: "A1", to: "bo" })).ok);
  assert.deepEqual(await ana["Tickets.give"]({ seat: "A2", to: "bo" }), refused("TooMany", { limit: 2n }));
  assert.deepEqual(holders(db), { A1: "bo", A2: "ana", B1: "bo" });
});

test("cancel frees the seat, for its holder only", async () => {
  const db = new MemoryPostgres();
  const [ana, bo] = [app("ana", db), app("bo", db)];
  assert.ok((await ana["Tickets.buy"]({ seat: "A1" })).ok);
  assert.deepEqual(await bo["Tickets.cancel"]({ seat: "A1" }), refused("NotYours", { seat: "A1" }));
  assert.ok((await ana["Tickets.cancel"]({ seat: "A1" })).ok);
  assert.deepEqual(await ana["Tickets.cancel"]({ seat: "A1" }), refused("NotYours", { seat: "A1" }));
  assert.ok((await bo["Tickets.buy"]({ seat: "A1" })).ok);
});

/** Every order in which two requests can make four calls each. */
function orders(a = 4, b = 4): string[] {
  if (a === 0 || b === 0) return ["a".repeat(a) + "b".repeat(b)];
  return [...orders(a - 1, b).map((o) => "a" + o), ...orders(a, b - 1).map((o) => "b" + o)];
}

/** A database that saves without checking that what was read still holds. */
class Careless extends MemoryPostgres {
  override transaction(_r: unknown, _s: unknown, writes: ReadonlyMap<Postgres.Ref, Postgres.Row | null>) {
    return super.transaction(new Map(), [], writes);
  }
}

/**
 * Runs two buys whose calls to the outside take turns in the given order.
 * A request that needs more calls, to try again, goes on once the order is
 * used up, the first request first.
 */
async function race(db: MemoryPostgres, order: string, buys: Record<"a" | "b", [user: string, seat: string]>) {
  const waiting: Partial<Record<string, () => void>> = {};
  const done = new Set<string>();
  const turn = (who: string) => new Promise<void>((go) => (waiting[who] = go));
  const run = async (who: "a" | "b") => {
    const [user, seat] = buys[who];
    const call = <A extends unknown[], R>(f: (...args: A) => Promise<R>) => async (...args: A) => {
      await turn(who);
      return f(...args);
    };
    const store: Postgres.Api = {
      table: call((t: Postgres.Name) => db.table(t)),
      row: call((t: Postgres.Name) => db.row(t)),
      get: call((r: Postgres.Ref) => db.get(r)),
      search: call((t: Postgres.Name, f: Postgres.Filter | null) => db.search(t, f)),
      transaction: call((r, s, w) => db.transaction(r, s, w)),
      write: (c, v) => db.write(c, v),
      read: (c, v) => db.read(c, v),
      sortsBefore: (x, y) => db.sortsBefore(x, y),
    };
    const shop = api({ impl: { Tickets: impl }, ctx: { Session: { user: call(async () => user as $.Id | null) }, Postgres: store } });
    const r = await shop["Tickets.buy"]({ seat });
    done.add(who);
    return r;
  };
  const both = Promise.all([run("a"), run("b")]);
  const settle = () => new Promise((r) => setImmediate(r));
  const step = async (who: string) => {
    await settle();
    waiting[who]?.();
    delete waiting[who];
    await settle();
  };
  for (const who of order) await step(who);
  for (const who of ["a", "b"]) while (!done.has(who)) await step(who);
  return both;
}

test("in all 70 orders, two people can't buy one seat and nobody gets a third ticket", async () => {
  const all = orders();
  assert.equal(all.length, 70);
  const bad = { sound: { seat: 0, third: 0 }, careless: { seat: 0, third: 0 } };
  for (const [kind, make] of [["sound", () => new MemoryPostgres()], ["careless", () => new Careless()]] as const) {
    for (const order of all) {
      const one = await race(make(), order, { a: ["ana", "A1"], b: ["bo", "A1"] });
      if (one.every((r) => r.ok)) bad[kind].seat++;

      const db = make();
      assert.ok((await app("ana", db)["Tickets.buy"]({ seat: "A1" })).ok);
      await race(db, order, { a: ["ana", "A2"], b: ["ana", "A3"] });
      if (db.rows.length > 2) bad[kind].third++;
    }
  }
  assert.deepEqual(bad.sound, { seat: 0, third: 0 });
  // the same orders do break a database that skips the check
  assert.deepEqual(bad.careless, { seat: 60, third: 40 });
});
