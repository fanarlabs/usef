// Runs the generated tips code with the implementation in tips/impl, the
// one `usef verify` checks against the contract, and a payments provider
// kept in memory that keeps the Payments contract: at most one charge per
// key.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./tips/ts/runtime.js";
import * as Payments from "./tips/ts/payments.js";
import type * as Money from "./tips/ts/std/money.js";
import { app as tipsApp } from "./tips/ts/app.js";
import { impl } from "./tips/impl/tips.js";
import { MemoryPostgres } from "./tips/impl/postgres-memory.js";

class MemoryPayments implements Payments.Api {
  readonly charges = new Map<string, Money.Amount>();
  calls = 0;
  /** What the next charge answers instead, for tests. */
  next: "Declined" | "Timeout" | null = null;

  async chargedFor(key: $.Id): Promise<Money.Amount | null> {
    return this.charges.get(key) ?? null;
  }

  async charge(key: $.Id, amount: Money.Amount): Promise<$.Result<Payments.Outcome, never>> {
    this.calls++;
    if (this.charges.has(key)) return $.ok({ _tag: "Charged", chargeId: `ch_${key}` as $.Id });
    const forced = this.next;
    this.next = null;
    if (forced === "Declined") return $.ok({ _tag: "Declined", reason: "card declined" as Payments.Reason });
    if (forced === "Timeout") return $.ok({ _tag: "Timeout" });
    this.charges.set(key, amount);
    return $.ok({ _tag: "Charged", chargeId: `ch_${key}` as $.Id });
  }
}

function setup(user: string | null) {
  const db = new MemoryPostgres();
  const pay = new MemoryPayments();
  const app = tipsApp({
    impl: { Tips: impl },
    ctx: { Session: { user: async () => user as $.Id | null }, Postgres: db, Payments: pay },
  });
  return { db, pay, app };
}

test("give charges once and saves the tip", async () => {
  const { db, pay, app } = setup("ana");
  const r = await app["Tips.give"]({ id: "t1", amount: "2.50" });
  assert.ok(r.ok);
  assert.equal(r.value.id, "t1");
  assert.equal(r.value.from, "ana");
  assert.ok($.equal(r.value.amount, $.Decimal.parse("2.50")));
  assert.equal(pay.calls, 1);
  assert.ok($.equal(pay.charges.get("t1") ?? null, $.Decimal.parse("2.50")));
  assert.equal(db.rows.length, 1);
});

test("a tip given already is refused without a second charge", async () => {
  const { pay, app } = setup("ana");
  assert.ok((await app["Tips.give"]({ id: "t1", amount: "2.50" })).ok);
  assert.deepEqual(await app["Tips.give"]({ id: "t1", amount: "2.50" }), {
    ok: false,
    error: { _tag: "Tips.AlreadyGiven", id: "t1" },
  });
  assert.equal(pay.calls, 1);
});

test("a signed-out user is never charged", async () => {
  const { pay, app } = setup(null);
  assert.deepEqual(await app["Tips.give"]({ id: "t1", amount: "2.50" }), { ok: false, error: { _tag: "Tips.NotSignedIn" } });
  assert.equal(pay.calls, 0);
});

test("a declined charge and a timeout save nothing", async () => {
  const { db, pay, app } = setup("ana");
  pay.next = "Declined";
  assert.deepEqual(await app["Tips.give"]({ id: "t1", amount: "2.50" }), {
    ok: false,
    error: { _tag: "Tips.Declined", reason: "card declined" },
  });
  pay.next = "Timeout";
  assert.deepEqual(await app["Tips.give"]({ id: "t2", amount: "2.50" }), { ok: false, error: { _tag: "Tips.PaymentTimedOut" } });
  assert.equal(db.rows.length, 0);
});

test("a conflict on saving tries the save again, not the charge", async () => {
  const { db, pay, app } = setup("ana");
  db.next.push("Conflict");
  assert.ok((await app["Tips.give"]({ id: "t1", amount: "2.50" })).ok);
  assert.equal(pay.calls, 1);
  assert.equal(db.rows.length, 1);
});

test("a charge answer the Payments contract rules out stops the request", async () => {
  const { pay, app } = setup("ana");
  pay.charge = async () => $.ok({ _tag: "Charged", chargeId: "" as $.Id });
  await assert.rejects(app["Tips.give"]({ id: "t1", amount: "2.50" }), $.Defect);
});
