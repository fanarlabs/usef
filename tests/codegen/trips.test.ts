// Runs the trips implementation in trips/impl, the one `usef verify` checks
// against the contract, on states kept in memory: three maps in variables,
// no database.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./trips/ts/runtime.js";
import * as Number from "./trips/ts/std/number.js";
import * as Share from "./trips/ts/share.js";
import * as Terms from "./trips/ts/terms.js";
import * as Trips from "./trips/ts/trips.js";
import { impl } from "./trips/impl/trips.js";
import { share } from "./trips/impl/share.js";

const DAY = 86_400_000;
const START = 100 * DAY;

const id = (s: string) => s as $.Id;
const at = (days: number) => (days * DAY) as $.Time;
const nat = (n: bigint) => n as Number.Nat;
const price = (n: bigint) => n as Trips.Price;

function setup() {
  const store: Trips.Store = {
    bookings: $.memoryMap<$.Id, Trips.Booking>(),
    payments: $.memoryMap<$.Id, Trips.Payment>(),
    refunds: $.memoryMap<$.Id, Trips.Refund>(),
  };
  const ctx = { Trips: store, Share: share satisfies Share.Api };
  return { store, ctx };
}

const policy = { fullRefundDays: 7, noRefundDays: 2, balanceDueDays: 1 } as unknown as Terms.Policy;

// two travellers at 3000 each, a room at 2000 and an activity at 1000: 9000, deposit 1800
const lines = [
  { id: id("ana"), kind: { _tag: "Traveller" }, price: price(3000n) },
  { id: id("ben"), kind: { _tag: "Traveller" }, price: price(3000n) },
  { id: id("room"), kind: { _tag: "Room" }, price: price(2000n) },
  { id: id("dive"), kind: { _tag: "Activity" }, price: price(1000n) },
] as ReadonlyArray<Trips.Line> as Trips.Lines;

// a booking made 30 days before the trip, deposit confirmed, the rest paid in cash
async function paidUp(ctx: ReturnType<typeof setup>["ctx"]) {
  assert.ok((await impl.book(ctx, id("b1"), lines, price(1800n), policy, at(100), at(70))).ok);
  const claim = await impl.claimPayment(ctx, id("b1"), id("p1"));
  assert.ok(claim.ok);
  assert.equal(claim.value.amount, 1800n);
  assert.ok((await impl.confirmPayment(ctx, id("b1"), id("p1"), id("unused"))).ok);
  assert.ok((await impl.recordCash(ctx, id("b1"), id("p2"), price(7200n))).ok);
}

test("deposit, then the rest: the booking is paid up and nothing is owed back", async () => {
  const { store, ctx } = setup();
  await paidUp(ctx);
  const b = (await store.bookings.get(id("b1")))!;
  assert.equal(b.status._tag, "Booked");
  assert.deepEqual(b.ledger, { booked: 9000n, kept: 0n, deposit: 1800n, paid: 9000n, refunded: 0n });
  assert.equal((await store.refunds.entries()).length, 0);
});

test("a claimed payment counts for nothing until it is confirmed", async () => {
  const { store, ctx } = setup();
  assert.ok((await impl.book(ctx, id("b1"), lines, price(1800n), policy, at(100), at(70))).ok);
  assert.ok((await impl.claimPayment(ctx, id("b1"), id("p1"))).ok);
  const b = (await store.bookings.get(id("b1")))!;
  assert.equal(b.status._tag, "DepositReview");
  assert.equal(b.ledger.paid, 0n);
});

test("who cancels, and when, decides what the organizer keeps", async () => {
  // 8 days before: free
  let s = setup();
  await paidUp(s.ctx);
  assert.equal(await impl.cancelQuote(s.ctx, id("b1"), at(92)), 9000n);
  // 5 days before: the deposit stays
  assert.equal(await impl.cancelQuote(s.ctx, id("b1"), at(95)), 7200n);
  // the last day: nothing goes back
  assert.equal(await impl.cancelQuote(s.ctx, id("b1"), at(99)), 0n);

  // the booker cancels for the amount they were shown, or nothing happens
  assert.deepEqual(await impl.cancel(s.ctx, id("b1"), at(95), id("r1"), nat(9000n)), {
    ok: false,
    error: { _tag: "Trips.QuoteChanged", refund: 7200n },
  });
  assert.ok((await impl.cancel(s.ctx, id("b1"), at(95), id("r1"), nat(7200n))).ok);
  const b = (await s.store.bookings.get(id("b1")))!;
  assert.equal(b.status._tag, "Cancelled");
  assert.deepEqual(b.ledger, { booked: 0n, kept: 1800n, deposit: 0n, paid: 9000n, refunded: 7200n });
  const r = (await s.store.refunds.get(id("r1")))!;
  assert.equal(r.amount, 7200n);
  assert.equal(r.status._tag, "Owed");

  // the organizer cancels on the last day: everything goes back
  s = setup();
  await paidUp(s.ctx);
  assert.ok((await impl.cancelBySeller(s.ctx, id("b1"), { _tag: "Organizer" }, at(99), id("r1"))).ok);
  assert.equal((await s.store.refunds.get(id("r1")))!.amount, 9000n);

  // nobody cancels once the trip started
  s = setup();
  await paidUp(s.ctx);
  assert.deepEqual(await impl.cancelBySeller(s.ctx, id("b1"), { _tag: "Platform" }, at(100), id("r1")), {
    ok: false,
    error: { _tag: "Trips.TripStarted" },
  });
});

test("a traveller drops out with their activity: their part goes back, the rest stays booked", async () => {
  const { store, ctx } = setup();
  await paidUp(ctx);
  const leaving = new Set([id("ben"), id("dive")]);
  // 4000 of 9000 leave, 5 days before: their part of the deposit (800) stays
  assert.ok((await impl.leave(ctx, id("b1"), leaving, at(95), id("r1"), nat(3200n))).ok);
  const b = (await store.bookings.get(id("b1")))!;
  assert.deepEqual(b.lines.map((l) => l.id), ["ana", "room"]);
  assert.deepEqual(b.ledger, { booked: 5000n, kept: 800n, deposit: 1000n, paid: 9000n, refunded: 3200n });
  // the last traveller can't drop out: that is cancelling
  assert.deepEqual(await impl.leave(ctx, id("b1"), new Set([id("ana")]), at(95), id("r2"), nat(0n)), {
    ok: false,
    error: { _tag: "Trips.LastTraveller" },
  });
});

test("a payment confirmed after the booking was cancelled goes back in full", async () => {
  const { store, ctx } = setup();
  assert.ok((await impl.book(ctx, id("b1"), lines, price(1800n), policy, at(100), at(70))).ok);
  assert.ok((await impl.claimPayment(ctx, id("b1"), id("p1"))).ok);
  assert.ok((await impl.cancel(ctx, id("b1"), at(95), id("r0"), nat(0n))).ok);
  assert.ok((await impl.confirmPayment(ctx, id("b1"), id("p1"), id("r1"))).ok);
  const r = (await store.refunds.get(id("r1")))!;
  assert.equal(r.amount, 1800n);
  assert.equal(r.reason._tag, "LatePayment");
});

test("a wrong confirmation is undone, and a reduction too", async () => {
  const { store, ctx } = setup();
  await paidUp(ctx);
  assert.ok((await impl.undoPayment(ctx, id("b1"), at(80))).ok);
  let b = (await store.bookings.get(id("b1")))!;
  assert.equal(b.ledger.paid, 1800n);
  assert.equal((await store.payments.get(id("p2")))!.status._tag, "Undone");
  // only the last thing that happened to the money
  assert.deepEqual(await impl.undoPayment(ctx, id("b1"), at(80)), { ok: false, error: { _tag: "Trips.CannotUndo" } });

  assert.ok((await impl.reduce(ctx, id("b1"), price(1000n), at(80))).ok);
  b = (await store.bookings.get(id("b1")))!;
  assert.equal(b.ledger.booked, 8000n);
  assert.ok((await impl.undoReduction(ctx, id("b1"), at(80))).ok);
  b = (await store.bookings.get(id("b1")))!;
  assert.equal(b.ledger.booked, 9000n);
});

test("each refund is followed on its own until it arrives", async () => {
  const { store, ctx } = setup();
  await paidUp(ctx);
  assert.ok((await impl.cancel(ctx, id("b1"), at(95), id("r1"), nat(7200n))).ok);
  // sent for the amount that was shown, or not at all
  assert.deepEqual(await impl.sendRefund(ctx, id("b1"), id("r1"), nat(7000n), at(96)), {
    ok: false,
    error: { _tag: "Trips.RefundChanged" },
  });
  assert.ok((await impl.sendRefund(ctx, id("b1"), id("r1"), nat(7200n), at(96))).ok);
  // the booker says it didn't arrive, the organizer answers, the booker disagrees
  assert.ok((await impl.refundMissing(ctx, id("r1"), at(97))).ok);
  assert.ok((await impl.answerReport(ctx, id("r1"), at(98))).ok);
  assert.ok((await impl.refundMissing(ctx, id("r1"), at(99))).ok);
  let r = (await store.refunds.get(id("r1")))!;
  assert.equal(r.status._tag, "Sent");
  assert.equal(r.report._tag, "Disputed");
  // the platform decides it was sent; the same transfer can't be reported again
  assert.ok((await impl.settle(ctx, id("r1"), true, at(100))).ok);
  r = (await store.refunds.get(id("r1")))!;
  assert.equal(r.status._tag, "Closed");
  assert.deepEqual(await impl.refundMissing(ctx, id("r1"), at(101)), {
    ok: false,
    error: { _tag: "Trips.CannotReport" },
  });
  assert.ok((await impl.refundArrived(ctx, id("r1"))).ok);
});

test("a partial refund is a plan until it is sent", async () => {
  const { store, ctx } = setup();
  await paidUp(ctx);
  assert.ok((await impl.planRefund(ctx, id("b1"), id("r1"), price(500n))).ok);
  assert.equal((await store.bookings.get(id("b1")))!.ledger.refunded, 0n);
  assert.ok((await impl.sendRefund(ctx, id("b1"), id("r1"), nat(500n), at(90))).ok);
  const b = (await store.bookings.get(id("b1")))!;
  assert.deepEqual(b.ledger, { booked: 8500n, kept: 0n, deposit: 1800n, paid: 9000n, refunded: 500n });
});

// Share.ofExact, the one trusted fact: `usef facts` can't run it, because
// the function is this example's own and not Std's.
test("the trusted fact about shares holds on samples", () => {
  const samples = [0n, 1n, 2n, 3n, 7n, 10n, 99n, 100n, 1_799n, 9_000n, 1_000_000_007n, 10n ** 30n];
  for (const amount of samples) {
    for (const part of samples) {
      for (const whole of samples) {
        const got = share.of(nat(amount), nat(part), nat(whole));
        if (whole === 0n) {
          assert.equal(got, 0n);
        } else {
          assert.ok(got * whole <= amount * part && amount * part < (got + 1n) * whole, `${amount} ${part} ${whole}`);
        }
      }
    }
  }
});
