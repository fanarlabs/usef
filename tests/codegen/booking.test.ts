// Runs the generated booking code with the implementation in booking/impl,
// the one `usef verify` checks against the contract, and a venue kept in
// memory whose `hold` can fail.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as $ from "./booking/ts/runtime.js";
import * as Seats from "./booking/ts/seats.js";
import { app as bookingApp } from "./booking/ts/app.js";
import { impl } from "./booking/impl/booking.js";
import { MemoryPostgres } from "./booking/impl/postgres-memory.js";

class MemorySeats implements Seats.Api {
  readonly seats = new Set<string>(["A1", "A2"]);
  readonly held = new Map<string, string>();
  calls = 0;

  async hold(seat: Seats.SeatId, key: $.Id): Promise<$.Result<Seats.Hold, Seats.NoSuchSeat | Seats.SeatTaken>> {
    this.calls++;
    if (!this.seats.has(seat)) return $.err(Seats.NoSuchSeat(seat));
    const by = this.held.get(seat);
    if (by !== undefined && by !== key) return $.err(Seats.SeatTaken(seat));
    this.held.set(seat, key);
    return $.ok({ token: `hold_${key}` as $.Id });
  }
}

function setup(user: string | null) {
  const db = new MemoryPostgres();
  const seats = new MemorySeats();
  const app = bookingApp({
    impl: { Booking: impl },
    ctx: { Session: { user: async () => user as $.Id | null }, Postgres: db, Seats: seats },
  });
  return { db, seats, app };
}

test("book holds the seat and saves the booking", async () => {
  const { db, seats, app } = setup("ana");
  const r = await app["Booking.book"]({ id: "b1", seat: "A1" });
  assert.ok(r.ok);
  assert.deepEqual(r.value, { id: "b1", by: "ana", seat: "A1", hold: "hold_b1" });
  assert.equal(seats.held.get("A1"), "b1");
  assert.equal(db.rows.length, 1);
});

test("the venue's errors pass through and nothing is saved", async () => {
  const { db, app } = setup("ana");
  assert.deepEqual(await app["Booking.book"]({ id: "b1", seat: "Z9" }), {
    ok: false,
    error: { _tag: "Seats.NoSuchSeat", seat: "Z9" },
  });
  assert.ok((await app["Booking.book"]({ id: "b1", seat: "A1" })).ok);
  assert.deepEqual(await app["Booking.book"]({ id: "b2", seat: "A1" }), {
    ok: false,
    error: { _tag: "Seats.SeatTaken", seat: "A1" },
  });
  assert.equal(db.rows.length, 1);
});

test("a signed-out user and a repeated booking never reach the venue", async () => {
  const out = setup(null);
  assert.deepEqual(await out.app["Booking.book"]({ id: "b1", seat: "A1" }), { ok: false, error: { _tag: "Booking.NotSignedIn" } });
  assert.equal(out.seats.calls, 0);
  const { seats, app } = setup("ana");
  assert.ok((await app["Booking.book"]({ id: "b1", seat: "A1" })).ok);
  assert.deepEqual(await app["Booking.book"]({ id: "b1", seat: "A2" }), {
    ok: false,
    error: { _tag: "Booking.AlreadyBooked", id: "b1" },
  });
  assert.equal(seats.calls, 1);
});

test("a conflict on saving tries the save again, not the hold", async () => {
  const { db, seats, app } = setup("ana");
  db.next.push("Conflict");
  assert.ok((await app["Booking.book"]({ id: "b1", seat: "A1" })).ok);
  assert.equal(seats.calls, 1);
  assert.equal(db.rows.length, 1);
});
