// The implementation of the Booking contract, against the generated code.
// `usef verify` checks it against booking.usef. Holding the seat is a call to
// another module's action that can fail: when it does, its error is passed
// on as it came, and nothing is saved.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Booking from "../ts/booking.js";

type Ctx = { readonly Postgres: Postgres.Api };

// where the booking with this id is kept
function ref(ctx: Ctx, id: $.Id): Postgres.Ref {
  return {
    table: "bookings" as Postgres.Name,
    key: [Postgres.key(ctx, id, Postgres.id("id" as Postgres.Name))],
  };
}

// a booking as a row, column by column, as the store line says
function row(ctx: Ctx, booking: Booking.Booking): Postgres.Row {
  return [
    Postgres.key(ctx, booking.id, Postgres.id("id" as Postgres.Name)),
    Postgres.put(ctx, booking.by, Postgres.id("by_id" as Postgres.Name)),
    Postgres.put(ctx, booking.seat, Postgres.id("seat" as Postgres.Name)),
    Postgres.put(ctx, booking.hold, Postgres.id("hold" as Postgres.Name)),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
}

export const impl: Booking.Api = {
  async book(ctx, id, seat) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Booking.NotSignedIn());
    const at = ref(ctx, id);
    // a booking made already never asks the venue again
    const seen = await ctx.Postgres.get(at);
    if (seen !== null) return $.err(Booking.AlreadyBooked(id));
    const held = await ctx.Seats.hold(seat, id);
    if (!held.ok) {
      // no such seat, or taken: the booking's own error, given at a moment
      // where the booking still isn't there
      const now = await ctx.Postgres.get(at);
      if (now !== null) throw new $.Defect("another request made a booking with the same id meanwhile");
      return held;
    }
    const hold = held.value;
    while (true) {
      // the answer is given at one moment where the booking isn't there yet
      const now = await ctx.Postgres.get(at);
      if (now !== null) throw new $.Defect("another request made a booking with the same id meanwhile");
      const booking: Booking.Booking = { id, by: user, seat, hold: hold.token };
      const r = await ctx.Postgres.transaction(new Map([[at, null]]), [], new Map([[at, row(ctx, booking)]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(booking);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
