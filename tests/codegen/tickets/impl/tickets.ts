// The implementation of the Tickets contract, against the generated code.
// `usef verify` checks it against tickets.usef. Each action reads, then
// commits a transaction that holds only if what it read is still true.

import * as $ from "../ts/runtime.js";
import * as Tickets from "../ts/tickets.js";
import type * as Number from "../ts/std/number.js";

export const impl: Tickets.Api = {
  async buy(ctx, seat) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const s = Tickets.ticketsStore(ctx.Postgres);
    const ref = s.ref(seat);
    const mine = s.where.holder(me);
    while (true) {
      const taken = await ctx.Postgres.get(ref);
      if (taken !== null) return $.err(Tickets.SeatTaken(seat));
      const found = await ctx.Postgres.search(s.place.name, mine);
      if (found.size >= 2) {
        // refuse only if the seat is still free: a taken seat comes first
        const t = await ctx.Postgres.transaction(
          new Map([[ref, null]]),
          [{ table: s.place.name, filter: mine, found }],
          new Map(),
        );
        if (t.ok && t.value._tag === "Committed") return $.err(Tickets.TooMany(2n as Number.Nat));
      } else {
        const ticket: Tickets.Ticket = { seat, holder: me };
        const r = await ctx.Postgres.transaction(
          new Map([[ref, null]]),
          [{ table: s.place.name, filter: mine, found }],
          new Map([[ref, s.row(seat, ticket)]]),
        );
        if (r.ok && r.value._tag === "Committed") return $.ok(ticket);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async give(ctx, seat, to) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const s = Tickets.ticketsStore(ctx.Postgres);
    const ref = s.ref(seat);
    const theirs = s.where.holder(to);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Tickets.NotYours(seat));
      const ticket = s.value(row);
      if (ticket.holder !== me) return $.err(Tickets.NotYours(seat));
      const found = await ctx.Postgres.search(s.place.name, theirs);
      if (to !== me && found.size >= 2) {
        const t = await ctx.Postgres.transaction(
          new Map([[ref, row]]),
          [{ table: s.place.name, filter: theirs, found }],
          new Map(),
        );
        if (t.ok && t.value._tag === "Committed") return $.err(Tickets.TooMany(2n as Number.Nat));
      } else {
        const r = await ctx.Postgres.transaction(
          new Map([[ref, row]]),
          [{ table: s.place.name, filter: theirs, found }],
          new Map([[ref, s.row(seat, { ...ticket, holder: to })]]),
        );
        if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async cancel(ctx, seat) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const s = Tickets.ticketsStore(ctx.Postgres);
    const ref = s.ref(seat);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Tickets.NotYours(seat));
      if (s.value(row).holder !== me) return $.err(Tickets.NotYours(seat));
      const r = await ctx.Postgres.transaction(new Map([[ref, row]]), [], new Map([[ref, null]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
