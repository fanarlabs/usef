// The implementation of the Tickets contract, against the generated code.
// `usef verify` checks it against tickets.usef. Each action reads, then
// commits a transaction that holds only if what it read is still true.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Tickets from "../ts/tickets.js";
import type * as Number from "../ts/std/number.js";
import type * as Session from "../ts/session.js";

type Ctx = { readonly Postgres: Postgres.Api };

// where the ticket for this seat is kept
function ref(ctx: Ctx, seat: Tickets.Seat): Postgres.Ref {
  return {
    table: "tickets" as Postgres.Name,
    key: [Postgres.key(ctx, seat, Postgres.id("seat" as Postgres.Name))],
  };
}

// a ticket as a row, column by column, as the store line says
function row(ctx: Ctx, ticket: Tickets.Ticket): Postgres.Row {
  return [
    Postgres.key(ctx, ticket.seat, Postgres.id("seat" as Postgres.Name)),
    Postgres.put(ctx, ticket.holder, Postgres.id("holder_id" as Postgres.Name)),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
}

// a row back as a ticket
function ticketOf(ctx: Ctx, r: Postgres.Row): Tickets.Ticket {
  return {
    seat: ctx.Postgres.read(Postgres.id("seat" as Postgres.Name), r[0]!.cell)!,
    holder: ctx.Postgres.read(Postgres.id("holder_id" as Postgres.Name), r[1]!.cell)!,
  };
}

// the rows of one holder's tickets
function heldBy(ctx: Ctx, person: Session.UserId): Postgres.Filter {
  return {
    col: "holder_id" as Postgres.Name,
    value: ctx.Postgres.write(Postgres.id("holder_id" as Postgres.Name), person),
  };
}

export const impl: Tickets.Api = {
  async buy(ctx, seat) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const at = ref(ctx, seat);
    const mine = heldBy(ctx, me);
    while (true) {
      const taken = await ctx.Postgres.get(at);
      if (taken !== null) return $.err(Tickets.SeatTaken(seat));
      const found = await ctx.Postgres.search("tickets" as Postgres.Name, mine);
      if (found.size >= 2) {
        // refuse only if the seat is still free: a taken seat comes first
        const t = await ctx.Postgres.transaction(
          new Map([[at, null]]),
          [{ table: "tickets" as Postgres.Name, filter: mine, found }],
          new Map(),
        );
        if (t.ok && t.value._tag === "Committed") return $.err(Tickets.TooMany(2n as Number.Nat));
      } else {
        const ticket: Tickets.Ticket = { seat, holder: me };
        const r = await ctx.Postgres.transaction(
          new Map([[at, null]]),
          [{ table: "tickets" as Postgres.Name, filter: mine, found }],
          new Map([[at, row(ctx, ticket)]]),
        );
        if (r.ok && r.value._tag === "Committed") return $.ok(ticket);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async give(ctx, seat, to) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const at = ref(ctx, seat);
    const theirs = heldBy(ctx, to);
    while (true) {
      const got = await ctx.Postgres.get(at);
      if (got === null) return $.err(Tickets.NotYours(seat));
      const ticket = ticketOf(ctx, got);
      if (ticket.holder !== me) return $.err(Tickets.NotYours(seat));
      const found = await ctx.Postgres.search("tickets" as Postgres.Name, theirs);
      if (to !== me && found.size >= 2) {
        const t = await ctx.Postgres.transaction(
          new Map([[at, got]]),
          [{ table: "tickets" as Postgres.Name, filter: theirs, found }],
          new Map(),
        );
        if (t.ok && t.value._tag === "Committed") return $.err(Tickets.TooMany(2n as Number.Nat));
      } else {
        const r = await ctx.Postgres.transaction(
          new Map([[at, got]]),
          [{ table: "tickets" as Postgres.Name, filter: theirs, found }],
          new Map([[at, row(ctx, { seat: ticket.seat, holder: to })]]),
        );
        if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async cancel(ctx, seat) {
    const me = await ctx.Session.user();
    if (me === null) return $.err(Tickets.NotSignedIn());
    const at = ref(ctx, seat);
    while (true) {
      const got = await ctx.Postgres.get(at);
      if (got === null) return $.err(Tickets.NotYours(seat));
      if (ticketOf(ctx, got).holder !== me) return $.err(Tickets.NotYours(seat));
      const r = await ctx.Postgres.transaction(new Map([[at, got]]), [], new Map([[at, null]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
