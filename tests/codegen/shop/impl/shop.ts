// The implementation of the Shop contract, against the generated code.
// `usef verify` checks it against shop.usef; like the todo example, it
// reads, then commits a transaction that holds only if what it read is
// still true, so requests that overlap can't break the contract.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Shop from "../ts/shop.js";
import type * as Number from "../ts/std/number.js";

export const impl: Shop.Api = {
  async open(ctx) {
    const user = await ctx.Session.user();
    if (user === null) return [];
    const s = Shop.ordersStore(ctx.Postgres);
    const mine = s.where.owner(user);
    while (true) {
      const found = await ctx.Postgres.search(s.place.name, mine);
      const rows = new Map<Postgres.Ref, Postgres.Row | null>();
      for (const r of found) rows.set(r, await ctx.Postgres.get(r));
      const t = await ctx.Postgres.transaction(rows, [{ table: s.place.name, filter: mine, found }], new Map());
      if (t.ok && t.value._tag === "Committed") return s.values(rows).filter((o) => o.status._tag === "Open");
    }
  },

  async place(ctx, lines, tags) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Shop.NotSignedIn());
    if (lines.length === 0) return $.err(Shop.EmptyCart());
    const prices = Shop.pricesStore(ctx.Postgres);
    const orders = Shop.ordersStore(ctx.Postgres);
    const mine = orders.where.owner(user);
    while (true) {
      // the user's orders, to count the open ones, then each line's
      // price; each read at its own moment, and the transaction below
      // holds only if they are all still as read
      const found = await ctx.Postgres.search(orders.place.name, mine);
      const rows = new Map<Postgres.Ref, Postgres.Row | null>();
      for (const r of found) rows.set(r, await ctx.Postgres.get(r));
      const open = $.count(orders.values(rows), (o) => o.status._tag === "Open");
      for (const line of lines) {
        const ref = prices.ref(line.sku);
        rows.set(ref, await ctx.Postgres.get(ref));
      }
      const missing = lines.find((l) => $.get(rows, prices.ref(l.sku)) === null) ?? null;
      if (missing !== null) {
        // the price was missing at one moment: check that moment holds
        const t = await ctx.Postgres.transaction(rows, [{ table: orders.place.name, filter: mine, found }], new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Shop.UnknownSku(missing.sku));
      } else if (open >= 100) {
        const t = await ctx.Postgres.transaction(rows, [{ table: orders.place.name, filter: mine, found }], new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Shop.TooManyOpen(100n as Number.Nat));
      } else {
        const order: Shop.Order = { id: $.newId(), owner: user, lines, tags, status: { _tag: "Open" } };
        const ref = orders.ref(order.id);
        rows.set(ref, null);
        const r = await ctx.Postgres.transaction(rows, [{ table: orders.place.name, filter: mine, found }], new Map([[ref, orders.row(order.id, order)]]));
        if (r.ok && r.value._tag === "Committed") return $.ok(order);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async cancel(ctx, id, reason) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Shop.NotSignedIn());
    const s = Shop.ordersStore(ctx.Postgres);
    const ref = s.ref(id);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Shop.NotOpen(id));
      const order = s.value(row);
      if (order.status._tag !== "Open") return $.err(Shop.NotOpen(id));
      if (order.owner !== user) return $.err(Shop.NotYours(id));
      const r = await ctx.Postgres.transaction(
        new Map([[ref, row]]),
        [],
        new Map([[ref, s.row(id, { ...order, status: { _tag: "Cancelled", reason } })]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
