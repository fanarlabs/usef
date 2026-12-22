// The implementation of the Shop contract, against the generated code.
// `vow verify` checks it against shop.vow; like the todo example, it
// reads, then commits a transaction that holds only if what it read is
// still true, so requests that overlap can't break the contract.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Shop from "../ts/shop.js";

export const impl: Shop.Api = {
  async open(ctx) {
    const s = Shop.ordersStore(ctx.Postgres);
    const open = s.where.status({ _tag: "Open" });
    while (true) {
      const found = await ctx.Postgres.search(s.place.name, open);
      const rows = new Map<Postgres.Ref, Postgres.Row | null>();
      for (const r of found) rows.set(r, await ctx.Postgres.get(r));
      const t = await ctx.Postgres.transaction(rows, [{ table: s.place.name, filter: open, found }], new Map());
      if (t.ok && t.value._tag === "Committed") return s.values(rows);
    }
  },

  async place(_ctx, _lines, _tags) {
    throw new $.Defect("place is written once loops in actions are verified");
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
