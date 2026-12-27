// The implementation of the Shop contract, against the generated code.
// `usef verify` checks it against shop.usef; like the todo example, it
// reads, then commits a transaction that holds only if what it read is
// still true, so requests that overlap can't break the contract.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Shop from "../ts/shop.js";
import type * as Number from "../ts/std/number.js";
import type * as Session from "../ts/session.js";

type Ctx = { readonly Postgres: Postgres.Api };

// where the order with this id is kept
function orderRef(ctx: Ctx, id: $.Id): Postgres.Ref {
  return {
    table: "orders" as Postgres.Name,
    key: [Postgres.key(ctx, id, Postgres.id("id" as Postgres.Name))],
  };
}

// where the price of this SKU is kept
function priceRef(ctx: Ctx, sku: Shop.Sku): Postgres.Ref {
  return {
    table: "prices" as Postgres.Name,
    key: [Postgres.key(ctx, sku, Postgres.id("sku" as Postgres.Name))],
  };
}

// an order as a row, column by column, as the store line says
function orderRow(ctx: Ctx, order: Shop.Order): Postgres.Row {
  return [
    Postgres.key(ctx, order.id, Postgres.id("id" as Postgres.Name)),
    Postgres.put(ctx, order.owner, Postgres.id("owner_id" as Postgres.Name)),
    Postgres.put(ctx, order.lines, Postgres.json<Shop.Cart>("lines" as Postgres.Name)),
    Postgres.put(ctx, order.tags, Postgres.json<Shop.Tags>("tags" as Postgres.Name)),
    Postgres.put(ctx, order.status, Postgres.json<Shop.Status>("status" as Postgres.Name)),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
}

// a row back as an order
function orderOf(ctx: Ctx, r: Postgres.Row): Shop.Order {
  return {
    id: ctx.Postgres.read(Postgres.id("id" as Postgres.Name), r[0]!.cell)!,
    owner: ctx.Postgres.read(Postgres.id("owner_id" as Postgres.Name), r[1]!.cell)!,
    lines: ctx.Postgres.read(Postgres.json<Shop.Cart>("lines" as Postgres.Name), r[2]!.cell)!,
    tags: ctx.Postgres.read(Postgres.json<Shop.Tags>("tags" as Postgres.Name), r[3]!.cell)!,
    status: ctx.Postgres.read(Postgres.json<Shop.Status>("status" as Postgres.Name), r[4]!.cell)!,
  };
}

// the rows of one user's orders
function ownedBy(ctx: Ctx, user: Session.UserId): Postgres.Filter {
  return {
    col: "owner_id" as Postgres.Name,
    value: ctx.Postgres.write(Postgres.id("owner_id" as Postgres.Name), user),
  };
}

export const impl: Shop.Api = {
  async open(ctx) {
    const user = await ctx.Session.user();
    if (user === null) return [];
    // every order at one moment, then the user's open ones
    const rows = await ctx.Postgres.table("orders" as Postgres.Name);
    return $.filter(
      $.map($.toList(rows), (r) => orderOf(ctx, r)),
      (o) => o.owner === user && o.status._tag === "Open",
    );
  },

  async place(ctx, lines, tags) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Shop.NotSignedIn());
    if (lines.length === 0) return $.err(Shop.EmptyCart());
    const mine = ownedBy(ctx, user);
    while (true) {
      // the user's orders, to count the open ones, then each line's
      // price; each read at its own moment, and the transaction below
      // holds only if they are all still as read
      const found = await ctx.Postgres.search("orders" as Postgres.Name, mine);
      const rows: Map<Postgres.Ref, Postgres.Row | null> = new Map();
      for (const r of found) $.put(rows, r, await ctx.Postgres.get(r));
      const open = $.count(found, (r) => $.get(rows, r) !== null && orderOf(ctx, $.get(rows, r)!).status._tag === "Open");
      for (const line of lines) $.put(rows, priceRef(ctx, line.sku), await ctx.Postgres.get(priceRef(ctx, line.sku)));
      const missing = lines.find((l) => $.get(rows, priceRef(ctx, l.sku)) === null) ?? null;
      const scans: Array<Postgres.Scan> = [{ table: "orders" as Postgres.Name, filter: mine, found }];
      if (missing !== null) {
        // the price was missing at one moment: check that moment holds
        const t = await ctx.Postgres.transaction(rows, scans, new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Shop.UnknownSku(missing.sku));
      } else if (open >= 100) {
        const t = await ctx.Postgres.transaction(rows, scans, new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Shop.TooManyOpen(100n as Number.Nat));
      } else {
        const order: Shop.Order = { id: await ctx.Ids.fresh(), owner: user, lines, tags, status: { _tag: "Open" } };
        const at = orderRef(ctx, order.id);
        $.put(rows, at, null);
        const r = await ctx.Postgres.transaction(rows, scans, new Map([[at, orderRow(ctx, order)]]));
        if (r.ok && r.value._tag === "Committed") return $.ok(order);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async cancel(ctx, id, reason) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Shop.NotSignedIn());
    const at = orderRef(ctx, id);
    while (true) {
      const got = await ctx.Postgres.get(at);
      if (got === null) return $.err(Shop.NotOpen(id));
      const order = orderOf(ctx, got);
      if (order.status._tag !== "Open") return $.err(Shop.NotOpen(id));
      if (order.owner !== user) return $.err(Shop.NotYours(id));
      const cancelled: Shop.Order = { id: order.id, owner: order.owner, lines: order.lines, tags: order.tags, status: { _tag: "Cancelled", reason } };
      const r = await ctx.Postgres.transaction(new Map([[at, got]]), [], new Map([[at, orderRow(ctx, cancelled)]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
