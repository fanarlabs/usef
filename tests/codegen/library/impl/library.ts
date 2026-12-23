// The implementation of the Library contract, against the generated code.
// `usef verify` checks it against library.usef. It counts a reader's loans
// that are out through a search, and reports the first book that isn't in
// the catalog after reading each one: the two patterns the shop uses too.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Library from "../ts/library.js";
import type * as Number from "../ts/std/number.js";

export const impl: Library.Api = {
  async borrow(ctx, books) {
    const reader = await ctx.Session.user();
    if (reader === null) return $.err(Library.NotSignedIn());
    if (books.length === 0) return $.err(Library.NoBooks());
    const catalog = Library.catalogStore(ctx.Postgres);
    const loans = Library.loansStore(ctx.Postgres);
    const mine = loans.where.reader(reader);
    while (true) {
      // the reader's loans, to count the ones still out, then each book;
      // each read at its own moment, and the transaction below holds
      // only if they are all still as read
      const found = await ctx.Postgres.search(loans.place.name, mine);
      const rows = new Map<Postgres.Ref, Postgres.Row | null>();
      for (const r of found) rows.set(r, await ctx.Postgres.get(r));
      const out = $.count(loans.values(rows), (l) => !l.returned);
      for (const book of books) {
        const ref = catalog.ref(book);
        rows.set(ref, await ctx.Postgres.get(ref));
      }
      const missing = books.find((b) => $.get(rows, catalog.ref(b)) === null) ?? null;
      if (missing !== null) {
        const t = await ctx.Postgres.transaction(rows, [{ table: loans.place.name, filter: mine, found }], new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Library.NotInCatalog(missing));
      } else if (out >= 2) {
        const t = await ctx.Postgres.transaction(rows, [{ table: loans.place.name, filter: mine, found }], new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Library.TooManyLoans(2n as Number.Nat));
      } else {
        const loan: Library.Loan = { id: $.newId(), reader, books, returned: false };
        const ref = loans.ref(loan.id);
        rows.set(ref, null);
        const r = await ctx.Postgres.transaction(rows, [{ table: loans.place.name, filter: mine, found }], new Map([[ref, loans.row(loan.id, loan)]]));
        if (r.ok && r.value._tag === "Committed") return $.ok(loan);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async giveBack(ctx, id) {
    const reader = await ctx.Session.user();
    if (reader === null) return $.err(Library.NotSignedIn());
    const s = Library.loansStore(ctx.Postgres);
    const ref = s.ref(id);
    while (true) {
      const row = await ctx.Postgres.get(ref);
      if (row === null) return $.err(Library.NotOut(id));
      const loan = s.value(row);
      if (loan.returned) return $.err(Library.NotOut(id));
      if (loan.reader !== reader) return $.err(Library.NotYours(id));
      const r = await ctx.Postgres.transaction(
        new Map([[ref, row]]),
        [],
        new Map([[ref, s.row(id, { ...loan, returned: true })]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
