// The implementation of the Library contract, against the generated code.
// `usef verify` checks it against library.usef. It counts a reader's loans
// that are out after reading each one, and reports the first book that
// isn't in the catalog: the two patterns the shop uses too.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";
import * as Library from "../ts/library.js";
import type * as Number from "../ts/std/number.js";
import type * as Session from "../ts/session.js";

type Ctx = { readonly Postgres: Postgres.Api };

// where the loan with this id is kept
function loanRef(ctx: Ctx, id: $.Id): Postgres.Ref {
  return {
    table: "loans" as Postgres.Name,
    key: [Postgres.key(ctx, id, Postgres.id("id" as Postgres.Name))],
  };
}

// where this book's catalog entry is kept
function bookRef(ctx: Ctx, book: Library.BookId): Postgres.Ref {
  return {
    table: "catalog" as Postgres.Name,
    key: [Postgres.key(ctx, book, Postgres.id("book" as Postgres.Name))],
  };
}

// a loan as a row, column by column, as the store line says
function loanRow(ctx: Ctx, loan: Library.Loan): Postgres.Row {
  return [
    Postgres.key(ctx, loan.id, Postgres.id("id" as Postgres.Name)),
    Postgres.put(ctx, loan.reader, Postgres.id("reader_id" as Postgres.Name)),
    Postgres.put(ctx, loan.books, Postgres.json<Library.Picks>("books" as Postgres.Name)),
    Postgres.put(ctx, loan.returned, Postgres.bool("returned" as Postgres.Name)),
  ] as ReadonlyArray<Postgres.Field> as Postgres.Row;
}

// a row back as a loan
function loanOf(ctx: Ctx, r: Postgres.Row): Library.Loan {
  return {
    id: ctx.Postgres.read(Postgres.id("id" as Postgres.Name), r[0]!.cell)!,
    reader: ctx.Postgres.read(Postgres.id("reader_id" as Postgres.Name), r[1]!.cell)!,
    books: ctx.Postgres.read(Postgres.json<Library.Picks>("books" as Postgres.Name), r[2]!.cell)!,
    returned: ctx.Postgres.read(Postgres.bool("returned" as Postgres.Name), r[3]!.cell)!,
  };
}

// the rows of one reader's loans
function loansOf(ctx: Ctx, reader: Session.UserId): Postgres.Filter {
  return {
    col: "reader_id" as Postgres.Name,
    value: ctx.Postgres.write(Postgres.id("reader_id" as Postgres.Name), reader),
  };
}

export const impl: Library.Api = {
  async borrow(ctx, books) {
    const reader = await ctx.Session.user();
    if (reader === null) return $.err(Library.NotSignedIn());
    if (books.length === 0) return $.err(Library.NoBooks());
    const mine = loansOf(ctx, reader);
    while (true) {
      // the reader's loans, to count the ones still out, then each book;
      // each read at its own moment, and the transaction below holds
      // only if they are all still as read
      const found = await ctx.Postgres.search("loans" as Postgres.Name, mine);
      const rows: Map<Postgres.Ref, Postgres.Row | null> = new Map();
      for (const r of found) $.put(rows, r, await ctx.Postgres.get(r));
      const out = $.count(found, (r) => $.get(rows, r) !== null && !loanOf(ctx, $.get(rows, r)!).returned);
      for (const book of books) $.put(rows, bookRef(ctx, book), await ctx.Postgres.get(bookRef(ctx, book)));
      const missing = books.find((b) => $.get(rows, bookRef(ctx, b)) === null) ?? null;
      const scans: Array<Postgres.Scan> = [{ table: "loans" as Postgres.Name, filter: mine, found }];
      if (missing !== null) {
        // the book was missing at one moment: check that moment holds
        const t = await ctx.Postgres.transaction(rows, scans, new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Library.NotInCatalog(missing));
      } else if (out >= 2) {
        const t = await ctx.Postgres.transaction(rows, scans, new Map());
        if (t.ok && t.value._tag === "Committed") return $.err(Library.TooManyLoans(2n as Number.Nat));
      } else {
        const loan: Library.Loan = { id: await ctx.Ids.fresh(), reader, books, returned: false };
        const at = loanRef(ctx, loan.id);
        $.put(rows, at, null);
        const r = await ctx.Postgres.transaction(rows, scans, new Map([[at, loanRow(ctx, loan)]]));
        if (r.ok && r.value._tag === "Committed") return $.ok(loan);
        if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
      }
    }
  },

  async giveBack(ctx, id) {
    const reader = await ctx.Session.user();
    if (reader === null) return $.err(Library.NotSignedIn());
    const at = loanRef(ctx, id);
    while (true) {
      const row = await ctx.Postgres.get(at);
      if (row === null) return $.err(Library.NotOut(id));
      const loan = loanOf(ctx, row);
      if (loan.returned) return $.err(Library.NotOut(id));
      if (loan.reader !== reader) return $.err(Library.NotYours(id));
      const r = await ctx.Postgres.transaction(
        new Map([[at, row]]),
        [],
        new Map([[at, loanRow(ctx, { ...loan, returned: true })]]),
      );
      if (r.ok && r.value._tag === "Committed") return $.ok(undefined);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
