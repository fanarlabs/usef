// Runs the generated library code with the implementation in
// library/impl, the one `usef verify` checks against the contract.

import { test } from "node:test";
import assert from "node:assert/strict";
import { inspect } from "node:util";
import * as $ from "./library/ts/runtime.js";
import * as Library from "./library/ts/library.js";
import * as Postgres from "./library/ts/postgres.js";
import { api } from "./library/ts/api.js";
import { impl } from "./library/impl/library.js";
import { MemoryPostgres } from "./library/impl/postgres-memory.js";

function app(user: string | null, db = new MemoryPostgres()) {
  return api({
    impl: { Library: impl },
    ctx: { Ids: { fresh: async () => crypto.randomUUID().replace(/-/g, "") as $.Id }, Session: { user: async () => user as $.Id | null }, Postgres: db },
  });
}

// A row written by hand, as an earlier request left it: the tests say
// what the store line means on their own, not through the implementation.
const field = (column: string, v: unknown, key = false) =>
  ({ column, key, cell: { v } }) as unknown as Postgres.Field;
function save(db: MemoryPostgres, table: string, fields: ReadonlyArray<Postgres.Field>) {
  const ref = { table, key: fields.filter((f) => f.key) } as unknown as Postgres.Ref;
  db.rows.push([ref, fields as Postgres.Row]);
}

function book(db: MemoryPostgres, id: string, title: string) {
  save(db, "catalog", [field("book", id, true), field("title", title)]);
}

function shelf() {
  const db = new MemoryPostgres();
  book(db, "emma", "Emma");
  book(db, "ulysses", "Ulysses");
  book(db, "dune", "Dune");
  return db;
}

test("borrow saves a loan for the signed-in reader", async () => {
  const db = shelf();
  const r = await app("ana", db)["Library.borrow"]({ books: ["emma", "dune"] });
  assert.ok(r.ok, inspect(r));
  assert.equal(r.value.reader, "ana");
  assert.deepEqual(r.value.books, ["emma", "dune"]);
  assert.equal(r.value.returned, false);
});

test("borrow refuses a signed-out reader, no books, and reports the first book not in the catalog", async () => {
  const db = shelf();
  assert.deepEqual(await app(null, db)["Library.borrow"]({ books: ["emma"] }), { ok: false, error: { _tag: "Library.NotSignedIn" } });
  const ana = app("ana", db);
  assert.deepEqual(await ana["Library.borrow"]({ books: [] }), { ok: false, error: { _tag: "Library.NoBooks" } });
  assert.deepEqual(await ana["Library.borrow"]({ books: ["emma", "zzz", "dune", "yyy"] }), { ok: false, error: { _tag: "Library.NotInCatalog", book: "zzz" } });
  assert.equal(db.rows.length, 3);
});

test("a reader has at most 2 loans out, and giving one back makes room", async () => {
  const db = shelf();
  const ana = app("ana", db);
  const first = await ana["Library.borrow"]({ books: ["emma"] });
  assert.ok(first.ok);
  assert.ok((await ana["Library.borrow"]({ books: ["dune"] })).ok);
  assert.deepEqual(await ana["Library.borrow"]({ books: ["ulysses"] }), { ok: false, error: { _tag: "Library.TooManyLoans", limit: 2n } });
  // another reader isn't held back by ana's loans
  assert.ok((await app("bo", db)["Library.borrow"]({ books: ["ulysses"] })).ok);
  assert.deepEqual(await ana["Library.giveBack"]({ id: first.value.id }), { ok: true, value: undefined });
  assert.ok((await ana["Library.borrow"]({ books: ["ulysses"] })).ok);
});

test("giveBack refuses someone else's loan, one already returned, and a missing one", async () => {
  const db = shelf();
  const ana = app("ana", db);
  const loan = await ana["Library.borrow"]({ books: ["emma"] });
  assert.ok(loan.ok);
  const id = loan.value.id;
  assert.deepEqual(await app("bo", db)["Library.giveBack"]({ id }), { ok: false, error: { _tag: "Library.NotYours", id } });
  assert.deepEqual(await app(null, db)["Library.giveBack"]({ id }), { ok: false, error: { _tag: "Library.NotSignedIn" } });
  assert.ok((await ana["Library.giveBack"]({ id })).ok);
  assert.deepEqual(await ana["Library.giveBack"]({ id }), { ok: false, error: { _tag: "Library.NotOut", id } });
  assert.deepEqual(await ana["Library.giveBack"]({ id: "nope" }), { ok: false, error: { _tag: "Library.NotOut", id: "nope" } });
});

test("two borrows that overlap can't both take the last place", async () => {
  const db = shelf();
  const ana = app("ana", db);
  assert.ok((await ana["Library.borrow"]({ books: ["emma"] })).ok);
  // the late borrow searches and reads its one loan; before its next
  // call another borrow commits, so its own commit must not hold
  db.between = async () => {
    db.between = async () => {
      db.between = async () => {
        assert.ok((await ana["Library.borrow"]({ books: ["dune"] })).ok);
      };
    };
  };
  const late = await ana["Library.borrow"]({ books: ["ulysses"] });
  assert.deepEqual(late, { ok: false, error: { _tag: "Library.TooManyLoans", limit: 2n } });
});
