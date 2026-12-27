// Postgres kept in memory, for tests: an implementation of the storage
// module's Api that behaves as its contract says. A transaction commits
// only if everything it read is still true, so requests that overlap
// conflict exactly as they would under SERIALIZABLE isolation.

import * as $ from "../ts/runtime.js";
import * as Postgres from "../ts/postgres.js";

type Box = { readonly v: unknown };

const box = (v: unknown): Postgres.Cell => ({ v }) as unknown as Postgres.Cell;
const unbox = (c: Postgres.Cell): unknown => (c as unknown as Box).v;

export class MemoryPostgres implements Postgres.Api {
  /** The rows, as the contract's state `rows`. */
  rows: Array<readonly [Postgres.Ref, Postgres.Row]> = [];
  /** Outcomes to give instead of committing, for tests: `Conflict` or `Unknown`. */
  readonly next: Array<"Conflict" | "Unknown" | "Unknown, committed"> = [];
  /** Runs before each call, for tests: another request getting in between. */
  between: (() => Promise<void>) | null = null;
  transactions = 0;

  private find(r: Postgres.Ref): Postgres.Row | null {
    return this.rows.find(([k]) => $.equal(k, r))?.[1] ?? null;
  }

  private matching(table: Postgres.Name, filter: Postgres.Filter | null): ReadonlySet<Postgres.Ref> {
    return new Set(
      this.rows
        .filter(([r, row]) => r.table === table && (filter === null || row.some((f) => f.column === filter.col && $.equal(f.cell, filter.value))))
        .map(([r]) => r),
    );
  }

  private async step(): Promise<void> {
    if (this.between !== null) {
      const f = this.between;
      this.between = null;
      await f();
    }
  }

  async table(name: Postgres.Name): Promise<Postgres.Rows> {
    await this.step();
    return new Set(this.rows.filter(([r]) => r.table === name).map(([, row]) => row)) as ReadonlySet<Postgres.Row> as Postgres.Rows;
  }

  async row(name: Postgres.Name): Promise<Postgres.Row | null> {
    await this.step();
    return this.rows.find(([r]) => r.table === name)?.[1] ?? null;
  }

  async get(r: Postgres.Ref): Promise<Postgres.Row | null> {
    await this.step();
    return this.find(r);
  }

  async search(table: Postgres.Name, filter: Postgres.Filter | null): Promise<ReadonlySet<Postgres.Ref>> {
    await this.step();
    return this.matching(table, filter);
  }

  async transaction(
    reads: ReadonlyMap<Postgres.Ref, Postgres.Row | null>,
    scans: ReadonlyArray<Postgres.Scan>,
    writes: ReadonlyMap<Postgres.Ref, Postgres.Row | null>,
  ): Promise<$.Result<Postgres.Outcome, never>> {
    await this.step();
    this.transactions++;
    const forced = this.next.shift();
    if (forced === "Conflict" || forced === "Unknown") return $.ok({ _tag: forced });
    const still =
      [...reads].every(([r, v]) => $.equal(this.find(r), v)) &&
      scans.every((x) => $.equal(this.matching(x.table, x.filter), x.found));
    if (!still) return $.ok({ _tag: "Conflict" });
    for (const [r, v] of writes) {
      this.rows = this.rows.filter(([k]) => !$.equal(k, r));
      if (v !== null) this.rows.push([r, v]);
    }
    return $.ok({ _tag: forced === undefined ? "Committed" : "Unknown" });
  }

  write<T>(_c: Postgres.Column<T>, v: T): Postgres.Cell {
    return box(v);
  }

  read<T>(_c: Postgres.Column<T>, cell: Postgres.Cell): T | null {
    return unbox(cell) as T | null;
  }

  sortsBefore(a: Postgres.Cell, b: Postgres.Cell): boolean {
    return $.compare(unbox(a), unbox(b)) < 0;
  }
}
