// Runs the trusted facts of the Std modules the shop uses, as `usef facts`
// does, and checks the runner itself on facts planted to pass and fail.
import { test } from "node:test";
import assert from "node:assert/strict";

import * as $ from "./shop/ts/runtime.js";
import * as Text from "./shop/ts/std/text.js";
import * as Money from "./shop/ts/std/money.js";

function fact(domains: $.Domain[], reads: $.Parser<unknown>[], check: (...args: never[]) => boolean): $.Fact {
  return { name: "Planted.fact", reason: "planted", domains, reads, check };
}

test("every Std fact the shop uses holds on its samples", () => {
  for (const f of [...Text.facts, ...Money.facts]) {
    const r = $.runFact(f);
    assert.equal(r.failed, null, `${f.name} failed at ${r.failed}`);
    assert.ok(r.ran > 1000, `${f.name} ran on only ${r.ran} inputs`);
  }
});

test("small domains run on every case", () => {
  const r = $.runFact(
    fact([{ kind: "bool" }, { kind: "range", lo: -2, hi: 7 }], [$.bool, $.bigint], ((b: boolean, n: bigint) =>
      typeof b === "boolean" && n >= -2n) as (...args: never[]) => boolean),
  );
  assert.deepEqual([r.mode, r.ran, r.failed], ["every", 20, null]);
});

test("one character runs on every character the door lets in", () => {
  const r = $.runFact(fact([{ kind: "char" }], [$.string], ((c: string) => [...c].length === 1) as (...args: never[]) => boolean));
  // U+0001 to U+2FFFF without the 2048 surrogates
  assert.deepEqual([r.mode, r.ran, r.failed], ["every", 0x2ffff - 2048, null]);
});

test("a failing fact names the input, with its code points", () => {
  const r = $.runFact(fact([{ kind: "text" }], [$.string], ((s: string) => s !== "ẞ") as (...args: never[]) => boolean));
  assert.equal(r.mode, "samples");
  assert.equal(r.failed, '"ẞ" (U+1E9E)');
});

test("a fact that throws fails, and says so", () => {
  const r = $.runFact(
    fact([{ kind: "int" }], [$.bigint], ((n: bigint) => {
      if (n === 1000n) throw new Error("boom");
      return true;
    }) as (...args: never[]) => boolean),
  );
  assert.equal(r.failed, "1000: it threw boom");
});

test("samples cover characters beyond the first plane and the troublemakers", () => {
  const seen = new Set<string>();
  $.runFact(fact([{ kind: "text" }], [$.string], ((s: string) => (seen.add(s), true)) as (...args: never[]) => boolean));
  for (const s of ["", "ß", "İ", "ς", "e\u0301", "𐐀", "\u{20000}"]) assert.ok(seen.has(s), JSON.stringify(s));
  assert.ok(!seen.has("\u{30000}"), "the door rejects characters above U+2FFFF");
  assert.ok([...seen].some((s) => [...s].length > 3 && /^[\x01-\x7e]+$/.test(s)), "mixed ASCII strings");
});

test("the samples are the same every run", () => {
  const take = (): string[] => {
    const out: string[] = [];
    $.runFact(fact([{ kind: "text" }, { kind: "text" }], [$.string, $.string], ((a: string, b: string) => (out.length < 5000 && out.push(a + "|" + b), true)) as (...args: never[]) => boolean));
    return out;
  };
  assert.deepEqual(take(), take());
});
