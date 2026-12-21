// The shared runtime: exact decimals, text, value equality, and the parsers.

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as $ from "./shop/ts/runtime.js";
import * as Shop from "./shop/ts/shop.js";
import * as Money from "./shop/ts/std/money.js";
import * as Text from "./shop/ts/std/text.js";

test("decimals are exact", () => {
  assert.equal($.dec("0.1").add($.dec("0.2")).toString(), "0.3");
  assert.equal($.dec("1.10").mul($.dec("3")).toString(), "3.30");
  assert.ok($.dec("2.50").equals($.dec("2.5")));
  assert.equal($.dec("-0.5").neg().toString(), "0.5");
  assert.equal($.dec("1").div($.dec("3")).toString().length, 36);
});

test("rounding modes", () => {
  const r = (s: string, m: Money.Rounding) => Money.round($.dec(s), 0 as never, m).toString();
  const he = { _tag: "HalfEven" } as const, hu = { _tag: "HalfUp" } as const;
  assert.equal(r("2.5", he), "2");
  assert.equal(r("3.5", he), "4");
  assert.equal(r("2.5", hu), "3");
  assert.equal(r("-2.5", hu), "-3");
  assert.equal(r("2.1", { _tag: "Up" }), "3");
  assert.equal(r("2.9", { _tag: "Down" }), "2");
});

test("Amount keeps at most two places and stays in range", () => {
  assert.ok(Money.parseAmount("12.34", "x").ok);
  assert.ok(!Money.parseAmount("12.345", "x").ok);
  assert.ok(!Money.parseAmount("-1", "x").ok);
  assert.ok(!Money.parseAmount(12.34, "x").ok, "decimals travel as strings");
});

test("sets and maps compare by value", () => {
  assert.ok($.equal({ a: [1, 2] }, { a: [1, 2] }));
  assert.ok(!$.equal({ a: [1, 2] }, { a: [2, 1] }));
  assert.ok($.equal(new Set([1, 2]), new Set([2, 1])));
  assert.ok($.isDistinct(["a", "b"]));
  assert.ok(!$.isDistinct([{ x: 1 }, { x: 1 }]));
});

test("an order must have distinct skus", () => {
  const line = { sku: "a", qty: 1, price: "1.00" };
  const order = (lines: unknown[]) => ({ id: "o1", owner: "ana", lines, tags: [], status: { _tag: "Open" } });
  assert.ok(Shop.parseOrder(order([line]), "o").ok);
  const twice = Shop.parseOrder(order([line, line]), "o");
  assert.ok(!twice.ok && twice.error.expected === "lines.map { it.sku }.isDistinct()");
  assert.ok(!Shop.parseOrder(order([]), "o").ok);
});

test("tagged unions and sets at the door", () => {
  assert.ok(Shop.parseStatus({ _tag: "Paid", at: 5 }, "s").ok);
  assert.ok(!Shop.parseStatus({ _tag: "Lost" }, "s").ok);
  assert.ok(!Shop.parseStatus({ _tag: "Paid" }, "s").ok);
  const tags = (t: unknown[]) => Shop.parseOrder({ id: "o1", owner: "ana", lines: [{ sku: "a", qty: 1, price: "1" }], tags: t, status: { _tag: "Open" } }, "o");
  assert.ok(tags(["x", "y"]).ok);
  assert.ok(!tags(["x", "x"]).ok, "a set arrives as a list without repeats");
});

test("Nfc rejects text that is not normalised, without changing it", () => {
  assert.ok(Shop.parseLabel("caf\u00e9", "l").ok);
  assert.ok(!Shop.parseLabel("cafe\u0301", "l").ok);
  assert.ok(!Shop.parseLabel("two\nlines", "l").ok);
});

// `matches` must mean what the proofs mean: the same rows are checked
// against the solver in crates/vow_logic/src/tests.rs.
function decode(s: string): string {
  return s.replace(/\\u\{([0-9a-fA-F]+)\}/g, (_, h: string) => String.fromCodePoint(parseInt(h, 16)));
}

test("patterns match as the proofs read them", () => {
  const rows = readFileSync(new URL("../patterns.tsv", import.meta.url), "utf8")
    .split("\n")
    .filter((l) => l !== "" && !l.startsWith("#"));
  assert.ok(rows.length > 10);
  for (const row of rows) {
    const [want, pattern, text] = row.split("\t") as [string, string, string];
    assert.equal($.matches(decode(text), pattern), want === "true", `${pattern} on ${text}`);
  }
});

test("a line with breaks in it is not one line", () => {
  assert.equal(Text.isOneLine("a\nb\nc"), false);
  assert.equal(Text.isOneLine("a\u2028b"), false);
  assert.equal(Text.isOneLine("one line"), true);
});

test("folding follows Unicode's table and is idempotent", () => {
  assert.equal(Text.fold("\u1E9E"), "ss");
  assert.equal(Text.fold("ß"), "ss");
  assert.equal(Text.fold("ΣΑΣ"), "σασ");
  assert.equal(Text.fold("ǅ"), "ǆ");
  assert.equal(Text.fold("ﬃ"), "ffi");
  for (let cp = 0; cp <= 0x10ffff; cp++) {
    if (cp >= 0xd800 && cp <= 0xdfff) continue;
    const c = String.fromCodePoint(cp);
    const once = Text.fold(c);
    assert.equal(Text.fold(once), once, `U+${cp.toString(16)}`);
    if (cp < 0x80) assert.equal(once, c.toLowerCase());
  }
});
