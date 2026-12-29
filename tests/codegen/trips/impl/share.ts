// The one function of the trips example that Usef can't check: the Share
// contract has no body for it, only a trusted fact, because Usef has no
// whole-number division. trips.test.ts runs that fact on samples.

import * as Number from "../ts/std/number.js";
import * as Share from "../ts/share.js";

export const share: Share.Api = {
  // amount * part / whole, rounded down; nothing of nothing
  of(amount, part, whole) {
    if (whole === 0n) return 0n as Number.Nat;
    return ((amount * part) / whole) as Number.Nat;
  },
};
