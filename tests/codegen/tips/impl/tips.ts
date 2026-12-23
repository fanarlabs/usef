// The implementation of the Tips contract, against the generated code.
// `usef verify` checks it against tips.usef. The charge is a call to another
// module's action: one step of its own, made once, after the checks that
// don't need its result, and before the tip is saved.

import * as $ from "../ts/runtime.js";
import * as Tips from "../ts/tips.js";

export const impl: Tips.Api = {
  async give(ctx, id, amount) {
    const user = await ctx.Session.user();
    if (user === null) return $.err(Tips.NotSignedIn());
    const s = Tips.tipsStore(ctx.Postgres);
    const ref = s.ref(id);
    // a tip given already is never charged again
    const seen = await ctx.Postgres.get(ref);
    if (seen !== null) return $.err(Tips.AlreadyGiven(id));
    const charged = await ctx.Payments.charge(id, amount);
    if (!charged.ok) return charged; // charge has no errors: never taken
    const outcome = charged.value;
    while (true) {
      // the answer is given at one moment where the tip isn't there yet
      const row = await ctx.Postgres.get(ref);
      if (row !== null) throw new $.Defect("another request gave a tip with the same id meanwhile");
      if (outcome._tag === "Declined") return $.err(Tips.Declined(outcome.reason));
      if (outcome._tag === "Timeout") return $.err(Tips.PaymentTimedOut());
      const tip: Tips.Tip = { id, from: user, amount };
      const r = await ctx.Postgres.transaction(new Map([[ref, null]]), [], new Map([[ref, s.row(id, tip)]]));
      if (r.ok && r.value._tag === "Committed") return $.ok(tip);
      if (r.ok && r.value._tag === "Unknown") throw new $.Defect("Postgres lost the connection during COMMIT");
    }
  },
};
