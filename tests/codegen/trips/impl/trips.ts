// The implementation of the Trips contract, as an AI would write it against
// the generated code. `usef verify` checks it against trips.usef.
//
// Nothing here talks to a database: the contract's three states have no
// store line, so the code reads and writes them as three maps in `ctx.Trips`.
//
// The sums come from the contract's own functions (`Ledger.pay`,
// `Ledger.leave`, `Terms.keepsAt`, `Trips.priceOf` ...), which Usef
// generates. What is written here is the rest: which checks run, in which
// order, and what is saved.

import * as $ from "../ts/runtime.js";
import * as Ledger from "../ts/ledger.js";
import * as Number from "../ts/std/number.js";
import * as Share from "../ts/share.js";
import * as Terms from "../ts/terms.js";
import * as Trips from "../ts/trips.js";

type Ctx = { readonly Trips: Trips.Store; readonly Share: Share.Api };

// a booking that can still be cancelled or changed
function isOpen(s: Trips.Status): boolean {
  return s._tag === "Unpaid" || s._tag === "DepositReview" || s._tag === "Booked";
}

// a refund the organizer now owes
function owed(id: $.Id, booking: $.Id, amount: bigint, reason: Trips.Reason): Trips.Refund {
  return {
    id,
    booking,
    amount: amount as Trips.Price,
    reason,
    status: { _tag: "Owed" },
    report: { _tag: "None" },
    sentAt: null,
    closedAt: null,
  };
}

export const impl: Trips.Api = {
  async cancelQuote(ctx, id, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return null;
    const ledger = Ledger.leave(ctx, b.ledger, b.ledger.booked, Terms.keepsAt(b.policy, b.dates, now));
    return (ledger.refunded - b.ledger.refunded) as Number.Nat;
  },

  async book(ctx, id, lines, deposit, policy, startsAt, now) {
    if ((await ctx.Trips.bookings.get(id)) !== null) return $.err(Trips.IdTaken(id));
    if (!lines.some((l) => l.kind._tag === "Traveller")) return $.err(Trips.NoTraveller());
    const total = Trips.priceOf(lines);
    if (deposit > total) return $.err(Trips.BadDeposit());
    if (now >= startsAt) return $.err(Trips.TooLate());
    const booking: Trips.Booking = {
      id,
      status: { _tag: "Unpaid" },
      lines,
      ledger: Ledger.open(total, deposit),
      policy,
      dates: { bookedAt: now, startsAt, freeCancelUntil: null, balanceExtendedUntil: null },
      pending: null,
      last: { _tag: "Nothing" },
      refundSent: false,
    };
    await ctx.Trips.bookings.put(id, booking);
    return $.ok(booking);
  },

  async claimPayment(ctx, id, paymentId) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if ((await ctx.Trips.payments.get(paymentId)) !== null) return $.err(Trips.IdTaken(paymentId));
    if (b.pending !== null) return $.err(Trips.InReview());
    if (b.status._tag !== "Unpaid" && b.status._tag !== "Booked") return $.err(Trips.NotOpen(id));
    const due = b.status._tag === "Unpaid" ? b.ledger.deposit : Ledger.remaining(b.ledger);
    if (due === 0n) return $.err(Trips.NothingToPay());
    const payment: Trips.Payment = {
      id: paymentId,
      booking: id,
      amount: due,
      cash: false,
      status: { _tag: "Pending" },
    };
    await ctx.Trips.payments.put(paymentId, payment);
    if (b.status._tag === "Unpaid") {
      await ctx.Trips.bookings.put(id, { ...b, pending: paymentId, status: { _tag: "DepositReview" } });
    } else {
      await ctx.Trips.bookings.put(id, { ...b, pending: paymentId });
    }
    return $.ok(payment);
  },

  async confirmPayment(ctx, id, paymentId, refundId) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.pending !== paymentId) return $.err(Trips.NotPending(paymentId));
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    const payment = (await ctx.Trips.payments.get(paymentId))!;
    const ledger = Ledger.pay(b.ledger, payment.amount);
    const back = ledger.refunded - b.ledger.refunded;
    await ctx.Trips.payments.put(paymentId, { ...payment, status: { _tag: "Confirmed" } });
    const last: Trips.Last = { _tag: "Paid", payment: paymentId, was: b.ledger };
    if (b.status._tag === "DepositReview") {
      await ctx.Trips.bookings.put(id, { ...b, pending: null, status: { _tag: "Booked" }, ledger, last });
    } else {
      await ctx.Trips.bookings.put(id, { ...b, pending: null, ledger, last });
    }
    if (back > 0n) await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "LatePayment" }));
    return $.ok(undefined);
  },

  async rejectPayment(ctx, id, paymentId) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.pending !== paymentId) return $.err(Trips.NotPending(paymentId));
    const payment = (await ctx.Trips.payments.get(paymentId))!;
    await ctx.Trips.payments.put(paymentId, { ...payment, status: { _tag: "Rejected" } });
    if (b.status._tag === "DepositReview") {
      await ctx.Trips.bookings.put(id, { ...b, pending: null, status: { _tag: "Unpaid" } });
    } else {
      await ctx.Trips.bookings.put(id, { ...b, pending: null });
    }
    return $.ok(undefined);
  },

  async recordCash(ctx, id, paymentId, amount) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if ((await ctx.Trips.payments.get(paymentId)) !== null) return $.err(Trips.IdTaken(paymentId));
    if (b.pending !== null) return $.err(Trips.InReview());
    if (b.status._tag !== "Unpaid" && b.status._tag !== "Booked") return $.err(Trips.NotOpen(id));
    if (amount > Ledger.remaining(b.ledger)) return $.err(Trips.TooMuch());
    if (b.status._tag === "Unpaid" && amount < b.ledger.deposit) return $.err(Trips.BadDeposit());
    const payment: Trips.Payment = {
      id: paymentId,
      booking: id,
      amount: amount as Number.Nat,
      cash: true,
      status: { _tag: "Confirmed" },
    };
    await ctx.Trips.payments.put(paymentId, payment);
    await ctx.Trips.bookings.put(id, {
      ...b,
      status: { _tag: "Booked" },
      ledger: Ledger.pay(b.ledger, amount as Number.Nat),
      last: { _tag: "Paid", payment: paymentId, was: b.ledger },
    });
    return $.ok(undefined);
  },

  async undoPayment(ctx, id, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.last._tag !== "Paid") return $.err(Trips.CannotUndo());
    if (b.status._tag !== "Booked" || b.refundSent || b.pending !== null) return $.err(Trips.CannotUndo());
    const was = b.last.was;
    if (was.refunded !== b.ledger.refunded) return $.err(Trips.CannotUndo());
    const payment = (await ctx.Trips.payments.get(b.last.payment))!;
    await ctx.Trips.payments.put(b.last.payment, { ...payment, status: { _tag: "Undone" } });
    const dates = Terms.afterCorrection(b.dates, now);
    if (was.paid === 0n && now < b.dates.startsAt) {
      // no payment is left: the booking goes, and nothing was held
      await ctx.Trips.bookings.put(id, {
        ...b,
        status: { _tag: "Cancelled" },
        ledger: Ledger.leave(ctx, was, was.booked, { _tag: "Nothing" }),
        last: { _tag: "Nothing" },
        dates,
      });
    } else {
      await ctx.Trips.bookings.put(id, { ...b, ledger: was, last: { _tag: "Nothing" }, dates });
    }
    return $.ok(undefined);
  },

  async cancel(ctx, id, now, refundId, expect) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (!isOpen(b.status)) return $.err(Trips.NotOpen(id));
    if (now >= b.dates.startsAt) return $.err(Trips.TripStarted());
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    const ledger = Ledger.leave(ctx, b.ledger, b.ledger.booked, Terms.keepsAt(b.policy, b.dates, now));
    const back = ledger.refunded - b.ledger.refunded;
    if (back !== expect) return $.err(Trips.QuoteChanged(back as Number.Nat));
    await ctx.Trips.bookings.put(id, { ...b, status: { _tag: "Cancelled" }, ledger, last: { _tag: "Nothing" } });
    if (back > 0n) {
      await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "CustomerCancelled" }));
    }
    return $.ok(undefined);
  },

  async cancelBySeller(ctx, id, by, now, refundId) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (!isOpen(b.status)) return $.err(Trips.NotOpen(id));
    if (now >= b.dates.startsAt) return $.err(Trips.TripStarted());
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    const ledger = Ledger.leave(ctx, b.ledger, b.ledger.booked, { _tag: "Nothing" });
    const back = ledger.refunded - b.ledger.refunded;
    await ctx.Trips.bookings.put(id, { ...b, status: { _tag: "Cancelled" }, ledger, last: { _tag: "Nothing" } });
    if (back > 0n) {
      if (by._tag === "Organizer") {
        await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "OrganizerCancelled" }));
      } else {
        await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "PlatformCancelled" }));
      }
    }
    return $.ok(undefined);
  },

  async cancelOverdue(ctx, id, now, refundId) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.status._tag !== "Booked" || now >= b.dates.startsAt) return $.err(Trips.NotOverdue());
    if (now < Terms.balanceDueAt(b.policy, b.dates)) return $.err(Trips.NotOverdue());
    if (Ledger.remaining(b.ledger) === 0n || b.pending !== null) return $.err(Trips.NotOverdue());
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    const ledger = Ledger.leave(ctx, b.ledger, b.ledger.booked, { _tag: "Deposit" });
    const back = ledger.refunded - b.ledger.refunded;
    await ctx.Trips.bookings.put(id, { ...b, status: { _tag: "Cancelled" }, ledger, last: { _tag: "Nothing" } });
    if (back > 0n) {
      await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "BalanceOverdue" }));
    }
    return $.ok(undefined);
  },

  async leave(ctx, id, leaving, now, refundId, expect) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (!isOpen(b.status)) return $.err(Trips.NotOpen(id));
    if (now >= b.dates.startsAt) return $.err(Trips.TripStarted());
    if ($.any(leaving, (l) => !b.lines.some((x) => x.id === l))) return $.err(Trips.UnknownLine());
    if (leaving.size === 0) return $.err(Trips.NobodyLeaves());
    if (!b.lines.some((x) => x.kind._tag === "Traveller" && !$.any(leaving, (l) => l === x.id))) {
      return $.err(Trips.LastTraveller());
    }
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    // their part of today's price, from the prices the lines were booked at
    const part = ctx.Share.of(b.ledger.booked, Trips.partOf(b.lines, leaving), Trips.priceOf(b.lines));
    const ledger = Ledger.leave(ctx, b.ledger, part, Terms.keepsAt(b.policy, b.dates, now));
    const back = ledger.refunded - b.ledger.refunded;
    if (back !== expect) return $.err(Trips.QuoteChanged(back as Number.Nat));
    const lines = Trips.staying(b.lines, leaving);
    await ctx.Trips.bookings.put(id, { ...b, lines, ledger, last: { _tag: "Nothing" } });
    if (back > 0n) {
      await ctx.Trips.refunds.put(refundId, owed(refundId, id, back, { _tag: "TravellersLeft" }));
    }
    return $.ok(undefined);
  },

  async reduce(ctx, id, amount, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.status._tag !== "Booked") return $.err(Trips.NotOpen(id));
    if (now > Terms.priceChangesUntil(b.dates)) return $.err(Trips.TooLate());
    if (amount > Ledger.remaining(b.ledger) || amount > b.ledger.booked) return $.err(Trips.TooMuch());
    await ctx.Trips.bookings.put(id, {
      ...b,
      ledger: Ledger.reduce(b.ledger, amount as Number.Nat),
      last: { _tag: "Reduced", old: b.ledger },
    });
    return $.ok(undefined);
  },

  async undoReduction(ctx, id, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.last._tag !== "Reduced") return $.err(Trips.CannotUndo());
    if (b.status._tag !== "Booked" || b.pending !== null) return $.err(Trips.CannotUndo());
    if (b.last.old.refunded !== b.ledger.refunded) return $.err(Trips.CannotUndo());
    await ctx.Trips.bookings.put(id, {
      ...b,
      ledger: b.last.old,
      last: { _tag: "Nothing" },
      dates: Terms.afterCorrection(b.dates, now),
    });
    return $.ok(undefined);
  },

  async planRefund(ctx, id, refundId, amount) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.status._tag !== "Booked") return $.err(Trips.NotOpen(id));
    if ((await ctx.Trips.refunds.get(refundId)) !== null) return $.err(Trips.IdTaken(refundId));
    if (Ledger.remaining(b.ledger) !== 0n) return $.err(Trips.NotPaidUp());
    if (amount > b.ledger.booked) return $.err(Trips.TooMuch());
    await ctx.Trips.refunds.put(refundId, {
      id: refundId,
      booking: id,
      amount,
      reason: { _tag: "Partial" },
      status: { _tag: "Planned" },
      report: { _tag: "None" },
      sentAt: null,
      closedAt: null,
    });
    return $.ok(undefined);
  },

  async dropPlan(ctx, refundId) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.status._tag !== "Planned") return $.err(Trips.NotPlanned());
    await ctx.Trips.refunds.remove(refundId);
    return $.ok(undefined);
  },

  async sendRefund(ctx, id, refundId, amount, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null || r.booking !== id) return $.err(Trips.NoRefund(refundId));
    if (r.status._tag !== "Planned" && r.status._tag !== "Owed") return $.err(Trips.NotDue());
    if (amount !== r.amount) return $.err(Trips.RefundChanged());
    if (r.status._tag === "Planned") {
      // a plan only becomes a refund if the booking is still paid up and still costs that much
      if (Ledger.remaining(b.ledger) !== 0n || r.amount > b.ledger.booked) return $.err(Trips.RefundChanged());
      await ctx.Trips.refunds.put(refundId, { ...r, status: { _tag: "Sent" }, sentAt: now });
      await ctx.Trips.bookings.put(id, {
        ...b,
        refundSent: true,
        ledger: Ledger.reduce(b.ledger, r.amount as Number.Nat),
        last: { _tag: "Nothing" },
      });
    } else {
      await ctx.Trips.refunds.put(refundId, { ...r, status: { _tag: "Sent" }, sentAt: now });
      await ctx.Trips.bookings.put(id, { ...b, refundSent: true });
    }
    return $.ok(undefined);
  },

  async refundArrived(ctx, refundId) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.status._tag !== "Sent" && r.status._tag !== "Closed") return $.err(Trips.NotSent());
    await ctx.Trips.refunds.put(refundId, { ...r, status: { _tag: "Received" } });
    return $.ok(undefined);
  },

  async refundMissing(ctx, refundId, now) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.status._tag === "Sent") {
      if (r.report._tag === "None") {
        await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Open", at: now } });
        return $.ok(undefined);
      }
      if (r.report._tag === "Answered") {
        await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Disputed" } });
        return $.ok(undefined);
      }
      return $.err(Trips.CannotReport());
    }
    if (r.status._tag === "Closed" && r.report._tag === "None" && now < Terms.reportableUntil(r.closedAt!)) {
      await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Open", at: now } });
      return $.ok(undefined);
    }
    return $.err(Trips.CannotReport());
  },

  async answerReport(ctx, refundId, now) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.report._tag !== "Open") return $.err(Trips.NotReported());
    await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Answered", since: now } });
    return $.ok(undefined);
  },

  async escalate(ctx, refundId, now) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.report._tag !== "Open") return $.err(Trips.NotDue());
    if (now < Terms.answerDueAt(r.report.at)) return $.err(Trips.NotDue());
    await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Disputed" } });
    return $.ok(undefined);
  },

  async settle(ctx, refundId, wasSent, now) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.report._tag !== "Disputed") return $.err(Trips.NotDisputed());
    if (r.status._tag !== "Sent" && r.status._tag !== "Closed") return $.err(Trips.NotDisputed());
    if (wasSent) {
      await ctx.Trips.refunds.put(refundId, {
        ...r,
        report: { _tag: "Settled" },
        status: { _tag: "Closed" },
        closedAt: now,
      });
    } else {
      await ctx.Trips.refunds.put(refundId, { ...r, report: { _tag: "Settled" }, status: { _tag: "Owed" } });
    }
    return $.ok(undefined);
  },

  async closeSilent(ctx, refundId, now) {
    const r = await ctx.Trips.refunds.get(refundId);
    if (r === null) return $.err(Trips.NoRefund(refundId));
    if (r.status._tag !== "Sent" || r.report._tag !== "None") return $.err(Trips.NotDue());
    if (now < Terms.closesAt(r.sentAt!)) return $.err(Trips.NotDue());
    await ctx.Trips.refunds.put(refundId, { ...r, status: { _tag: "Closed" }, closedAt: now });
    return $.ok(undefined);
  },

  async moveTrip(ctx, id, startsAt, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (!isOpen(b.status)) return $.err(Trips.NotOpen(id));
    if (now >= b.dates.startsAt) return $.err(Trips.TripStarted());
    if (startsAt <= now) return $.err(Trips.TooLate());
    await ctx.Trips.bookings.put(id, { ...b, dates: Terms.afterMove(b.dates, startsAt, now) });
    return $.ok(undefined);
  },

  async expire(ctx, id, now) {
    const b = await ctx.Trips.bookings.get(id);
    if (b === null) return $.err(Trips.NoBooking(id));
    if (b.status._tag !== "Unpaid" || now < Terms.holdEnds(b.dates)) return $.err(Trips.NotDue());
    await ctx.Trips.bookings.put(id, { ...b, status: { _tag: "Expired" } });
    return $.ok(undefined);
  },
};
