# trips

A large example: booking a trip for several travellers with a room and
activities, paying a deposit and then the rest, changing the booking,
cancelling it under a cancellation policy, and following each refund
until it arrives. Everything is kept in memory; no module has a `store`
line and no system deploys them.

| File | What it holds |
|---|---|
| `share.usef` | `Share.of(amount, part, whole)`: a share in whole numbers. Usef has no whole-number division, so the function is written in TypeScript and one fact about it is trusted |
| `ledger.usef` | The money of one booking as five numbers, and every step that changes them |
| `ledger-facts.usef` | Facts about those steps, proven by `usef consistency` |
| `terms.usef` | The cancellation policy and the dates that decide what a cancellation keeps |
| `trips.usef` | Bookings, payments and refunds: 22 actions and 1 read |

The code is in [`tests/codegen/trips/impl`](../../codegen/trips/impl) and
a run-through of it in [`tests/codegen/trips.test.ts`](../../codegen/trips.test.ts).

## What `usef verify` says

Run one operation at a time (`--only NAME`); all at once needs more
memory than a small machine has.

```sh
usef verify tests/projects/trips tests/codegen/trips/impl/trips.ts --only cancel
```

On 4 cores, with Z3 and cvc5:

| Operation | Result | Time |
|---|---|---|
| `cancelQuote` | proven for every state | 0.1s |
| `book` | proven for every state | 0.4s |
| `claimPayment` | proven for every state | 1.0s |
| `confirmPayment` | proven for every state | 2.5s |
| `rejectPayment` | proven for every state | 0.1s |
| `recordCash` | proven for every state | 0.6s |
| `undoPayment` | proven for every state | 1.2s |
| `cancel` | proven for every state | 8.1s |
| `cancelBySeller` | proven for every state | 11s |
| `cancelOverdue` | proven for every state | 1.3s |
| `reduce` | proven for every state | 0.5s |
| `undoReduction` | proven for every state | 0.6s |
| `planRefund` | proven for every state | 0.3s |
| `dropPlan` | proven for every state | 0.3s |
| `sendRefund` | proven for every state | 1.6s |
| `refundArrived` | proven for every state | 0.3s |
| `refundMissing` | proven for every state | 0.4s |
| `answerReport` | proven for every state | 0.2s |
| `escalate` | proven for every state | 0.2s |
| `settle` | proven for every state | 0.1s |
| `closeSilent` | proven for every state | 0.2s |
| `moveTrip` | proven for every state | 0.1s |
| `expire` | proven for every state | 0.3s |
| `leave` | **unknown** | 3m29s |

## Limits this example ran into

- **`leave` is not decided.** It saves the booking with the leaving
  travellers' lines filtered out. The verifier knows almost nothing about
  a filtered list (only that filtering an empty list gives an empty one),
  so it cannot show that the lines left are still at most 30 and still
  have distinct ids.
- **No whole-number division.** `Share.of` is trusted, with one fact
  pinned on it (`ofExact`). `usef facts` cannot run that fact, because
  the function has no body in the contract; `trips.test.ts` tries it on
  samples instead.
- **No loop over history.** A contract cannot replay a list of changes,
  so undo reaches only the last money change of a booking, which the
  booking stores a snapshot for.
- **A sum over a map is proven only up to 3 entries.** "The refunds of a
  booking add up to what its ledger promised back" is therefore a
  comment in `trips.usef` and not a rule; with it as a rule no action is
  proven for every state.
- **Proven lemmas can slow proofs down.** Each lemma about a function
  without a body is handed to the solver as a hint. The ledger's lemmas
  made `cancel` undecided, which is why they live in their own module,
  `LedgerFacts`, that no other module uses.
- `usef consistency` answers 121 of its 128 questions; the 7 undecided
  ones all ask "can this action succeed", for `cancel`,
  `cancelBySeller`, `cancelOverdue`, `undoPayment` and `leave`. The
  run-through test shows all of them but `cancelOverdue` succeeding.
