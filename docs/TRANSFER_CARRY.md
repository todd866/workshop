# Can saving resources make a receiver worthwhile?

A [single known bill](TRANSFER_GATE.md) leaves a perfect sign cue with no advantage. Add a second bill, carry the entire unused reserve forward and allow just one gate decision before the first payment. Pay each bill if affordable and skip it otherwise. Each completion counts once. No further income arrives.

## Two known bills

Start with b credits. A closed gate keeps the balance. Opening adds or removes a credits with equal probability, floored at zero. A reader costs k credits before the flow. Assume integer quantities and 0 ≤ k,a ≤ b. Compare reading and opening on a positive sign with the better of always opening and always closing for free.

The [two-claim identity](TRANSFER_RATION.md) gives the count at balance z as the number of thresholds reached among min(x,y) and x+y for bills x and y. A perfect reader strictly improves on both free actions exactly when

    b−a < min(x,y) ≤ b−k    and    b < x+y ≤ b−k+a.

In that case withdrawal completes zero, closing one and inflow two, both with and without the fee. A cue with symmetric error e therefore earns 1.5−e completions against one for either free action. With e between zero and one half a noisy cue cannot outperform a perfect one.

Some nonnegative integer pair of bills permits a strict gain exactly when

    k < a    and    b+k+2 ≤ 3a.

At b = 36 and k = 1, a flow of 12 is too small for every known pair. At 13, bills of 24 each work. This is an existence statement. The earlier synthetic claim law gives no weight to winning pairs at 13.

## When tomorrow's bill is hidden

Keep b = 36, k = 1 and a = 12. Today's bill is 30. Tomorrow's bill is independently 12 with probability p and 30 otherwise. The following counts apply even after the fee.

| Tomorrow | Withdrawal | Closed | Inflow |
|---|---:|---:|---:|
| 12 | 1 | 1 | 2 |
| 30 | 0 | 1 | 1 |

Knowing tomorrow's bill lets the owner open for 12 and close for 30. Without that knowledge the best free score is max(1, 0.5+p). Reading earns 1+(p−e)/2. It wins exactly when **e < p < 1−e**. At p = 0.5 and e = 0.1 this means 1.2 completions instead of 1. Knowing tomorrow's bill for free would give 1.25. Uncertainty raises the value of this particular cue while reducing attainable performance.

## Paying on demand or every time

Draw both bills independently from the earlier seasonal law. At 10% error and a one-credit fee, compare two ways to fund the reader. An optional reader pays only when consulted after seeing the available bills. A permanently funded reader pays on every pair even if it ignores the cue. Entries are extra expected completions per pair against the best free policy given the same bills.

| Flow | Both known, optional | Both known, permanent | Tomorrow hidden, optional | Tomorrow hidden, permanent |
|---:|---:|---:|---:|---:|
| 12 | 0 | −0.09476 | +0.00209 | −0.04616 |
| 16 | +0.00079 | −0.06804 | +0.02107 | −0.01667 |
| 24 | +0.02044 | −0.06403 | +0.03569 | −0.00098 |

The optional policy assumes free access to the decision to consult. Its gain bounds the additional fixed overhead it could tolerate in expected completions. A fixed stock charge must be evaluated separately.

The [shared account](TRANSFER_BUFFER.md) funds ongoing operation from the flows themselves.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferCarry.lean) proves the known-bill criterion, existence threshold, completion counts, example rows and hidden-bill inequality. The probabilistic interpretation is on paper. [Exact enumeration](../checks/verify_transfer_carry.py) checks 101,332 small cases at 10% error and evaluates all four binary rules for the seasonal comparison. Run python3 checks/verify_transfer_carry.py and, under lean/mathlib, lake build Unification.Signalling.TransferCarry.

**Thesis.** Carrying resources forward creates a second use for a signal. A receiver can protect tomorrow's options even when today's demand is already known. A benefit on selected occasions leaves the cost of keeping the receiver available to be explained.
