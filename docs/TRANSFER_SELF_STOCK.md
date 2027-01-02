# Does knowing your own stock weaken the incentive to share?

A member can benefit from a more accurate reading of its own resources while the group loses the incentive to maintain a shared reader. In the [reciprocal exchange model](TRANSFER_RECIPROCITY.md), the ceiling on the round price for strict participation falls from 5,544 to about 4,393 when members can see their starting stocks. The first member with reason to refuse is the one holding six half-units.

## What the member knows

Draw the two [partner arrangements](TRANSFER_REPLAY.md) with equal probability. Use the first probe, independent pair histories and a uniform permutation of the resulting stocks. Condition on unequal stocks because the normalisation divides by initial population variance. This keeps 1,853 of 1,856 possible multisets, weighted by probability. A member sees a private cue before committing to its five rounds of contacts. It knows the prior and schedule. It cannot see the realised group mean, variance or others' stocks.

Use the 60 orders that minimise imbalance at every prefix. As before, the cost is squared deviation from the group mean scaled by H divided by the initial variance, with interim weight 1/45 and price P/2 per contact. Conditional expected stock can change under refusal, so this objective now specifically models a penalty for imbalance. A yield function with an extra linear term may change the answer.

| Own half-units | Expected squared standardised deviation | Ceiling on P |
|---|---:|---:|
| 2 | 3.3835 | 4883.30 |
| 3 | 0.7722 | 5498.89 |
| 4 | 0.4085 | 5426.88 |
| 5 | 2.3479 | 5170.37 |
| 6 | 5.1535 | 4392.64 |

Below the lowest ceiling all members strictly prefer sharing against every unilateral refusal plan, assuming the others participate. At the ceiling a plan ties. At P = 5000 both extremes admit profitable refusals. This is a test of full participation. It does not predict what the population does after refusals begin.

## Which distinctions can a reader retain?

At P = 5000 exactly 14 of the 52 deterministic partitions of the five readings preserve strict participation. Four retain three signals and none retains more. If each signal must cover a contiguous interval, the only informative stable partition is **{2,3} and {4,5,6}**.

Allowing noncontiguous categories gives a different answer. To measure how much a reader distinguishes, draw two independent stocks from the focal marginal and ask how often their signals differ. Among stable partitions the unique maximum is **{4}, {5}, {2,3,6}** at 52.89%, compared with 60.83% under exact observation. This criterion counts distinctions without assigning them a biological value. The model assumes access only to the cue. It gives no incentive for an individual to discard an available exact reading.

A second comparison reports the true stock with probability q and otherwise draws independently from its marginal. At P = 5000 strict sharing survives for q below approximately 0.47248549. This is the probability of using the truthful channel. A redraw can also happen to be correct.

## Why one number suffices

For focal stock x, group mean μ and population variance v, put Z = (x−μ)²/v. The standardised stocks sum to zero and have sum of squares 22. Conditional on the multiset and x, the other 21 positions are exchangeable. Their individual second moments equal (22−Z)/21, their distinct pair products average (2Z−22)/420 and their products with the focal stock in standardised units average −Z/21.

For an integer path row, let c be its self weight, r the sum of other weights and m their sum of squares. Expanding the second moment of the weighted standardised sum and multiplying by 420 gives

    (21−Z) [22(m+c²)−(r+c)²] + (Z−1)(21c−r)².

Divide by the squared path total for the weighted average. Every plan's expected cost difference is affine in Z. Thus the only input needed is z = E[Z given the cue]. Without a cue z = 1. A member who actually knows it sits exactly at the mean has z = 0 and can keep its initial stock by refusing everything. Seeing four half-units alone never gives this certainty under the stated prior.

For each plan declining d contacts, the break-even P is twice the increase in expected imbalance cost divided by d. Comparing 1,023 plans in each order gives the same lower envelope throughout the required range.

    2/5 ≤ z ≤ 1       5544 + 198(z−1)
      1 ≤ z ≤ 21      5544 − (5544/20)(z−1)

Endpoint comparisons suffice because each competing line is affine and a plan attains each segment. All five posterior means exceed 2/5. Pooling signals averages their posterior means. Under redraw noise each becomes 1 + q(z−1), so the lowest ceiling is 5544 + q(4392.641900…−5544).

The [rare reader comparison](TRANSFER_INVASION.md) tests which cue earns the largest private gain under partial pooling.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSelfStock.lean) checks the moment identity, both interval comparisons, noise interpolation, fee arithmetic and closure under pooling. [Exact enumeration](../checks/verify_transfer_self_stock.py) computes the prior, verifies the endpoint certificates for 61,380 deviations and checks every partition. The conditional probability argument is on paper.

    python3 checks/verify_transfer_self_stock.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferSelfStock

**Thesis.** An organism's access to private information may affect its willingness to sustain a collective channel. The comparison suggests a reason to study which distinctions a biological receiver preserves. Whether such receivers evolve, and whether the effect persists with decisions during exchange, remain open.
