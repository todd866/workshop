# When can a partner voluntarily pay for hidden repair?

In the [role model](ECHO_ROLES.md), a holder may benefit from a correction that costs the other side more than it gains. Even when both would like the arrangement to continue, a holder can save resources today by withholding payment. A corrector can also collect rewards for lucky outcomes without doing the work.

## A repeated exchange

Use the K = 3 example with cost 0.25 per reversal. Relative to two holders, the beneficiary gains G = S−H and the corrector loses D = 0.25(1−S)−G per trial. Here H and S are mean accuracy without and with repair. Both G and D are positive and G exceeds D.

One party commits privately to repair or hold for a batch. The other remains a holder and chooses whether to honour a nonnegative payment after a public result. All quantities are per trial, including any payment. The next batch has continuation factor δ between zero and one. An observed refusal ends exchange. Both can fall back on holding without transfers. Because unilateral repair loses D and unilateral gifts cost resources, this fallback is credible. Either party may leave before a batch. Continuing terms are stationary and independent of the score once any payment is honoured.

This is a restricted [relational contract](https://www.gsb.stanford.edu/faculty-research/publications/relational-incentive-contracts). It assumes transferable resources, observable payment and the ability to remember a refusal. The offer is evaluated for stability. No bargaining or spontaneous discovery of the arrangement is assumed to have been explained.

## Which results should receive support?

Write Pᵢ and Qᵢ for the probabilities of each result with and without repair. Let t be the largest payment and wᵢ the fraction paid on result i. Define P and Q as the averages of wᵢ under the respective laws. For strict incentives,

* The corrector needs t(P−Q) > D to prefer effort over collecting rewards while holding.
* The payer needs t < δ(G−tP)/(1−δ) to honour even the largest payment rather than leave.

These conditions imply both parties prefer entering over the fallback. Eliminating t gives the exact test

    δ Σᵢ wᵢ [G(Pᵢ−Qᵢ) − D Pᵢ] > (1−δ)D.

Thus the best feasibility test pays the maximum on each positive coefficient and zero on negative ones. At equality one party is indifferent. A perfect observation of repair gives P = 1 and Q = 0, so the strict condition is δ > D/G. Indistinguishable outcomes cannot support repair. When there is only one interaction the payer keeps the resources.

## Counting successes

To isolate the role of evidence, draw independent public success flags with probabilities S or H under the two batch choices. This is a new sampling assumption. Consecutive trials within a single adjusting partnership can be correlated. Here one could sample a single trial from each of several independent partnerships. The batch choice applies to every trial. Partial effort and arbitrary history-dependent contracts are outside this calculation.

For n flags, the binomial likelihood ratio grows with the number of successes because S > H. The positive coefficients therefore select an upper tail without setting its cutoff in advance. More independent evidence cannot hurt at fixed δ because a rule can ignore the extra flag.

| Continuation per batch | First viable batch size | Minimum successes for payment at that size |
|---:|---:|---:|
| 0.80 | 2,442 | 2,020 |
| 0.90 | 811 | 677 |
| 0.95 | 448 | 378 |
| 0.99 | 197 | 171 |

In this example H ≈ 0.81158 and S ≈ 0.83511. With visible effort one observation suffices above δ ≈ 0.75238. With hidden effort at δ = 0.90 and 811 flags, the qualifying outcome occurs about 53.33% of the time under repair and 4.84% without it. The admissible bonus per trial is narrow, between 0.03649913 and 0.03650605 in forecast units, rounded. The model assumes liquidity for that bonus.

## When evidence takes time

Suppose batches settle at their end, with continuation δ = λⁿ between settlements when observations arrive one by one. Define Bₙ as the sum of positive coefficients above. The required per-observation factor must exceed

    [D/(D+Bₙ)]^(1/n).

For the supplied policy scores this threshold is lowest near 794 observations, at approximately 0.999870. With geometric survival that corresponds to a mean lifetime of about 7,689 observation intervals. These numbers are sensitive to the fitted scores. Since Bₙ ≤ G−D, every batch longer than 10,000 needs at least (D/G)^(1/10001), already worse than the numerical minimum. At fixed duration, gathering independent evidence in parallel avoids the serial delay penalty. Whether the extra observations are independent and affordable is a separate question.

**Thesis.** A shared resource arrangement can fail because the evidence needed to sustain it arrives too slowly. This gives a reason to study parallel observations in populations. It does not show that a group will invent the payment rule or that a living system can run it.

[Lean](../lean/mathlib/Unification/Signalling/EchoSupport.lean) checks the cleared bonus identity and the finite upper bound for arbitrary payment fractions. Incentives, likelihood ordering and the long-batch bound are written arguments. The [distribution replay](../checks/verify_echo_support.py) recomputes the learned scores and scans up to 2,000 observations. A [separate tail calculation](../checks/verify_echo_delay.py) uses those fixed scores through 10,000, reproduces the three crossings below 2,000 and finds the fourth. Numerical thresholds use floating point.

    (cd lean/mathlib && lake build Unification.Signalling.EchoSupport)
    python3 -B checks/verify_echo_support.py
    python3 -B checks/verify_echo_delay.py
