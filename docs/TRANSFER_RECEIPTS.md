# Can a reader learn the value of a new partner from its own receipts?

Yes, if it can recognise a fresh match. In the [convention model](TRANSFER_CONVENTION.md), counting every early encounter can give the wrong decision even with an exact population average. A local test removes this bias. It uses the previous total and two flags from the next encounter.

## A receipt that marks a fresh match

Keep the flip probability at 1/4. Only readers who earned five or six half-units can pay for continued contact. A reader earning exactly four will read early next block. Its partner cannot have earned more than four, so the two must separate. The next partner is a random draw from the available pool in the deterministic large-population model. Every input pair earns four each on the no-flip path, so the chance of this marker conditional on the past is at least 27/64.

In the following block let A and C indicate that the reader alone found the resource at ticks two and three respectively. A sole find pays two half-units. Compute

    X = (15 − 60 A − 32 C)/96.

Against early, middle and late partners the probabilities of A are 0, 1/4 and 1/4. Only a late partner permits C, with probability 3/16. The three expected scores are 5/32, 0 and −2/32. Thus for available shares e,m,l the expected score is (5e−2l)/32. This is exactly the [five earner's gross gain](TRANSFER_PAYER.md) from keeping a partner rather than rematching. Add 1/16 for six earners. The calculation estimates a payoff directly without reconstructing the population.

## Why selection of observations matters

After eight updates from uniform schedules under each fixed convention, the exact conditional means are as follows, rounded. Use a continuing fee of 0.0945.

| Who retains | Fresh matches | All early readers |
|---|---:|---:|
| Six earners | 0.09250 | 0.08378 |
| Five and six earners | 0.09648 | 0.07643 |

In the second population an observer using every early encounter would decline contact after earning five. Including partners chosen for their complementarity makes the outside option look too good. More samples from that same mixture cannot remove the bias.

## Can local decisions maintain both histories?

The following sufficient bound is deliberately conservative. Initialise the two populations as in the earlier price comparison. Let each reader keep its first decision rule for three updates and one training epoch. The two starting rules can be selected using the same initial five-earner estimate of 0.095 at first prices of 0.10 and 0.09. After the first block the price is 0.0945 in both populations. After training, readers discard their starting rules and choose from local observations alone.

An epoch contains 22 million disjoint two-block trials. Keep the current payment rule fixed during the epoch. In a marked trial add X−0.0945 to one accumulator and X+1/16−0.0945 to another. Unmarked trials add zero. At the end pay for the corresponding income class next epoch exactly when its sum is positive. Clear both sums. Scaling by 12,000 gives integer updates and two signed 39-bit accumulators suffice, excluding the epoch clock and flags.

Here is the argument for arbitrarily many epochs in the deterministic population limit.

1. The two neighbourhoods in the [contraction calculation](TRANSFER_CONVENTION.md) have radius 1/500 in total variation. If at most 1/6000 of pair mass changes its decision, the distribution stays inside its neighbourhood. The error in the five-earner gain is at most (7/20)(1/500+1/6000). At the two centres the gain is respectively in [0.09249,0.09250] and above 0.09648. Both decisions therefore have the correct margin of at least 0.0012 throughout their respective neighbourhoods.
2. Condition on a reader's past before each trial. Its marker can be history dependent. Conditional on a marker the new match is random and future flips are independent. With the sign oriented toward the prescribed decision, each increment therefore has conditional mean at least (27/64) × 0.0012 ≥ 1/2000. Each increment including zero lies in an interval of width at most one.
3. For a bounded increment of width one, the conditional log moment generating function after centring has second derivative at most 1/4, since it is a variance under reweighting. Integrating twice bounds it by λ²/8. Iterating conditional expectations and applying the exponential tail bound at λ = 4/2000 gives a wrong-sign probability at most exp(−2N/2000²) per accumulator. No independence between trials is needed.
4. At N = 22 million the sum of the two bounds is below 1/12000. In the population law this bounds the mass of readers with either decision wrong. Even if all such readers have different partners, they affect at most 1/6000 of pair mass. The same bound applies throughout the next epoch because decisions are frozen within it. This closes the induction.

The statement concerns population fractions at each epoch. Individual readers may err repeatedly. It gives no infinite-time guarantee for a finite population. The training duration, recharge rule, calibrated score, shared epoch clock and continuing availability of random new partners are assumptions. The estimate is a sufficient sample count, not a minimum or a proposed biological timescale.

The [contact test](TRANSFER_WITNESS.md) checks what a reader gains by also observing whether a partnership continued.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferReceipts.lean) checks the marker, score range, exact path means, separation margins, tail constants and conversion from reader errors to affected pairs. The conditional probability argument and population induction above are on paper. The [checker](../checks/verify_transfer_receipts.py) independently compares the score against direct earnings, checks the biased control using rational populations and verifies the accumulator and concentration bounds. Run `python3 -B checks/verify_transfer_receipts.py` at the root and `lake env lean Unification/Signalling/TransferReceipts.lean` in lean/mathlib with imports built.

**Thesis.** Resource exchange can tell a receiver which experiences are informative about the alternatives it has forgone. The remaining question is how a useful score and a shorter training period might arise.
