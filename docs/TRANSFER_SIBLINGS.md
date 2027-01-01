# How far can a shared funding failure reach?

Sharing a decision between siblings reduces survival from a single founder. Sharing it across every family can eliminate long-term survival completely. Here the expected offspring counts and individual chances of receiving funds stay fixed.

## One decision per family

Use [the two-slot founder](TRANSFER_FOUNDER.md) with joint transmission. Keep the same class means and common environmental flips. Each parent now receives funds with probability h = 3/4, independently between families. Unfunded parents leave no offspring. Divide both slot probabilities by h when funded. This is feasible since even the larger conditional probability is below one.

Write g(x) = 1−(1−x/2)². If x is the expected number of successful branches conditional on funding, separate decisions give g(hx), while shared funding gives h g(x). The difference is h(1−h)x²/4. For every fixed environmental history the shared survival probability at any horizon is between h times the original and the original. For the lower bound, assume each child's continuation probability is at least h times its original value. The conditional slot multiplier 1/h cancels this reduction. Monotonicity and the outer factor h complete the induction. Thus positive survival remains possible.

## A finite number of common sources

In generation t, Kₜ independent sources each succeed with probability h. Each family picks one uniformly and independently. The two funding indicators of different families have covariance h(1−h)/Kₜ. Source outcomes are fresh each generation, independent of the environment. A source is an availability condition with no congestion or storage. A generation with no live source kills every lineage.

| Funding rule | Descendants after 5 generations | After 12 |
|---|---:|---:|
| Separate slots | 38.49% | 21.61% |
| Independent families | 31.04% | 16.84% |
| Four sources | 28.32% | — |
| Two sources | 25.19% | — |
| One source | 17.60% | 2.27% |

Dashes mark horizons omitted from enumeration.

## How many sources suffice?

For this positive-growth founder and a deterministic schedule of positive integers Kₜ, the probability of indefinite survival is positive **exactly when the sum of 4^(−Kₜ) is finite**.

For example, in successive blocks j = 1, 2, … of length 4ʲ, using j sources gives eventual extinction. Using 2j permits survival. In general Kₜ = max(1, ceil(α log₄(t+1))) works exactly for α > 1. The model does not charge for the additional sources.

The probability of a complete outage in round t is 4^(−Kₜ). Independence gives a positive probability of avoiding every outage precisely under the stated summability condition. For a block of n rounds with constant risk b, the chance of no outage lies between 1−nb and 1/(1+nb).

To verify sufficiency, let Lₜ count live sources and fₜ = Lₜ/Kₜ. Conditional on the live fractions and the environmental history, families act independently. On histories without outages the expected size Sₜ is the previous conditional expected size multiplied by the product of fᵢ/h for i < t. This product has zero asymptotic log growth almost surely on those histories.

Indeed Kₜ tends to infinity. Set Xₜ = |log(max(1,Lₜ)/(h Kₜ))|. For K sources, outside the event L/K < h/2 the squared log is bounded by 4(L/K−h)²/h². On the exceptional event, Chebyshev gives probability O(1/K) and the squared log is O(1+log² K). Thus E[Xₜ²] tends to zero. The averages of these independent nonnegative variables converge to zero almost surely by Chebyshev along square sample sizes, summability of the resulting bounds and interpolation between consecutive squares. So Sₜ still grows exponentially on almost every outage-free history.

Finally use the [reciprocal survival calculation](TRANSFER_FOUNDER.md). Replace the two current expected parent counts by fₜ times those counts and use the funded slot probabilities. The row ratio bound is unchanged. The reciprocal increment is at most 9/(2 fₜ Sₜ), hence at most 9/Sₜ₊₁ because each funded parent has at most two offspring. The sum is finite, giving positive conditional survival. This comparison assumes an uncapped population and no rescue after an outage.

The [source budget](TRANSFER_UPKEEP.md) charges for independent sources before reproduction.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSiblings.lean) checks the sibling penalty, monotonicity, covariance algebra, shifted survival bound, telescoping and finite block inequalities. [Exact checks](../checks/verify_transfer_siblings.py) propagate outward-rounded probabilities for the displayed horizons and test ten blocks. Run python3 checks/verify_transfer_siblings.py and, from lean/mathlib, lake build Unification.Signalling.TransferSiblings. The probability limits and survival equivalence are on paper.

**Thesis.** Shared transmission can protect the parts of a working unit while shared exposure leaves a population vulnerable. The scale at which fates are linked matters.
