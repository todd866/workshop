# Does a change of partners survive random births and deaths?

For a fixed, feasible rearrangement of the [mixed equilibrium](TRANSFER_INSTABILITY.md), the probability of the predicted final type tends to one as the even population size grows. This is a limit result. It gives no practical population threshold and does not cover a fixed number of swaps in a growing population.

The smallest population gives a useful counterexample to any universal advantage. With two readers there is only one possible partner. Paying for contact lowers the contributor's fixation probability compared with free activation for all nine ordered initial schedule pairs. From two early readers the probability falls from 1/2 to about 0.499999788 at 0.1% replacement and 0.499997918 at 1%. The effect is tiny because equal schedules initially offer no surplus.

## Finite rules

Use early newborns, price 1/9 and death probability d equal to 0.001 or 0.01. Each of N/2 pairs independently draws its four-tick path. Each excess unit activates independently with probability 1/8 for a contributor. Charge every actual activation. Each reader independently dies after earnings are settled. Fill vacancies by independent parent draws with replacement from the entire pre-death population in proportion to realised net earnings. Surviving paid pairs stay together. Uniformly match all loose readers, including newborns, without self-pairing. There is no mutation.

At every finite N both outcomes have positive probability from a mixed population. All readers can die and all offspring can draw the same parent. This event has a positive lower bound at fixed N since all rewards are between one and three. Thus eventual fixation is almost sure.

## How the large-population argument works

Write P for the empirical symmetric ordered pair matrix, F for the deterministic update and S for the desired pure resident equilibrium. Use entrywise L1. For any sequence of initial matrices tending to a point whose deterministic trajectory converges to S, the probability of fixation of that resident tends to one. Three estimates give the argument.

**One block.** For any fixed tolerance, the probability that the empirical next matrix differs from F(P) by more than that tolerance is O(1/N), uniformly in P. Before parent sampling, earnings, vacancies, survivor counts and held pair fractions are averages of independent bounded pair contributions. Apply the variance bound and Chebyshev coordinate by coordinate. Parent probabilities have denominator at least N in whole units. Conditional multinomial offspring fractions have variance at most 1/N. The deterministic loose fraction exceeds 0.9 by the [retention bound](TRANSFER_INSTABILITY.md). Away from its small exceptional event the expected matching table differs from the product table by O(1/N) because a reader cannot pair with itself. Its entries have variance O(1/N) since two disjoint specified pairs have joint matching probability 1/((L−1)(L−3)) for L loose readers, overlapping pairs are exclusive and single pairs have probability 1/(L−1). These bounds also cover the loose composition and gross parent denominator before matching. Continuity gives convergence in probability over every fixed number of blocks.

**Near a pure resident.** Weight every minority reader by H indexed by its schedule and its partner's type and schedule. Let W be the sum divided by N and y the minority fraction. The [checker](../checks/verify_transfer_fixation.py) certifies 1 < H < 3 for all 18 rows per case, including a minority partner. At the pure resident pool it verifies

    K H + d r (νH) / M ≤ (1−10⁻¹⁰) H.

Here K keeps a surviving focal reader with its actual partner if retained and otherwise draws from the resident loose pool. The vector r gives expected focal rewards, M the resident mean and ν the newborn pairing law. The [renewal calculation](TRANSFER_REPLACEMENT.md) supplies the resident pool and mean. The checker widens the weighted rematching and newborn expectations by the pool error times the span of H and uses a lower bound for M. Floating point proposes weights only.

For all sufficiently small fixed radii R and sufficiently large N, whenever ‖P−S‖ ≤ R,

    E[W′ | P] ≤ (1−1/(2×10¹⁰)) W.

To see why the error is relative even for one minority reader, first replace rematch weights by their resident averages, keeping retained pairs exact. Conditional on the loose list, excluding the focal reader costs O(1/N) on the good event. Pool discrepancies multiply at most y plus the minority newborn fraction Z. Conditional on receipts and deaths, Z is a scaled binomial with success probability at most 3y. Hence E[Z²] ≤ 9y²+3y/N ≤ 12y² for y positive. Cauchy–Schwarz bounds the contribution on a bad event of probability p by a constant times y√p. For the expected number of minority births, average deaths first, independently of earnings. Replacing the mean reward denominator by M costs at most a constant times y times its discrepancy, since total minority receipts per capita are at most 3y. The one-block bounds and continuity make the total error arbitrarily small times y by first shrinking tolerance and radius, then increasing N. Since y ≤ W, half the strict margin suffices.

**From local decline to fixation.** Stop at the first exit from ‖P−S‖ ≤ R and y ≤ R/100. Relabelling minority endpoints costs at most 4y. Applying the global and fixed-census neutral bounds from the [pair argument](TRANSFER_INSTABILITY.md) then gives

    ‖F(P)−S‖ ≤ (5/8)‖P−S‖ + 13y.

Indeed the neutral change costs at most 12y plus (5/8) times the original distance. Here one can sharpen the relabelling step by mapping every endpoint to the resident type while preserving schedules. This map fixes S and cannot increase distance to S. Selective births change the rematched matrix by at most 4d times the difference between minority parent share and y, hence at most 8dy. The bound follows.

With one-step error at most R/5, exit therefore requires minority mass above R/100. Expected weight frozen at first exit never exceeds starting weight W₀. Thus the probability of a minority exit by time T is at most 100W₀/R. A distance exit before then without a minority exit costs O(T/N). The expected weight on paths still inside at T is at most (1−1/(2×10¹⁰))ᵀ W₀. Any surviving minority has weight at least 1/N. Taking T = ⌈√N⌉ makes both the distance error and N times the surviving weight bound vanish in the limit.

Finally choose a fixed deterministic entry time far enough along the trajectory that W₀ at entry is arbitrarily small relative to R. Fixed-time convergence transfers this to the finite process with probability tending to one. This proves the claim. For the two opposite swaps, round a common starting pair table and apply opposite integer multiples of the symmetric swap, using even diagonal counts. The row sums stay identical and rounding errors vanish.

The [detection bounds](TRANSFER_MASKING.md) compare small and large rearrangements in growing populations.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferFixation.lean) checks five scaled inequalities for trapping, margin loss, stopped expectations, geometric decay and exit probability. The [checker](../checks/verify_transfer_fixation.py) verifies 72 rational drift bounds and solves the two-reader absorption equations with and without a fee. Run `python3 -B checks/verify_transfer_fixation.py` at the root and `lake env lean Unification/Signalling/TransferFixation.lean` in lean/mathlib with imports built. Concentration, stopping and the limit are paper arguments. The small margins make the asymptotic estimates unsuitable as experimental sample sizes.

**Thesis.** A population can transmit information about a transient relationship through differential reproduction despite demographic noise. Whether this mechanism matters at biological population sizes remains open.
