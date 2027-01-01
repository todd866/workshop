# Can small changes cross the copying barrier?

The answer depends on whether population mass can be divided arbitrarily. In a deterministic model a route through low-return intermediates eventually pays. For a million groups over 200 generations, the chance of even reaching a potentially profitable fixed mode is below 7 × 10⁻⁴³ under the same local mutation rule.

## A wider barrier

Use the [fidelity model](TRANSFER_FIDELITY.md) with funding contrast s = 1/7, environmental persistence 3/4, hence ρ = 1/2, and overhead a q = 0.012 q. The contrast after selection obeys

    f(z) = (s+z)/(1+sz) ≤ s+(1−s²)z.

Each transition multiplies f by q and a random sign of mean ρ. Starting balanced, the expected contrast at every generation is bounded above by the fixed point of the affine upper recurrence,

    Z = ρ q s / [1−ρ q(1−s²)].

For 0 < q ≤ 0.30 we have sZ < a q. Jensen's inequality bounds expected log growth by log[(1+sZ)/(1+a q)] < 0. The [same bounded growth limit](TRANSFER_FIDELITY.md) therefore excludes this whole interval for a fixed mode. This does not exclude strategies that change modes in response to the environment.

## Supply of new modes

Start at level zero. Level i has q = 0.009 i, for i from 0 through 111. Each offspring moves one level up or down with probability u = 0.0005 each and otherwise stays put. Blocked steps stay put. These mutations change the copying rule itself. Within a level, copy a switch triple intact with probability q and redraw uniformly otherwise. For balanced classes this transmits the same contrast as the previous rule. Use the parent's q and pay its charge before changing level.

With divisible mass measured relative to an independently resetting lineage, the least reproductive weight is (1−s)/(1+a). The path of 81 upward steps therefore supplies at least [u(1−s)/(1+a)]⁸¹ of the initial mass to q = 0.729. This positive lower bound is about 5.95 × 10⁻²⁷⁴. Follow only descendants that stay at that level. Their effective cost factor is

    (1+0.012 × 0.729)/(1−2u) < 1.01.

The previous positive growth bound at 1% overhead applies because both classes receive positive mass on entry. The descendants on this path alone eventually outgrow the reset reference almost surely. This gives neither a takeover time nor fixation in the mutating population.

## A finite population

Now sample N = 10⁶ groups each generation. Select each parent proportional to its expected funding probability divided by its recruitment cost. This averages over fresh local phases before sampling. One parent's expected offspring count is at most R = (1+s)(1+a)/(1−s), even conditional on the common environment. No independence between different ancestral paths is needed for the following expectation bound.

Let H = 34, the first level above 0.30. Start a vector with N at zero and zero elsewhere. Multiply by R and apply the mutation probabilities each generation, removing mass on first entry into H and accumulating it separately. By induction the surviving vector bounds expected counts of descendants whose ancestry has never reached H. The removed total bounds the probability of any first entry by generation 200. As a check, weighting all level i groups by tⁱ gives a second upper bound N times the sum of [R(1+u(t−1))]ʲ for j from 1 to 200, divided by tᴴ.

| Target | First entry bound | Exponential weight bound |
|---|---:|---:|
| 34, first level outside exclusion | 6.90 × 10⁻⁴³ | 5.92 × 10⁻⁴¹ |
| 81, known positive return | 6.89 × 10⁻¹⁷⁹ | 3.23 × 10⁻¹⁷⁶ |

These are upper bounds under an illustrative step size, rate and horizon. A wider mutation kernel or standing variation can change the calculation.

The [assembly calculation](TRANSFER_ASSEMBLY.md) starts with complementary parts already circulating.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferCrossing.lean) checks the tangent, price exclusion, positive path induction, retention threshold and exponential weight inequalities. [Exact checks](../checks/verify_transfer_crossing.py) evaluate the grid and both finite bounds. The expectation, sampling and long-run comparisons are on paper. Run python3 checks/verify_transfer_crossing.py and, from lean/mathlib, lake build Unification.Signalling.TransferCrossing.

**Thesis.** A mechanism can repay its cost once common enough to exist as a lineage, while the supply of that lineage remains the limiting step. A possible alternative is to bring together components that already circulate separately.
