# How much of the population bound came from using one growth rate?

The [previous guarantee](ECHO_QUORUM.md) holds with **35 million readers** and an earlier deadline. From any initial mixture, the two target types reach at least 61% by generation 70 million and stay at or above 60% from that first passage through generation one billion with probability above 99.9%. This holds for every larger population too. The earlier sufficient size was 200 million and the deadline was 110 million.

The model is unchanged. The proof takes advantage of faster growth when the target is rare and a tighter bound on fluctuations when common. Neither size is an estimate of the minimum viable population.

## Where the advantage narrows

Use the same [32 types](ECHO_CONTACTS.md), mutation, proportional reproduction and independent offspring draws. Write N for population size, x for all payers' share and y for the share of types 21 and 22 combined. Their common fitness is P. Let Fᵢ(x) be the fitness of passive type i. Other payers earn at least 3600 million units less than P. While y ≤ r, the gap between P and population mean fitness is therefore at least the minimum over passive types of

    (1−x)(P−Fᵢ(x)) + 3600000000 max(0,x−r).

The first term is quadratic. Check each endpoint and any interior minimum on both sides of r. This gives lower bounds of 2000, 320 and 250 million units for r equal to 0.10, 0.61 and 0.64 respectively. Each bound applies to every mixture below its cutoff.

## Two stages of assembly

**Reaching 10%.** Use the [weighted count](ECHO_QUORUM.md) with every weight multiplied by ten. In the 32 row inequalities replace D by P−2000000000, the multiplier by 1+1/200000 and δ by 5 × 10⁻¹⁵. The maximum weight is 0.00015. Starting the backwards exponential estimate at 1/16384 gives 14 doublings in at most 2.8 million steps. Use a further 65 million steps at full weight. The probability of missing 10% by generation 67.8 million is at most

    exp[N(0.00015/16384 − 65000000 × 5 × 10⁻¹⁵)].

**Reaching 61%.** Start when y first reaches 0.10. If already at 0.61 or above there is nothing to prove. Until then use just the count K = Ny. For a ≤ 0.000008 the binomial moment bound and faithful offspring alone give

    E[exp(−a K′) | current state] ≤ exp[−a(1+1/250000)K].

Indeed (1−a/2)(1−1/100000)P/(P−320000000) ≥ 1+1/250000. Iterate backwards from 0.000008/32, discarding paths already successful. Five doublings suffice to reach 0.000008 in 1.25 million steps. Since the starting count is at least 0.10N and the final count at most N, the failure bound is exp[−0.000008 N (0.10−1/32)]. This stage allows returns below 10%. Together the stages use 69.05 million generations.

## Protecting the first majority

Use t = 0.0000209 and a = 1−t/2. For one offspring let p be its conditional probability of belonging to the target. While 0.60 ≤ y < 0.64 the 250 million gap gives p ≥ 1.0000042 y. Applying log(1−z) ≤ −z−z²/2 with z = p(1−exp(−t)) ≥ pta gives

    log E[exp(−t K′) | current state] ≤ −Ntp(a + pta²/2) ≤ −tK.

The second inequality uses p ≥ 0.60. Keeping the quadratic term matters because the majority itself limits binomial variance.

From first passage at 61%, stop at 64%, below 60%, or the deadline. The probability of falling below 60% first is at most exp(−0.01tN), by the stopped exponential bound. Starting above 64% skips this step. At or above 64%, p ≥ 0.64 × 0.9993 from the global fitness ratio and faithful copying. Therefore the expected next exponential is at most exp(−0.6395tN). As in the earlier excursion argument, each possible departure from 64% contributes at most exp(−0.0395tN) to the chance of loss before returning.

| Failure event | Upper bound at 35 million |
|---|---:|
| Missing 10% | 0.000015815 |
| Missing 61% after reaching 10% | 0.000000005 |
| First fall before reaching 64% | 0.000665482 |
| Later loss, summed over a billion possible departures | 0.000282740 |

The total is below 0.001. All four estimates decrease with N. The table describes the proof's error allowances. It does not estimate observed failure frequencies.

[Lean](../lean/mathlib/Unification/Signalling/EchoBands.lean) checks the 32 rescaled rows, doubling lemma and retention constants. The [exact checker](../checks/verify_echo_bands.py) computes the quadratic minima, checks the growth and mutation bounds and evaluates the failure bounds using rational lower sums for positive exponentials. The probabilistic iteration and stopping argument are on paper.

Run `python3 -B checks/verify_echo_bands.py` at the root and `lake build Unification.Signalling.EchoBands` in `lean/mathlib`.

The [scrambling control](ECHO_COUPLING.md) preserves individual movement rates and changes joint passage.

**Thesis.** The same organisation can enjoy a large advantage while rare and little protection once common. The benefit of sharing the gate also reaches readers who do not fund it. This makes the return from contributing depend on what the population already supplies.
