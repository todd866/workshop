# Does a shared receiver still spread when resource movements are scrambled?

Each resource moves with probability 5/16 throughout this comparison. What changes is how often **the two resources move together** in response to payment. In a population of at least 35 million, this changes the prospects of the two readers who monitor one unit, reset on stillness and pay for the gate.

* Under the [original law](ECHO_BANDS.md), with probability above 99.9% these readers reach 61% by generation 70 million and stay at or above 60% from then through generation one billion.
* Retain the original law in at most 51% of encounters and make the movements independent in the rest. Even starting entirely with those readers, the probability of staying at or above 60% for six million consecutive updates is below 0.01%.

Compare the same window, generations 70 to 76 million, from any initial mixture. The original guarantee covers that interval. The second bound applies conditional on any state at its start. This is a bound on uninterrupted retention. It allows recovery, replacement by other paying types and continued sensing.

## A control that preserves individual movement rates

Keep the [five edits](ECHO_CONTACTS.md), all fees, expected fitness and independent offspring sampling. With probability r use the original relocation law for the pair. Otherwise each unit moves independently with probability 5/16 regardless of payment. The independent mask probabilities are (121,55,55,25)/256. They also result from mixing the original narrow and wide laws with wide weight 5/16. This intervention scales the difference in joint passage between funded and unfunded gates by r. Payment still costs the full fee. The control changes the efficacy of funding while preserving each resource's marginal passage.

Let x be all payers' fraction. The effective wide weights for a payer and a nonpayer are respectively r+(1−r)5/16 and rx+(1−r)5/16. The [one-contact reader](ECHO_TARIFF.md) gains s = 8869514175/2 score units per unit increase in wide weight. Its return from paying instead of keeping the same wiring without payment is

    s r (1−x) − 900000000.

At r = 0.51 and x = 0.60 this is still positive, about 4.69 million units. With complete scrambling, sensing still beats every fixed table in the menu for nonpayers, but payment buys nothing. The comparison leaves open the intermediate regime 0.51 < r < 1. It does not identify a critical point.

## Why a small positive advantage can fail

Write y for the share of the two paying targets, u for their nonpaying counterparts and z = u/(y+u). While y ≥ 0.6, x ≥ 0.6 and z ≤ 0.4. Write B and A for their respective fitnesses, F for the global maximum fitness and μ = 1/100000. Every fitness is at least 0.999F and F exceeds 17 trillion units.

Let p be the probability a new offspring belongs to the passive pair conditional on belonging to either pair. To bound p−z, use unnormalised reproductive masses. The denominator is their combined mass after mutation, at most F.

* Faithful reproduction contributes (1−μ)yu(A−B)/(y+u) to the numerator. Since yu/(y+u) ≤ 1/4 and B−A ≤ 4.7 million, this term is at least −70 × 10⁻⁹ F.
* Each payer target has one edit to its nonpaying counterpart. Each counterpart has one edit back. Other types have at most two edits into the paying targets. Ignoring other mutations into the passive pair gives a numerator contribution at least

      (μ/5) F [0.999(1−z)y − z(u+2(1−y−u))].

  Replacing 0.999 by one gives the bracket y+u−2z, at least 0.2 because y ≥ 0.6 and z ≤ 0.4. Restoring the factor costs at most 0.001. The mutation term therefore contributes at least 398 × 10⁻⁹ F.

Together these give p ≥ z + 320 × 10⁻⁹. The comparison tracks passive copies relative to the paying readers. The gain is conditional on the current majority.

## From one update to a retention bound

Let m be the number of offspring in either pair. Conditional on m, the passive count is binomial with parameters m and p. Discard paths with m < 0.6N since they have already lost the majority. Set t = 4 × 10⁻⁷. The expected value of exp(−tNz′) conditional on each remaining m is at most

    exp[−tN (z+320 × 10⁻⁹) (1−tN/(2m))] ≤ exp[−tN (z+180 × 10⁻⁹)].

Use the binomial generating function, monotonicity in p and 1−exp(−a) ≥ a−a²/2. Discarding additional paths that lose the majority only lowers the unnormalised expectation. Iterate for T updates. On surviving paths z ≤ 0.4, so the probability of uninterrupted retention is at most

    exp[−tN (180 × 10⁻⁹ T − 0.4)].

At T = 6 million and N = 35 million this is below 0.000074.

[Lean](../lean/mathlib/Unification/Signalling/EchoCoupling.lean) checks movement, payoff, ratio and mutation identities and the rounded drift and correction arithmetic. The [exact checker](../checks/verify_echo_coupling.py) checks the mask mixture, fitness range, mutation neighbours, sensing control and numerical bound. Conditional sampling and the probability argument are on this page.

Run `python3 -B checks/verify_echo_coupling.py` at the root and `lake build Unification.Signalling.EchoCoupling` in `lean/mathlib`.

The [three-way gate](ECHO_THREEWAY.md) keeps all raw movement pairs fixed.

**Thesis.** Reading a resource and maintaining an arrangement that changes its joint movement with another resource can have different economic foundations. This example isolates a pairwise relationship. It does not establish a requirement for higher-order correlations in living systems.
