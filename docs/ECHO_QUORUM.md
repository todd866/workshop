# Can a finite population retain a costly receiver reliably?

Yes over a finite window in the [same sampling model](ECHO_SAMPLING.md). For **any population of at least 200 million**, from any starting mixture, with probability above **99.9%** the two paying single-contact types together reach at least 61% by generation 110 million and stay at or above 60% from that first passage through generation one billion.

The population size and times are sufficient bounds. The calculation gives neither a minimum size nor a biological timescale. The interval ends at generation one billion measured from the start. Persistent mutation permits eventual loss in every finite population.

| Comparison from passive copiers | Probability of at least 60% at generation 110 million |
|---|---:|
| 100 readers, proportional reproduction | Below 12.3% |
| Any size, neutral reproduction | At most 10.42% |
| At least 200 million, proportional reproduction | Above 99.9% |

The small population bound is from the [finite sampling calculation](ECHO_SAMPLING.md). Under neutral inheritance the expected target share is at most 1/16 at every time by the same parity argument, which is independent of population size for the mean. Divide by 0.6 to bound the probability. Size alone cannot explain the large population guarantee.

## Model and first passage

Keep the [32 types](ECHO_CONTACTS.md), expected fitness against the current mixture, and N independent offspring drawn with replacement. Each offspring keeps its type with probability 0.99999 and otherwise flips one uniformly chosen bit. Write K for the number of types 21 and 22 together and P for their common fitness. Until K/N reaches 0.61, mean fitness is at most D = P − 320 million in the earlier score units. This follows from the contact deficit inequality.

Counting only descendants of an already successful reader would fail at K = 0. Instead assign each type i a nonnegative weight vᵢ no greater than λ = 0.000015. Let fᵢ be its minimum fitness over the two endpoint payer frequencies, M the mutation matrix and g(v) = v − v²/2. The [32 checked rows](../lean/mathlib/Unification/Signalling/EchoQuorum.lean) satisfy

    (fᵢ/D) Σⱼ Mᵢⱼ g(vⱼ) ≥ (1 + 1/2000000) vᵢ + δ,     δ = 5 × 10⁻¹⁶.

The weights are a proof device. They do not enter fitness or mutation. The checker starts the two target weights at λ, then assigns smaller weights out to three edits away. Types four edits away have weight zero. Their chance of producing an intermediate still supplies the positive constant δ.

Let V be the sum of weights over the population. Before first passage, for 0 ≤ a ≤ 1, independence of offspring gives

    E[exp(−aV′) | population] ≤ exp(−a[(1 + 1/2000000)V + Nδ]).

Indeed for one offspring use 1−exp(−av) ≥ g(av) ≥ a g(v). Average over mutation and over parent fitness weights, use the row inequality, then raise the one-offspring bound to N using 1−z ≤ exp(−z).

On paths still below 61%, start at the terminal generation with a = 1/4096. Iterate the inequality backwards, dropping paths that hit the threshold and capping the next coefficient at one. Increasing the coefficient by a factor 1 + 1/2000000 at each backwards step doubles it at least every two million steps until capped. This takes at most 24 million steps. Count only the remaining 86 million full contributions of Nδ. Since V ≤ Nλ, the probability of missing the threshold throughout is at most

    exp[N(λ/4096 − 86000000 δ)] < 0.000383.

## Retention after the first crossing

When 0.60 ≤ K/N < 0.61, the [growth estimate](ECHO_CONTACTS.md) gives expected next count at least (125001/125000)K. The binomial exponential moment gives

    E[exp(−λK′)] ≤ exp[−λ(1−λ/2) E[K′]] ≤ exp(−λK),

with both expectations conditional on the current population. At or above 61%, even the minimum fitness ratio times the chance of faithful copying exceeds 0.9993. The first bound then gives at most exp(−0.6095λN) on the next step.

For each possible last visit to 61% or higher, take that next step and stop on returning to 61%, falling below 60%, or reaching the horizon. The expected exponential cannot increase while inside the band. On a fall it is at least exp(−0.60λN). Thus the probability of a fall before returning, charged to one such departure, is at most exp(−0.0095λN). This includes direct jumps below 60%. Sum over at most one billion departure times. The loss bound is below 0.000420. Adding the first-passage bound gives total failure below 0.001.

[Lean](../lean/mathlib/Unification/Signalling/EchoQuorum.lean) checks all 32 integer inequalities, scaling identity, ramp arithmetic and excursion constants. The [exact checker](../checks/verify_echo_quorum.py) reconstructs the table from the payoffs and verifies both probability estimates by lower sums for the positive exponential series. The probabilistic iteration and stopping argument are given here. No population simulation is required.

Run `python3 -B checks/verify_echo_quorum.py` at the root and `lake build Unification.Signalling.EchoQuorum` in `lean/mathlib`.

The [stage-specific bounds](ECHO_BANDS.md) lower the sufficient size to 35 million in the same model.

**Thesis.** A large population can make individually costly intermediate forms available often enough for selection to sustain a shared response. The result depends on the specified contact machinery, persistent mutation, random sampling and fitness law. Real groups may also differ in exchange rates, spatial organisation and resource supply.
