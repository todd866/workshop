# Can a population keep a reader that others can exploit?

Yes in the [finite three-use game](ECHO_LINEAGE.md), once established. Start with all readers of type 53. They pay for a gate and reset when X and Z disagree. Use at least 40 billion individuals and one random single edit per 100,000 offspring on average.

| Parent choice | Bound |
|---|---|
| Proportional to expected earnings | With probability above 99.9%, type 53 stays above 50.9% throughout one billion generations. |
| Uniform | At generation 900,000 the probability of even half the population being type 53 is below 0.1%. |

Both populations inherit the same starting rule. The difference comes from who contributes offspring. These are sufficient bounds for this model. They give neither a biological timescale nor the chance that one carrier establishes the rule. With continued mutation a finite population can eventually lose it.

## Why a single fitness comparison fails

Type 21 reads the same relationship without paying. Its earnings rise as more neighbours fund the gate. Two other competitors earn only about 195 million units less than the payer, while the expected loss from counting every edit of a payer as a permanent departure is over 527 million units. Tracking where those edits actually go resolves this difficulty.

## Bounding all 63 competitors

Write y for the fraction of type 53, zᵢ for each frequency divided by y, and vᵢ for the [table](../lean/mathlib/Unification/Signalling/EchoShelter.lean) divided by 10⁸. Thus z₅₃ = v₅₃ = 1. Until any competitor crosses its limit zᵢ ≥ vᵢ, y ≥ 1/Σvᵢ > 0.509. The following estimates apply **before** that first crossing.

Use fitness units scaled by 16 as in [EchoEntry](ECHO_ENTRY.md). Let P be type 53 fitness, H the global maximum, m mean fitness and q = 599994/600000 the probability of faithful copying. Each fitness lies between 2499H/2500 and H. For a given competitor abbreviate vᵢ to v and zᵢ to z. Put s = 0.95v and I = H Σⱼ~ᵢ vⱼ / 600000 over single edits.

For each competitor use its largest endpoint fitness F except for type 21. For 21 take B = Σⱼ≥₃₂ vⱼ and evaluate its fitness at payer fraction B/(B+s). Indeed the actual fraction is at most B/(B+z). For z ≥ s this gives an upper bound F. For z ≤ s the product z times actual fitness is at most sF, since both z and zB/(B+z) increase. The checked rows give F ≤ P and

    qs(P−F) − (v−s)(H−qP) − I ≥ 80,000,000.

## From expected earnings to lifetime

Let D = y(z−v). For one offspring let W equal 1 for this competitor, −v for type 53 and zero otherwise. Next generation's D is the mean of N independent copies conditional on the current state.

* For z ≥ s, subtract D from E[W]. After multiplying by m/y the result is at most I − qz(P−F) + (v−z)(m−qP), hence at most −80,000,000.
* For z ≤ s, E[W] ≤ y(qsF+I−qvP)/m ≤ −0.049vy by the same row and qP/H ≥ 0.98.

The [checker](../checks/verify_echo_shelter.py) bounds E[W²] by 1.6vy. It adds the upper probability of this competitor and v² times the upper probability of type 53, allowing incoming edits to both. Set λ = 1/(20,000,000v). Since v ≥ 0.0004, |λW| ≤ 1. Apply exp(t) ≤ 1+t+t² on that interval and 1+t ≤ exp(t). The conditional expectation of exp(λN D_next) is at most

    exp(λN (E[W] + 1.6λvy)).

In the outer band z ≥ s this is at most exp(λND) since 1.6H/20,000,000 < 80,000,000. In the interior it is at most exp(−48) using y > 1/2 and N ≥ 40 billion.

For each competitor, start at any interior visit. The next step supplies the exp(−48) bound. Stop on return to the interior, any competitor crossing, or the deadline. Iterating the outer bound until this bounded stop shows that the chance this competitor crosses first during that excursion is at most exp(−48), since its exponential then reaches at least one. Every first crossing has a last interior visit, including generation zero. Summing over 63 competitors and a billion starting times gives at most 63 × 10⁹ / 2⁴⁸ < 0.001. The argument also works from any mixture inside every inner limit.

## Neutral control

Choose any two bits. Score each +1 for agreement with 53 and −1 otherwise. Track their two population means and the mean of their product. Under uniform parent choice each conditional mean is its preceding value times 1−k/300000, with k = 1 for a single bit and 2 for their product. Each conditional variance is at most 1/N. Total variance therefore stays below 300000/N from a fixed start by summing a geometric series. At generation 900,000 each expectation is at most exp(−3) < 1/8. The fraction matching both bits equals one quarter of one plus the three means. If at least half are type 53, one mean must reach 1/3, more than 1/5 above expectation. Chebyshev and a union bound give 3 × 25 × 300000/N ≤ 0.0005625.

Run `python3 -B checks/verify_echo_shelter.py` from the root and `lake build Unification.Signalling.EchoShelter` from `lean/mathlib`. Lean checks the fitness and drift rows, share bound and numerical margins. Python verifies the rows and second moments by rational arithmetic. The probabilistic argument remains on paper.

The [first majority bound](ECHO_ESTABLISHMENT.md) follows rare founders to 55%.

**Thesis.** An arrangement that changes which encounters receive a response can sustain its own readers through the resources they recover. Separate evidence is needed for how those readers first become common.
