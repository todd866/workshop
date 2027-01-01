# Can sharing memory make a rare rule spread?

Sharing the cost of one cue helps, but the gain has a ceiling. With the prices and signal strength in the [repertoire game](READER_REPERTOIRE.md), even free memory changes a founder's fixation probability by less than 22 parts per billion relative to neutrality among a million groups.

## Reproduction in proportion to expected returns

Consider N groups of equal size g. Members are receivers paired with a fixed pool of active senders. Compare fixed OR with the winning two-table reader in each of two regimes of temporal persistence. Both groups have reliable contact. Within each group all receivers see the same previous idle cue and current demand. They can use the cue at no distribution cost. Pay one memory fee F per flexible group. Group reproduction is proportional to the sum of members' expected net parcel returns averaged over all contexts. Each birth replaces a uniformly drawn group. No mutation occurs after the first introduction.

Write R for a fixed reader's expected return including listening, G for the flexible reader's gross improvement and F for the previous memory fee. Group weights are gR and g(R+G)−F. Paying separately would multiply both weights by g relative to singletons and leave selection unchanged. Sharing instead gives a relative improvement (G−F/g)/R, always below G/R.

| Probability demand stays | Members per group | Relative lift over neutral at N = 10⁶, parts per billion | Trillions of groups needed for double the neutral probability |
| ---: | ---: | ---: | ---: |
| 90% | 1 | 6.77 | 117–118 |
| 90% | 10 | 12.96 | 61–62 |
| 90% | Free memory limit | 13.64 | 58–59 |
| 10% | 1 | 14.93 | 53–54 |
| 10% | 10 | 21.11 | 37–38 |
| 10% | Free memory limit | 21.80 | 36–37 |

The comparison holds the number of groups fixed when changing their size. Doubling an already tiny neutral probability still leaves fixation rare. These figures describe the synthetic payoffs and a well-mixed [Moran process](https://pmc.ncbi.nlm.nih.gov/articles/PMC6478818/).

For resident to flexible weight ratio q, the ratio of downward to upward transition probabilities is q at every interior count. The function 1−qⁱ has zero expected change there. Absorption occurs almost surely because the finite chain has a positive-probability path to an endpoint from every interior state. Matching endpoint values gives the one-founder probability (1−q)/(1−qᴺ). Its ratio to neutrality is the reciprocal of the arithmetic mean of the first N powers starting at one. For 0 < q < 1 this increases with N.

## How often does an environment favour the change?

A different question is whether the conditional expected margin is positive in a randomly drawn context. Under a shared cue and demand, everyone switches to XOR together or everyone stays with OR. Only a switch in the high-demand regime pays enough to cover the fee. The probability is 41.23% at 90% persistence and 23.80% at 10% persistence for every finite g. The larger gains in those contexts outweigh the losses elsewhere.

Instead draw 100,000 independent pairs of previous cue and current demand, charging each reader the full fee. The probability that their mean conditional margin is positive exceeds 99.45% and 99.94% respectively. For mean net margin μ and gross second moment M, Chebyshev bounds failure by M/(100000 μ²). The replay bounds M by weighting each squared switch advantage by its event probability. A constant fee changes the mean but leaves the variance unchanged.

This comparison averages over task outcomes within each context. It does not give the chance of winning on 100,000 individual realised decisions. Independent contexts reduce variation without raising expected fitness under the proportional model.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderReuse.lean) checks the payment identities, ceiling, zero-drift identity and arithmetic-average step. Absorption, fixation and the variance argument are on paper. The [replay](../checks/verify_reader_reuse.py) propagates the previous interval bounds, rounds powers outward at 55 decimal places and brackets the doubling thresholds by bisection.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderReuse)
    python3 -B checks/verify_reader_reuse.py
