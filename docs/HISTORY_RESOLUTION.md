# Can opposite selection pressures leave nearly indistinguishable population histories?

Yes. At zero resource pressure, the original failure law allows only noncontributors to invade from rarity. The adjusted law allows only contributors to invade. Yet with 310 families followed for 100 generations, even a reader given every offspring's strategy and inherited class has **less than 51.5% accuracy** at telling the laws apart under equal prior odds.

The two [four-delivery laws](ROUTE_DIVERSITY.md) agree on every proper subset of the potential delivery outcomes. They differ in the probability of all four failing. The conclusion here concerns a different record, the descendants produced by the [finite replacement model](FINITE_SURVIVAL.md). Give both alternatives the same known initial state and the same demand k. Observe each sampled offspring in order. The record omits actual deliveries, parent identities and supply levels. Encounters enter through expected bids.

| Demand k | Who can invade under the original law? | Under the adjusted law? |
| ---: | --- | --- |
| 0 | Noncontributors only | Contributors only |
| 0.01 | Noncontributors only | Both |
| 0.1 | Noncontributors only | Noncontributors only |

The table compares growth at rarity in the deterministic model. The accuracy bound holds in all three rows. Even **6,336,000 offspring draws** are insufficient for 75% accuracy. For comparison, a separate experiment observing whether at least one copy arrived on each independent transfer reaches 75% in [3,699,136 transfers](ROUTE_DIVERSITY.md#how-much-observation-would-distinguish-the-two-laws). Transfers and offspring draws have different costs. The comparison does not rank their energy efficiency.

## A bound uniform over the current population

Use the adjusted law as reference. Condition on the same past record under each hypothesis. The family counts determine the mixture weights for parental strategy, class and number of contributing neighbours. Those weights agree at a common history, even though that history has different probabilities under the two laws.

For each such component let p and q be the two positive offspring bids by child class under the adjusted and original laws respectively. Write P and Q for their sums. The [exact calculation](../checks/verify_history_resolution.py) checks all 20 components per demand. With m the smallest Q/P and d = 0.0000001085, every component satisfies

    Σᵢ (qᵢ−pᵢ)²/pᵢ < d m² P.

Temporarily keep the component label. Average using the common mixture weights multiplied by the reference bids and normalised to sum to one. Under this distribution r = qᵢ/pᵢ has mean M at least m, and E[(r−1)²] < d m². The normalised likelihood ratio is r/M. Its variance is at most E[(r−1)²]/M² < d. Hiding the component label replaces the likelihood ratio by its conditional mean given the sampled type and class. Taking a conditional mean cannot increase the second moment. Components absent from the current population have zero weight under both laws.

## From one draw to the whole history

Within a generation draws are independent given the previous generation. Across generations apply the bound afresh at each shared history. If L is the likelihood ratio of the record so far, extending it by one draw multiplies its conditional second moment contribution by at most 1+d. After n draws E[L²] ≤ (1+d)ⁿ. For a block of b draws with bd < 1, (1+d)ᵇ ≤ 1/(1−bd). The replay uses one block of 31,000 or 64 blocks of 99,000.

For any binary decision let p be its probability of choosing the original law under the reference and p+x its probability under the original law. Conditioning L on this decision gives x² ≤ (E[L²]−1)p(1−p), including constant decisions by continuity or direct inspection. Hence equal-prior accuracy is at most 1/2 + √(E[L²]−1)/4. Randomising the decision independently cannot improve the bound.

[Lean](../lean/mathlib/Unification/Signalling/HistoryResolution.lean) checks the centring and square inequalities, conditional contribution bound, iteration, geometric block step and binary decision inequality. The probability argument linking them is on paper. The replay checks invasion signs and the numerical bounds by exact arithmetic. Neither the accuracy ceilings nor the number of families are empirical estimates.

    (cd lean/mathlib && lake build Unification.Signalling.HistoryResolution)
    python3 -B checks/verify_history_resolution.py
