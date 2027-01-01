# How long does inherited context matter?

A bit can tell a receiver perfectly whether two resources occupy a particular position. Changing which position it marks can delay the advantage of selective memory from two exchanges to eleven. The bit carries exactly the same amount of information about position in both cases.

## What stays fixed?

Keep the [one-entry contest](ECHO_RESET_INVASION.md) at gap crossing probability 13/32. Both readers start with the same joint law. The previous position is uniform over 00, 01, 10 and 11. The starting bit is zero one quarter of the time. Only their association varies. The resident copies the flag with zero for 00. Its competitor resets to zero there and otherwise keeps the phase. Neither can redesign its route or decoder for a new starting law.

A contest lasts H exchanges and scores one uniformly chosen decision. A positive cumulative difference in expected errors (resident minus variant) therefore gives the variant better than even odds. The first decision always ties in expectation.

| Starting relation | First H giving the variant an advantage |
|---|---:|
| Zero exactly at 00 | 2 |
| Zero exactly at 01 or exactly at 10 | 5 |
| Bit independent of position | 5 |
| Zero exactly at 11 | 11 |

For each deterministic row the conditional entropy of the bit given position vanishes. The mutual information is the same binary entropy H₂(1/4). The independent row has zero mutual information. Here an equally informative but differently interpreted record delays the advantage longer than a shuffled one. This comparison concerns the difference between two strategies, not the absolute performance of either.

## How much context must survive?

Keep the 00 association in a fraction r of contests and independently shuffle the bit in the rest. At two exchanges the advantage appears when r exceeds 117702656/314557467 (37.42%). At three it takes 23.47%, at four 8.79%, and at five even a fully shuffled start works. Equality at each exact threshold gives a tie. These are fractions of contests retaining the association, not probabilities of guessing the bit correctly.

## Why eleven covers every association

Write wⱼ for the chance of bit zero conditional on previous position j. The four numbers sum to one by the marginal constraints. Mixing the four deterministic starting laws with these weights recovers the entire joint distribution. Transition and expected cumulative error are linear in that distribution. With positions 01 and 10 interchangeable, their average follows the same two-coordinate recurrence as the other starts.

For example, after two exchanges the sign is the sign of

    1771693299 w₀₀ − 1153258227 (w₀₁ + w₁₀) − 3702472461 w₁₁.

Every vertex has positive cumulative advantage by eleven and stays positive thereafter. Marking 11 still gives a negative total at ten. Thus eleven is the sharp horizon for a guarantee that holds from then on. Other movement rates, inherited controller changes and continued depletion are outside this calculation.

[Lean](../lean/mathlib/Unification/Signalling/EchoContext.lean) checks the scaled recurrence results, rational thresholds and persistence for all rational mixtures. The convex combination argument extends the strict sign to real weights. The [exact checker](../checks/verify_echo_context.py) derives the starting states from the full exchange kernel, checks the reduction through eleven exchanges and verifies the first winning horizons. The earlier invariant box supplies the tail bound.

Run `python3 -B checks/verify_echo_context.py` from the root and `lake build Unification.Signalling.EchoContext` from `lean/mathlib`.

The [relocation comparison](ECHO_RELOCATION.md) generates these associations by moving resources after a write.

**Thesis.** A resource history gives a memory its use through the receiver that acts on it. Preserving a record while changing its relation to the environment can change which rule spreads, even when the initial information content is preserved.
