# Can private gains from exchange support a shared signal?

Two readers choose separately. Sometimes the parcel each obtains is useful only to the other. Their willingness to trade then makes the quality of the other's decision matter. In a finite example this opens a path from an incidental cue to costly reporting. Too much dependence on trade can close that path again.

## Which trades pay?

Each encounter offers two parcels. A parcel fits either its original holder or the neighbour. It delivers one unit to a compatible recipient if the original holder's choice is correct. Both readers can see the types when deciding whether to commit to a swap. They know the rules and expected qualities, but have no advance evidence about this encounter's choices. Parcel types are independent of the observations. The response tables are fixed across types. Each participant pays 0.1 units only on a completed swap.

Trade requires a strict gain for each participant, evaluated against keeping the parcel. All available rules give expected quality above the fee. If both parcels fit their holders, both lose by trading. If just one fits, the other holder still receives an unusable parcel and pays the fee. Only a double mismatch makes trade strictly beneficial for both.

Let m be each holder's mismatch probability and j the chance both mismatch. For own and neighbour success probabilities x and y, expected return before communication costs is

    (1−m)x + j(y−0.1).

Thus own decisions carry weight 1−m and the neighbour's decisions carry weight j. With independent types j = m². A fixed swap probability is no longer needed. The ability to make a binding exchange and the rule for accepting profitable offers are assumptions. If two silent parties must separately invest before any offer is possible, the calculation does not explain how the first investment happens.

## When can a listener recruit a sender?

Use the [previous reader game](READER_CONSULT.md) at half visibility. Write G for the full gain in accuracy from reading either positive flag, L for listening cost and S for expected active reporting cost. The receiver first gains by listening when (1−m)G/2 > L. The sender then gains by making its positive flag visible when jG/2 > S. Once the sender reports, the listener compares (1−m)G with L.

For independent types, the two-step path opens above about 37.83% mismatch and closes at 48.66%. The already active listener still prefers listening to reverting to its own flag up to 74.33%. These thresholds compare the specified moves. The table checks every unilateral alternative at four points.

| Mismatch | Trade frequency | From silence | Stable outcomes |
| ---: | ---: | --- | --- |
| 30% | 9% | Listen to the cue | Cue only |
| 40% | 16% | Active reporting | Active only |
| 60% | 36% | Neither pays | Silence and active reporting |
| 80% | 64% | Neither pays | Silence only |

At 40% mismatch, preventing simultaneous mismatches leaves only passive listening. At 30%, making the mismatches coincide produces active reporting. What matters for the sender is how often it receives the parcel chosen by the other reader.

[Kiers and colleagues](https://pubmed.ncbi.nlm.nih.gov/21836016/) found reciprocal allocation responses in plants and mycorrhizal fungi. Their experiments motivate looking at returns on both sides of an interaction. The parcel types, reporting prices and thresholds here belong to a synthetic model.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderBarter.lean) proves the consent criterion, the payoff decomposition and the necessary budget bound using the previous signalling theorem. The [rational replay](../checks/verify_reader_barter.py) checks the threshold brackets and all 64 sender and receiver table pairs in each of six settings. It divides both weights and both costs by their common positive weight sum to reuse the original search. Strict unilateral improvement is assumed. Population fixation is a separate question.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderBarter)
    python3 -B checks/verify_reader_barter.py
