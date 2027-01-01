# Can neighbours protect exchange without recognising contributors?

In this model a contributor gives its surplus to its neighbour without checking whether the neighbour contributes. Sharing can spread if siblings stay together **and** their repair outcomes differ often enough. Identical outcomes remove the benefit even when families never separate.

## Replace restricted access with local exchange

Keep the [sharing contest](SHARING_ENTRY.md), including reproductive gain 1/8000, but place offspring in adjacent pairs. A founding event produces two copies of one inherited strategy and offset class. Count births in pairs at half the former expected offspring number, preserving the mean number of individuals. Each generation starts with these new families. This assumes local clonal reproduction and common competition across families.

Each sibling moves with probability d. With probability j both move and stay together. If exactly one moves, both siblings enter a randomly rematched pool within their parity class. Movement is independent of strategy, parity and repair. The large-population limit gives separation probability e = 2(d−j). The model specifies the joint movement law. It does not derive physical adhesion.

For contributor fraction p in that class, a contributor meets a contributor with probability 1−e+ep. A noncontributor meets a contributor with probability ep. These are exactly the earlier receipt fractions. With independent repair histories, the previous access parameter is therefore determined by pair separation. A rare contributor has a partner by descent. No site checks ancestry or the partner's behaviour.

## When does common experience defeat sharing?

With probability s an intact pair experiences the same capture and repair history, including communication costs. Otherwise the two histories are independent. Rematched partners have independent histories. Each individual keeps the same marginal distribution.

Take one entry of each [offspring matrix](INDIVIDUAL_ENTRY.md). Write S for the individual entry, P for the pooled entry and T for the part of P financed by contributed resources. A contributor with an intact sibling receives the sibling's surplus. Independent outcomes give entry P, while identical outcomes return exactly what the contributor gave, giving S. Across all encounters,

    contributor      (1−e)[sS+(1−s)P] + e[P−T+pT]
    noncontributor   S + epT
    difference       (1−e)(1−s)(P−S) − e[S−(P−T)].

The last bracket is the individual's own resource contribution to that entry and is positive for all four entries in this example. With identical sibling histories and any separation, noncontributors therefore have larger entries at every common population composition. With no separation and identical histories there is an exact tie.

## Same movement rate, opposite outcomes

Hold individual movement at 50% and use the original four-slot failure law. Compare rare invasion in both directions using the earlier growth test.

| Probability siblings separate | Shared-history probability | Which rare type can invade? |
| ---: | ---: | --- |
| 0 | 0 | Contributor |
| 0 | 1 | Neither, equal growth |
| 0.0000002 | 0 | Contributor |
| 0.0000002 | 1/2 | Noncontributor |
| 1/2 (independent movement) | 0 | Noncontributor |

The very small separation allowance is a limitation. Local pairing by itself does not explain why siblings would stay together so reliably. At separation 0.00000035 and independent histories the [four-way change](ROUTE_DIVERSITY.md) still reverses invasion. The calculation concerns growth from rarity in a large population, not extinction probabilities for a single family.

## Verification and use

[Lean](../lean/mathlib/Unification/Signalling/SiblingDispersal.lean) checks the movement probabilities, the difference identity and its strict sign under identical histories given a positive private resource contribution. The [exact replay](../checks/verify_sibling_dispersal.py) enumerates movement outcomes and compares growth in 24 cases, including both failure laws. It also verifies that each tested individual movement probability remains one half.

    (cd lean/mathlib && lake build Unification.Signalling.SiblingDispersal)
    python3 -B checks/verify_sharing_entry.py
    python3 -B checks/verify_sibling_dispersal.py

For a biological comparison, track sibling separation and shared failures separately. A family can travel far together while its members still encounter different local disturbances. The model predicts that measuring movement alone will miss the conditions under which exchange helps.
