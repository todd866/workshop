# How many families keep both strategies for 100 generations?

At demand 0.01, 310 families split evenly between contributors and noncontributors suffice for a 95% chance of retaining both strategies under independent replacement. With just one family of either type and 309 of the other, the chance falls below 2.20%. These bounds allow any initial mix of the two inherited classes.

## What is sampled?

Use the [mixed patch model](MIXED_PERSISTENCE.md), including its expected bids, five-family encounters and patch supplies. Evaluate that map at the current four frequencies, then sample N new families independently from its normalised four outputs. Keep N fixed. Types breed true with no immigration or mutation. Only replacement is random here. The encounter averages still sample neighbours with replacement within each class, even for a singleton. There is no requirement to partition a small population into distinct patches.

| Families | Initially half of each type | Initially one of either type |
| ---: | ---: | ---: |
| 100 | 50.15–57.10% | 1.99–2.34% |
| 250 | 90.71–93.62% | 1.92–2.23% |
| 300 | 94.72–96.64% | 1.90–2.20% |
| 310 | 95.28–97.04% | 1.90–2.20% |

Intervals bound the probability that both types remain at generation 100. Loss is irreversible, so this also means both persisted throughout. The bounds are inconclusive at 300. No minimum population is claimed. Equal reproductive weights also fall inside these bounds, so these estimates alone cannot attribute retention to selection for sharing.

## How the unobserved classes enter the bounds

The [integer replay](../checks/verify_finite_survival.py) checks every parental class, type and neighbour count. The largest total offspring bid after resource limitation is less than 1.0015 times the smallest. Each type's mean bid is a weighted average of these totals. Therefore when i families have the focal type, its next sampling probability lies between

    B i / [B i + A(N−i)]   and   A i / [A i + B(N−i)],

where A = 10015 and B = 10000. Both functions increase with i. At each step use the same N uniform draws to sample focal membership in both comparison chains and the actual population. The lower count stays below or equal to the actual count, and the upper count stays above or equal. The actual class composition can change every generation.

For a comparison chain let L(t,i) be the probability of losing the focal type by time t starting at i. At time zero this is one only at i = 0. Each update averages L(t,j) over a binomial count j with the indicated sampling probability. To bound loss from above, use the lower-count chain and round each transition mass and each average upward at scale 10¹⁴. For the lower bound reverse both choices. All summands are nonnegative. The two possible losses are disjoint, so subtract their sum from one to bound survival. This calculation uses no random trials.

## Waiting indefinitely

At least one type has sampling probability at least one half. The chance of drawing only that type is at least 2⁻ᴺ. Thus survival to generation t is at most (1−2⁻ᴺ)ᵗ, which tends to zero for every fixed positive N. This loose bound says little about the time to loss. It explains why indefinite deterministic persistence and eventual finite loss are compatible.

[Lean](../lean/mathlib/Unification/Signalling/FiniteSurvival.lean) verifies the cross-multiplied sampling inequalities, ordering under common draws and geometric iteration. The probabilistic interpretation, induction coupling the chains and rounding argument are on paper. The replay certifies the input bounds and computes the intervals.

    (cd lean/mathlib && lake build Unification.Signalling.FiniteSurvival)
    python3 -B checks/verify_finite_survival.py
