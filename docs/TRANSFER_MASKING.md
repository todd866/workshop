# How many rearranged pairs can a population register?

In the [finite model](TRANSFER_FIXATION.md) there is a square-root scale for detecting the earlier partner swap. Suppose a positive fraction of N readers are contributors and a positive fraction belong to unchanged early–late nonpayer pairs. Keep the replacement probability fixed at 0.001 or 0.01.

* If the number of swaps divided by √N tends to zero, even the entire future sequence of pair tables becomes uninformative about which arrangement was used. The difference in fixation probabilities also tends to zero.
* If that ratio tends to infinity, the next contributor census alone distinguishes the two arrangements with error tending to zero.

Detection in the second case does not imply fixation. The earlier fixation argument requires a fixed nonzero fraction of rearranged pairs about the mixed equilibrium. Here observations start **after** the first update. Individual identities, the initial contacts and the within-block paths are hidden.

## One batch changes eleven pairs

Write E, M and L for early, middle and late schedules. All 22 readers in a batch are nonpayers. Compare these arrangements of seven E, eight M and seven L readers.

| Arrangement | Pairs | Expected whole units |
|---|---|---:|
| A | 2 EE, 3 EM, 5 ML, 1 LL | 645/16 |
| B | 7 EL, 4 MM | 651/16 |

This is the integer form of the [pair perturbation](TRANSFER_INSTABILITY.md). Expected middle and late counts after recharge agree at 339/64 and 79/32. Arrangement B earns 3/8 more per batch. Let b count batches and U count unchanged EL nonpayer pairs outside them.

## Why later observations can lose the distinction

The total variation distance between the future laws is at most

    min(1, (3b/8 + 3√(22b)) √(10/(U+1))).

For one batch and 10,000 unchanged EL pairs the bound is below 0.46. With equal prior odds the best classification probability is therefore below 73%. This is a ceiling.

Couple deaths of the same changed individuals across arrangements. No changed pair retains contact. The relevant differences before parent sampling are the numbers of loose middle and late survivors and total whole units earned. Early count follows from total survivors. Each coordinate is a sum of independent pair contributions of range at most two within each arrangement. Each variance is at most 11b. Conditional on deaths the earnings and schedule paths can be coupled across arrangements in many ways. For the variance bound use independent paths across arrangements and shared individual death flags. The two survivor counts for a given schedule have nonnegative covariance because their conditional means are increasing linear functions of the same independent survival indicators. Thus each difference has variance at most 22b. The sum of expected absolute shifts is at most 3b/8 + 3√(22b).

Each unchanged EL pair can absorb a unit shift in any coordinate. Given both survive, the row probabilities on (middle count, late count, whole units) are

    (0,0,4) 28/64     (1,0,4) 15/64     (0,1,4) 9/64
    (0,1,3)  9/64     (2,0,3)  3/64.

Split off three disjoint fair choices, each using 4/64 at each end. Use 004 versus 104, 004 versus 014 and 013 versus 014. Each choice varies one coordinate. Including survival, each category has probability p = (1−d)²/8 > 1/10. Reveal categories and all residual outcomes while leaving the fair coins hidden. Conditional on the categories, the three remaining counts are independent fair binomials up to fixed offsets.

For n fair coins the total variation cost of a unit translation is the largest point mass by unimodality. It is at most 1/√(n+1). For even n the central probability changes by (n+1)/(n+2) on adding two trials, and the intervening odd value equals the following even value. For category count J with binomial law (U,p),

    E[1/(J+1)] = (1−(1−p)^(U+1))/((U+1)p).

Cauchy–Schwarz and repeated unit translations give the displayed bound since categories are independent of the changed batches. When the three totals agree, the retained pairs, loose counts, vacancies and parent type probabilities can all agree. One common random update then gives the same next table and a common future. No later event can have a larger probability gap.

## Why larger changes become readable

Let x be the initial contributor fraction, A their total reward and T the population reward. Conditional on receipts the next census fraction Y averages independent Bernoulli variables, with mean (1−d)x+d A/T and variance at most 1/(4N). Compare Y with the deterministic centre (1−d)x+d E[A]/E[T]. Write r = E[A]/E[T]. The sum A−rT has mean zero and variance at most 2N because each pair contribution lies between −4r and 4(1−r). Since T ≥ N, the mean square deviation from the centre is at most (1/4+2d²)/N ≤ 1/N.

The two centres differ by at least 3dxb/(32N). Indeed the contributor reward distribution is unchanged, E[A] ≥ xN, total expected receipts differ by 3b/8 and each is at most 2N. Thresholding midway therefore has error at most 4 divided by N times the squared centre separation. This tends to zero when b/√N diverges. The constants are conservative, especially at slow replacement.

The [escape argument](TRANSFER_ESCAPE.md) locates the scale for reliable opposite fixation near the mixed equilibrium.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferMasking.lean) checks count identities, the row split, the central-mass induction inequality and arithmetic for census separation and variance. The [checker](../checks/verify_transfer_masking.py) generates the two arrangements from the original swap, enumerates path moments and checks 129 binomial cases. Coupling, concentration and asymptotic arguments are on paper. Run `python3 -B checks/verify_transfer_masking.py` at the root and `lake env lean Unification/Signalling/TransferMasking.lean` in lean/mathlib with imports built.

**Thesis.** Even when relationships determine the deterministic outcome, a population can lose a small relational distinction during the first round of exchange. A larger change may be readable long before its evolutionary consequences are settled.
