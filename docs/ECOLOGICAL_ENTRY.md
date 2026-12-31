# Can competition for food prepare a population for a new display?

Suppose the same capacity for learning cue combinations helps in two settings. One is finding resources. The other is interpreting a new [courtship convention](CONVENTION_ENTRY.md). Only resource returns affect reproduction here. When can selection in the first setting make a novel preference profitable in the second?

**A flexible minority can cross the required frequency even with no reward for courtship.** When all ecological questions are novel, the extra maintenance cost must be below 740/2253 of average supply, about 32.85%. This number depends on the task, the sharing rule and the particular display. The threshold concerns the spread of an existing heritable capacity. It leaves the first appearance of the capacity open.

## Two settings, one inherited difference

Assume flexible candidates retain the associations between cues and answers and can use them in either task. Others remember how many answers were positive for generalisation and can replay familiar cases. Give both an informative basis of demonstrations in the [affine task](COURTSHIP_TRANSFER.md). On a new context the flexible type scores 1, the count learner 11/16. If a fraction z of ecological contexts are novel and both types answer repeats correctly, baseline accuracy is A = 1 − 5z/16 and the gain is G = 5z/16.

Divide one unit of supply per individual in proportion to long-run accuracy. At flexible share p the mean score is M = A + pG. The flexible type receives (A + G)/M and spends c. The baseline receives A/M. Assume reproduction proportional to net receipts, no mutation and no correlation between flexibility and the two classes of cue accuracy in courtship.

## Crossing and failure

Use odds x = p/(1−p). One generation multiplies x by (A + G − cM)/A. The next odds increase with the current odds for 0 ≤ c ≤ 1. To see this, multiply the next odds by A to get

    (1−c)(A+G)x + cG x/(1+x).

For any target share q between the positive initial share and one, strictly crossing q takes finitely many generations exactly when c(A + qG) < G. If this fails, the target maps to itself or lower and monotonicity prevents overshooting. Otherwise the odds multiplier stays strictly above one by a fixed margin until crossing.

The distinct-demonstration courtship example requires p > 125/148. Substitution gives c < 740z/(2368−115z). A rare learner can gain initially yet never cross this threshold. If z = 1 and c = 0.33, the initial gain at a 1% frequency is positive, but the population cannot reach the required share.

| Novel ecological contexts | Extra cost | First generation above threshold from 1% |
| --- | --- | ---: |
| 25% | 10% | Never |
| 50% | 10% | 83 |
| 100% | 10% | 22 |
| 100% | 30% | 68 |
| 100% | 32% | 107 |
| 100% | 33% | Never |

A population with no flexible individuals stays that way. If an ecological specialist has no ability to transfer learning to courtship, the ecological dynamics alone say nothing about the display. The model makes this shared capacity an assumption.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/EcologicalEntry.lean) proves the general crossing criterion and applies the earlier courtship inequality at full novelty. [Python](../checks/verify_ecological_entry.py) updates shares directly, bounding each generation by outward rounding at two precisions. It checks the no-crossing cases at the boundary. From the repository root with pinned Mathlib dependencies and Python 3.10+ run

```sh
(cd lean/mathlib && lake build Unification.Signalling.EcologicalEntry)
python3 -B checks/verify_ecological_entry.py
```
