# Can selection favour variation in an arbitrary display?

A lineage can gain by using both versions of the [same display](DISPLAY_SEQUENCE.md) even when switching lowers its average score. The decisive issue in this example is whether a poor match affects the whole lineage at once.

## What reproduces?

A lineage transmits a probability p of using the first label convention. Each chooser draws independently before each encounter and stays consistent through it. Two consecutive draws differ with probability 2p(1−p). We charge c per change. We compare existing heritable policies and assume many encounters, no cue about the audience and no feedback from rare choosers on the audience.

Keep the earlier one-third share of full readers. Choose opposite extremes of example order for the same partial reader. One polarity is recognised on 56 of 70 samples, the other on 32. The chooser scores in units of 1/26,250 are therefore 37(56 + 2 × 56) = 6,216 and 37(56 + 2 × 32) = 4,440. Write m = 5,328 for their midpoint and d = 888 for their half-difference. The old display scores 5,250.

**New assumption.** Expected offspring are proportional to positive net discrimination scores. A common multiplicative normalisation cancels in relative growth. Adding baseline offspring would change m and the thresholds. The cost unit is a score decrement, with no calibration to heat or metabolism.

## Two kinds of variation

If all lineages meet both audiences equally within each generation, each earns m − 2cp(1−p). Either fixed policy beats every interior policy for c positive.

If the entire population instead shares a single audience bias each generation, compare two generations with opposite biases. Any run with equal counts gives the same ranking regardless of order. The two net scores are m − 2cp(1−p) ± d(2p−1). Offspring compound, so multiply these scores. Subtract the fixed policy's product m² − d² and set x = 4p(1−p). The difference is

    x (d² − mc + c²x/4).

For nonnegative cost this is convex in x. Either a fixed label or equal mixing maximises growth. The derivative at the fixed endpoint and the value at equal mixing can disagree.

| Price per switch | Moving a little away from a fixed label | Equal mixing versus fixed |
| ---: | --- | --- |
| 148 | Gains for every interior policy | Gains 5,476 product units |
| 149 | Loses until x exceeds 21,312/22,201 | Gains 889/4 |
| 150 | Loses for every interior policy | Loses 5,031 |

The exact local boundary is d²/m = 148. Equal mixing wins for c below 2(m − √(m²−d²)) when net scores are positive. At 149 a rare lineage already using equal mixing can spread while nearby changes to the **policy** lose. The distinction concerns the size of the change in behaviour, independent of the initial frequency of the mutant.

## Does this require individual flexibility?

No. If a lineage can assign half its offspring each label afresh every generation at no cost and they keep it for life, it earns m in both environments. It beats costly switching. This differs from two permanently fixed lineages whose proportions change after each round of reproduction. Nor does the model explain how the first randomising mechanism arises. It gives a selection condition for an available policy.

This is a display example of [bet hedging in fluctuating environments](https://pubmed.ncbi.nlm.nih.gov/16123265/). The recognition counts and switch costs are specific to the model.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/PolarityGrowth.lean) verifies the product identity, endpoint bound and three price comparisons in scaled integer arithmetic. [Python](../checks/verify_polarity_growth.py) reconstructs recognition from the contexts, sums all four consecutive label pairs, checks 201 policies at seven costs and replays population odds. The independent draws and reproductive mapping are assumptions.

```sh
(cd lean/mathlib && lake build Unification.Signalling.PolarityGrowth)
python3 -B checks/verify_polarity_growth.py
```
