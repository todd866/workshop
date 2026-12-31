# What can feedback save when a group maintains its contacts?

A group can spend its capture on attempts to keep its four members connected. In this example, observing which attempts succeed lowers the minimum integer packet value from **715 to 184**. The difference comes from trying again where a bond is missing and stopping once three distinct bonds hold.

## The same price and the same comparison

Use the [one-successor model](CAPTURE_BOND.md). Only a group that captures a packet worth F units can attempt repairs. Each attempt on one link costs one unit and succeeds independently with probability 1/2. A successful link lasts until turnover. All links must be renewed at the next turnover. Three distinct successes connect the ring. No borrowing is required for the policies below.

Let r be the conditional probability of connection and C the conditional mean expenditure. The same policy applies to every successful group regardless of its offsets. At equilibrium the fraction p of odd arrangements satisfies

    p = r p + (1−r W(p))/2,    W(p) = p+(1−p)(1−z).

Here z = 41801/640000 is the miss probability of an even group. Free mixing captures m = 1−z/2 on average. Maintenance pays if (F−C)W(p) > Fm. This compares stationary flows. It leaves the initial cost of reaching the stationary population open.

## Feedback

Every finite decision tree of fair attempts satisfies C ≥ 6r. Each connected outcome needs at least three successes and each attempted trial contributes half a success on average. The fixed point gives p−1/2 ≤ r W(p)/2. Substitution in the payment inequality forces Fz > 12, which rules out every integer F ≤ 183.

At F = 184 choose three edges forming a path. Retry the first until it holds, then the second and then the third. Stop as soon as all three hold or after 23 total attempts. Connection fails only if 23 coin tosses contain fewer than three successes. This gives r = 8388331/8388608 and C = 12582761/2097152, just under six. Substitution proves positive net gain. Thus 184 is attainable.

## Fixed allocation

Choose all four attempt counts before observing any outcomes and spend the entire allocation. A link receiving k attempts fails with probability 2^(−k). If two links have failure probabilities x and y, moving an attempt from the better supplied link to the other changes connectivity by

    [a(1−b)+b(1−a)](x/2−y),

where a and b are the success probabilities of the remaining links. Equalising counts cannot hurt when x ≥ 2y. Exhaustive enumeration also checks the price directly. At F ≤ 715 spending 24 units already exceeds the possible benefit even with perfect coverage, since 715(1−m) < 24. Among all 1,122 positive allocations up to 23 attempts modulo permutation, the lowest break-even packet value is about 714.918, with five attempts per link.

## What if sensing costs something?

At F = 184 the 23-attempt policy tolerates less than 0.000516 extra units per attempt. At F = 400 it still pays if each observation costs as much as the attempt itself, while no fixed allocation pays. The model charges for attempts and tests specified observation prices. It does not derive a physical cost of measurement, controller construction or memory. These ratios are model results, not biological constants.

**Biological interpretation.** Two groups could spend very different amounts to achieve comparable continuity through turnover. To distinguish the strategies, track whether material keeps flowing to contacts that have already formed and whether repair stops once the group is connected.

[Lean](../lean/mathlib/Unification/Signalling/BondBudget.lean) proves the decision-tree bound, the necessary price inequality, the 184-unit witness and the transfer identity. The [exact replay](../checks/verify_bond_budget.py) checks the stopping process, observation charges and fixed allocations.

    (cd lean/mathlib && lake build Unification.Signalling.BondBudget)
    python3 -B checks/verify_bond_budget.py
