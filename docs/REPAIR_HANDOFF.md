# When does rotating a repair role pay?

In a four-member ring, passing an assignment to a fresh contact can help a group survive a short repair window. When time is plentiful the same handoff improves reliability but wastes resources relative to leaving the roles alone.

## A single change of assignment

Start with one unused edge as in [mobile repair roles](NEUTRAL_REPAIR.md). Condition on one change of the unused edge after k of T rounds, independent of repair outcomes. Each active contact tries once per round until its first success. Attempts are independent, cost one unit and succeed with probability one half. The two contacts that stay active retain their progress. Compare retaining the outgoing bond until turnover, losing it at handoff, and keeping the original assignment throughout. A group needs three bonds at turnover. No extra fee is charged for switching.

Write a = 1−2^(−k), b = 1−2^(−(T−k)), s = 1−2^(−T) and p = ab. A fixed assignment connects with probability s³ at mean cost 6s. Each attempted contact contributes twice its success probability to mean cost, by the [local stopping calculation](LOCAL_REPAIR.md).

With retention, either both continuing contacts succeed and at least one short contact succeeds, or exactly one continuing contact and both short contacts succeed. Thus

    connection r = s³ + 2s(1−s)p
    mean cost C = 6s + 2p.

Losing the outgoing bond gives s²b at the same cost C. It always does worse than keeping the original assignment for 0 < k < T. These comparisons concern physical bonds in the model. A role change alone need not remove a bond.

## A switch in the value of switching

Use the [existing equilibrium comparison](LOCAL_REPAIR.md) with z = 41801/640000 and m = 1−z/2. For connection probability r and mean cost C the packet value must strictly exceed 4C[m−r(1−z)]/(rz²) to beat free mixing. The table gives the smallest integer packet value for each policy.

| Rounds | Handoff after | Fixed | Retain | Lose |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 2 | 1263 | 965 | 3373 |
| 16 | 8 | 184 | 245 | 274 |

For any interior handoff, subtract the fixed threshold from the retention threshold and divide by 8p/(rz²). The sign is the sign of

    D = m − (1−z)r − 6m(1−s)/s.

Let q = 1−s. Since s³ ≤ r ≤ 1, we have

    z/2 − 6q/s ≤ D ≤ z/2 + (3−6m)q.

* Through six rounds, q ≥ 1/64 and the upper bound is negative. Retention lowers the threshold.
* From eight rounds onward, q/s ≤ 1/255 and the lower bound is positive. Fixed roles win.
* At seven rounds the fixed threshold is 310.852 to three decimal places. Switching after one, two or three rounds gives 312.315, 308.319 or 305.885 respectively. The other splits follow by symmetry.

The sign comparison uses real thresholds before rounding. These are model prices, conditional on one scheduled handoff. A continuously moving assignment, bond decay, or a fee for keeping an inactive bond could change the result.

## Evidence and interpretation

[Lean](../lean/mathlib/Unification/Signalling/RepairHandoff.lean) checks the probability and cost identities and both rows of integer threshold brackets. The all-duration sign bounds are an analytic argument. The [exact replay](../checks/verify_repair_handoff.py) evolves a distribution over sets of held bonds for every interior split of 2 through 24 rounds.

    (cd lean/mathlib && lake build Unification.Signalling.RepairHandoff)
    python3 -B checks/verify_repair_handoff.py

For a biological comparison, track the fate of contacts after their formation stops receiving resources. A group may retain its physical organisation through turnover of the roles maintaining it. A readout of connection alone misses the price of that reliability.
