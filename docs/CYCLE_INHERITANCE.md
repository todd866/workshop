# Can resource capture select a hidden four-way pattern?

Give each group one packet per opportunity. If anyone attends, the group collects it. Extra attendees add nothing. Groups leave descendants in proportion to mean collection. They copy their four comparison links, sometimes reversing a randomly chosen link.

Starting with all 16 link arrangements equally represented, this rule can change which kind of visitor earns more, even as every distribution of three or fewer attendance indicators stays fixed. The copying rule never tests the four-way pattern.

## From attendance to inheritance

Use the [local comparison ring](ARRIVAL_CYCLE.md) with retention h = 3/10. Assume many independent opportunities per group and deterministic reproduction proportional to the expected harvest. The odd arrangements always have someone present. An even arrangement misses a fraction z = 41801/640000 of packets. The profile of every triple is the same for all arrangements. Paying one unit per attendee instead would give equal expected returns and leave the uniform mixture unchanged.

Let p be the fraction of odd arrangements. With probability q a copy reverses one uniformly chosen link and otherwise it copies all four faithfully. Assume 0 ≤ q ≤ 1/2. Reversing any single link changes parity. Dividing the number of odd descendants by the total gives

    W(p) = p + (1−p)(1−z)
    N(p) = p(1−q) + (1−p)(1−z)q
    p′ = N(p)/W(p).

At faithful copying the excess N(p)−pW(p) is zp(1−p). A scarce packet selects coverage even though it pays nothing extra for coordinating. No particular one of the eight odd arrangements is favoured over its peers.

## When a visitor benefits

A rare visitor samples groups uniformly, with negligible effect on their reproduction. Use the [two command comparison](WINDOW_ACTION.md) for operating returns. The timing reader first beats the optimal one-bit visitor when p exceeds a = 255311417/447563307, about 57.04%. The timing reader's own return stays constant.

Starting at p = 1/2, the share eventually exceeds a and stays above it exactly when

    q < za(1−a) / ((2−z)a−(1−z)) ≈ 0.09472787.

This is a per-copy probability of a single reversed link. It is not an error rate for each link.

| Copy error | First generation with higher timing return |
| --- | ---: |
| 0 | 5 |
| 0.05 | 6 |
| 0.0001 below the threshold | 31 |
| At the threshold or above, through 0.5 | Never |

To see why, let D(p) = N(p)−pW(p). For 1/2 ≤ p ≤ a, D(p)−D(a) = (a−p)[z(p+a−1)+q(2−z)] ≥ 0. When D(a) is positive, each step below the cut gains at least D(a) since 0 < W(p) ≤ 1. Take any integer n with 1/2+nD(a) > a. The share must have crossed by then. The update preserves order because N(p)W(a)−N(a)W(p) = (p−a)(1−2q)(1−z). Thus the upper side persists if D(a)>0, and the lower side persists if D(a)≤0.

**Biological interpretation.** When a resource is lost if every member misses it, attendance records for individuals or triples can miss a change in group performance. Counting completely missed opportunities distinguishes the populations. The model assumes group inheritance, a fixed ring and pooled resources. It selects among existing arrangements. The calculation does not show that the visitor spreads or that the group builds its own links.

[Lean](../lean/mathlib/Unification/Signalling/CycleInheritance.lean) checks the harvest values, visitor comparison, drift threshold and finite crossing result for nonnegative trajectories satisfying the update. The [exact replay](../checks/verify_cycle_inheritance.py) propagates all 16 types by packet capture and single-link copying, compares the projected share at each generation and checks the linear payment control. The table's finite first crossings come from the replay.

    (cd lean/mathlib && lake build Unification.Signalling.CycleInheritance)
    python3 -B checks/verify_cycle_inheritance.py
