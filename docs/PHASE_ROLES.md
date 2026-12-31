# Can local phase changes assign repair roles?

A group can leave exactly one of four contacts idle without naming it in advance. The result depends on the signs of the interactions. With another arrangement of the same four signs the same update can leave every contact idle.

## One simultaneous update

Reuse the [attendance ring](ARRIVAL_CYCLE.md) and its inherited offsets. After a capture, draw fresh independent fair binary phases. Each link asks for agreement or opposition according to its offset. Each site flips its phase if both adjacent links are unsatisfied. All sites act simultaneously. Only satisfied links then attempt [local repair](LOCAL_REPAIR.md), stopping at first success or 14 attempts. This rule uses a common update tick. It assumes an association between phase agreement with the link's requirement and access to repair.

The parity of the number of unsatisfied links equals the parity of the offsets. In an odd ring either one or three links initially fail. With one failure no site moves. With three failures the two interior sites flip. Their shared link stays unsatisfied while the other two failures disappear. The remaining idle link is uniform across the four positions.

For an even ring, among eight equally likely initial mismatch patterns, five end with four working links, two with two opposite working links and one with none. In that last case every phase flips and all four mismatches remain. Repeating the update makes the phases alternate forever without changing any role. The assignment always settles after one tick even if the phases do not.

## What is selected?

Both classes enable three links on average, hence pay the same mean repair cost per capture. Their probabilities of remaining connected differ. With s = 1−2^(−14) the success probability of an enabled link, these are

    odd     A = s³
    even    B = (5/8)(4s³−3s⁴).

Use the [one-successor replacement rule](CAPTURE_BOND.md). The fresh phases ensure each contact mask depends on the offsets only through their parity. Uniformity within each class therefore persists from a uniform start. Let p be the odd share and z the even miss probability. The next share is

    p′ = [1 + pA − (1−p)(1−z)B]/2.

Its slope is [A+(1−z)B]/2, between zero and one. The limiting odd share is about 99.956%. This is a prediction for this constructed model with no copying errors. The population starts with both classes. It inherits the offset pattern when connected and regenerates the idle position each round.

The stationary packet threshold is still 184 when phase adjustment is free. To see the lower bound, let a and b be the fractions of all groups connected and odd or connected and even. Then p−1/2 = (a−b)/2 at stationarity. Each connection needs at least three successes, so the [fair trial bound](BOND_BUDGET.md) gives mean cost at least 6(a+b) ≥ 12(p−1/2). The extra capture is z(p−1/2). A gain requires Fz > 12. At 184 the computed assignment allows just 0.00414 units of extra expense per capture. At 200 it can pay half a unit.

## Biological reading

A repeated pattern of roles need not require a permanent identity for each role. An informative control would track which contact sits out across successive events. [Bai et al.](https://pubmed.ncbi.nlm.nih.gov/20133571/) studied cooperative switching in bacterial flagellar motors. The library's [conformational spread model](../lean/mathlib/Unification/CellBio/Motors/ConformationalSpread.lean) treats a different ring. Neither supplies evidence for this repair rule.

[Lean](../lean/mathlib/Unification/Signalling/PhaseRoles.lean) checks the local update, settling of roles, mismatch counts, mean cost identity, slope, stationary example and lower-bound inequalities. The symmetry and convergence arguments are given above. The [exact replay](../checks/verify_phase_roles.py) traverses every offset and phase pattern, then checks the full 16-type stationary distribution using contact masks and donor exchange.

    (cd lean/mathlib && lake build Unification.Signalling.PhaseRoles)
    python3 -B checks/verify_phase_roles.py
