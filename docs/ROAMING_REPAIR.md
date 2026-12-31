# What if repair roles keep moving?

A four-member group starts organised with one unused link. After each repair round, choose one site uniformly and apply the [directed local update](NEUTRAL_REPAIR.md). Only the site with the unused incoming link flips. Thus the unused link moves one position with probability 1/4. No one chooses the time or number of handoffs.

Use the [retained-bond model](REPAIR_HANDOFF.md). Each enabled contact attempts repair once per round until successful, at unit cost and independent success probability 1/2. Completed bonds last to turnover. Three bonds suffice. A site draw costs nothing here.

| Rounds | Fixed assignment | Random site updates |
| ---: | ---: | ---: |
| 4 | 1263 | 1104 |
| 6 | 441 | 394 |
| 7 | 311 | 300 |
| 8 | 248 | 261 |
| 16 | 184 | 244 |

Entries are minimum integer packet values to outperform free mixing. More reliable repair can demand a larger packet. The cutoff depends on the encounter law and repair costs.

## Why the result extends beyond one motion rule

For T rounds let q = 2^(−T), s = 1−q. With fixed roles the connection probability and expected attempt cost are s³ and 6s. For any schedule independent of repair outcomes, condition on its four idle counts. A link idle for j rounds fails with probability q times 2^j. Conditional failures are independent. The order of visits drops out because completed bonds persist.

Sort the target idle counts largest first. Start with all T idle rounds on the first link and transfer them one by one from there to reach the other three counts. Before each transfer the donor has at least two more idle rounds than the recipient. Write their failure probabilities as 2a and b, with a > b. After transfer they become a and 2b. If the other two failure probabilities are c and d, the increments are

    ΔC = 2(a−b)
    Δr = (a−b)[c(1−d)+d(1−c)].

The first transfer costs 1−2q in extra mean attempts. Every transfer improves connection. Since c and d lie between q and 1/2, each gain per extra attempt is at least sq. The same bounds on this ratio apply when mixing schedules, by weighting ratios by extra cost. Assume a positive chance that the role actually changes between rounds.

For mean connection r and mean cost C let L = (r−s³)/(C−6s). Using z = 41801/640000 and m = 1−z/2 from the [equilibrium calculation](LOCAL_REPAIR.md), the real packet threshold falls exactly when

    6m L > s²[m−r(1−z)].

* Through six rounds, L ≥ sq and m−r(1−z) ≤ z/2 + 3q. Since q ≥ 1/64, (6m−3)q > z/2. The threshold falls for every such motion rule.
* At seven rounds either sign is possible. The uniform site rule lowers the threshold. A single change after round one raises it.
* From ten rounds onward, every changed schedule has L ≤ 3q/(1−2q), since connection can improve by at most 1−s³. At q ≤ 1/1024 this is below z s²/(12m), so the threshold rises. For eight and nine rounds the exact check below verifies the same strict inequality for all 14 and 17 nonconstant idle profiles up to relabelling.

The comparison uses the threshold at mean cost and mean connection, not a mean of thresholds. In particular it applies to the random site rule at every T ≥ 2. Feedback that moves the idle role in response to observed repair success falls outside the argument.

## Evidence

[Lean](../lean/mathlib/Unification/Signalling/RoamingRepair.lean) checks the two transfer identities, the lower bound per transfer and the cross multiplication for the price comparison. The schedule argument and duration bounds are analytic. The [exact check](../checks/verify_roaming_repair.py) enumerates idle profiles through 16 rounds. It independently computes the random-site result by counting schedules and by evolving the joint distribution of held bonds and the idle link.

    (cd lean/mathlib && lake build Unification.Signalling.RoamingRepair)
    python3 -B checks/verify_roaming_repair.py

For a biological comparison, measure how much work each contact receives, whether completed contacts persist, and whether the next assignment depends on which attempts succeeded. Under the stated assumptions, two schedules with identical per-contact exposure give identical predictions. A reproducible order effect would identify a missing mechanism.
