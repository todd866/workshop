# Does a group need a central controller to stop repairs?

Each contact can stop after its own first success. If exactly three of four contacts are assigned to work, this local policy reaches the same minimum integer packet value as [coordinated feedback](BOND_BUDGET.md). If all four act independently with identical probabilities, the smallest value rises from 184 to 245.

## What one shared decision buys

Compare two ways to start repair after a capture. In both, an enabled contact makes at most 16 independent fair attempts and stops at its first success. Each attempt costs one unit.

* Choose one contact uniformly to sit out. The other three form a path.
* Let every contact independently sit out with probability one quarter.

Each individual contact has exactly the same distribution of work and success in both cases. No messages pass during repair.

| Decision | Mean attempts per packet | Probability of staying connected |
| --- | ---: | ---: |
| One shared choice | 5.99991 | 0.999954 |
| Independent choices | 5.99991 | 0.738262 |

If enabled contacts succeed with probability s, the shared choice connects with probability s³. Independent choices connect with probability 4(3s/4)³−3(3s/4)⁴. The difference is s³(243s−176)/256. At one attempt per contact the independent policy actually does better. The advantage changes sign as local reliability improves.

## What pays at equilibrium?

Use the [capture and retention model](CAPTURE_BOND.md). Write z for the packet miss probability of the even arrangements and m = 1−z/2 for the capture rate under free mixing. At connection probability r, packet value F and mean cost C per captured packet, the excess over free mixing multiplied by the positive factor 4(1−rm) is

    F r z² − 4 C [m−r(1−z)].

One active contact with cap n succeeds with probability 1−2^(−n) and needs twice that many attempts in expectation. For three assigned contacts at cap 16 the expression is positive at F = 184. The earlier feedback lower bound rules out 183 even with a central controller. The assignment must be very cheap at 184. An extra 0.001 unit per captured packet erases the gain. At F = 200 even a fee of 0.5 is affordable.

If all four contacts independently succeed with the same probability s, then r = 4s³−3s⁴ and C is at least 8s. At F = 244 even the minimum cost gives a nonpositive expression for every s between zero and one. At F = 245 four independent contacts with nine tries each pay. These budgets assume unspent units are recoverable and that the contacts can observe their own successes without charge.

**Biological interpretation.** Equal rates of local activity and expenditure need not imply equal maintenance of the group. A more informative measurement would track which contacts are inactive together. The shared choice could be a pre-existing pattern of roles or a fresh instruction. The calculation does not explain how the roles arise or persist.

[Lean](../lean/mathlib/Unification/Signalling/LocalRepair.lean) checks the stationary identity, continuous bound for identical independent contacts, feasible policies, matched-cost comparison and fee examples. The [exact replay](../checks/verify_local_repair.py) enumerates enabled and successful subsets over 40 attempt caps and compares marginal success for each contact.

    (cd lean/mathlib && lake build Unification.Signalling.LocalRepair)
    python3 -B checks/verify_local_repair.py
