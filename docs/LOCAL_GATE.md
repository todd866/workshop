# Can two neighbouring contacts tell when the group should stop?

In the [moving-role model](ROAMING_REPAIR.md), local feedback can improve the chance of connection. A site that sees just two bonds cannot always tell whether a fourth success would be redundant. One shared indication of connection resolves that ambiguity if it arrives soon enough.

## Which decisions are available?

Initially all four bonds are absent and one link sits out. Each round, an active link lacking a bond makes one independent fair attempt at unit cost. Bonds persist. After the round a uniformly sampled site may shift the unused role one step forward if its incoming link sits out. Its only inputs are whether that link and the next have bonds. All sites use the same deterministic, memoryless rule. This gives 16 Boolean functions. There is no borrowing problem at 184 units in the tested windows of at most 24 rounds.

## Why local control alone encounters a limit

Consider an unused link without a bond followed by a link with a bond.

* If the rule forbids a move here, the unused link always lacks a bond. With j successes there are 3−j attempts next round, exactly as with a fixed assignment. Moving between unoccupied links cannot change the distribution of the number of successes.
* If the rule permits a move here, a group with just one success can bring an extra link into play. But the same observation occurs when the other three links already hold. All three initial attempts can succeed, the relevant site can be selected, and the last link can succeed next round. That event has probability 1/64. Thus every window of at least two rounds has probability at least 1/64 of four bonds.

With connection probability r and probability p₄ of four bonds, the mean cost C is twice the expected number of bonds, since each attempt succeeds with probability one half. Therefore C ≥ 6r + 2p₄. The second case cannot beat free mixing at the [minimum feasible packet value](BOND_BUDGET.md) of 184. This argument covers every window with sufficient funds for all intended attempts. A budget stop would be a further rule.

## What a shared stop signal buys

Use rule 3 in the replay. Move whenever selected at the idle link if it lacks a bond. Compare continuing locally, stopping at the next round boundary once connected, and checking for connection between individual attempts. In the last case serialise the three opportunities in link order and cancel any remaining work after the third success. A signal means only that three bonds now exist. Computing and communicating it are extra assumptions.

| Rounds | Fixed roles | Rule 3 alone | Stop between rounds | Stop between attempts |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1263 | 1092 | 1043 | 998 |
| 8 | 248 | 259 | 214 | 209 |
| 14 | 185 | 243 | 189 | 184 |
| 16 | 184 | 244 | 189 | 184 |

These are minimum integer packet values at equilibrium. The last three policies have identical connection probability at every deadline. Couple them to the same trials up to the third success. Once connected, no later event can undo connection. Immediate stopping saves exactly twice the original probability of four successes in mean attempt units.

At 184, the earliest successful window among the 16 tested rules falls from 16 rounds to 13 with immediate stopping. A round with serial checks may take longer in physical time. At 14 rounds rule 3 can pay less than 0.000935 extra attempt units per attempted repair for the stop mechanism at that packet price. The exact upper limit is 184 divided by its real break-even price, minus one. The model does not supply this signal for a known physical cost.

## Evidence

[Lean](../lean/mathlib/Unification/Signalling/LocalGate.lean) checks the local invariant, the two indistinguishable observations, the surplus identity and exclusion at 184 given the resulting cost bound. The event probability and coupling arguments are analytic. The [exact replay](../checks/verify_local_gate.py) propagates all 16 bond states under each gate and stopping policy through 24 rounds.

    (cd lean/mathlib && lake build Unification.Signalling.LocalGate)
    python3 -B checks/verify_local_gate.py

For biology, compare how often groups establish enough contacts with how much repair continues after that point. A collective stop signal could change expenditure without changing the final fraction of connected groups. The timing of the last unnecessary attempt would distinguish immediate feedback from a delayed response.
