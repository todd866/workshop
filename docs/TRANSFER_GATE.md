# When does a receiver pay for itself before cooperation?

A gate must open or close before its owner's seasonal bill arrives. Opening lets a flow add or remove a credits with equal probability, with the reserve floored at zero. Closing leaves the balance unchanged. A cue predicts the sign with symmetric error e between zero and one half. Reading costs k credits from the same reserve b, even if the gate stays closed. Assume 0 ≤ k ≤ b and a bill independent of sign and cue. Success means paying that one bill. Leftovers have no further value.

This changes the timing in [bilateral formation](TRANSFER_FORMATION.md). The flow can be incidental. Nobody needs to agree to send a message.

## The price of a useful distinction

Write F(z) for the probability the bill fits in max(0,z), and t = b−k. Three bands matter.

* U = F(t+a)−F(t) counts bills rescued by an inflow.
* D = F(t)−F(t−a) counts bills spoiled by a withdrawal.
* C = F(b)−F(t) counts bills lost to the reader fee alone.

The best free policy either stays closed or always opens. Its gain over closing, doubled, is B = max(0,F(b+a)+F(b−a)−2F(b)). Randomising cannot improve either optimum because the expected score is linear in the choice probabilities.

Opening only on a positive cue rescues (1−e)U/2 and loses eD/2 relative to closing after paying. Reversing this rule does no better. Either constant policy is available free with a larger or equal reserve. Hence some paid rule strictly beats both free actions exactly when

    e(U+D) + 2C + B < U.

For b = 36 and a = 12 under the [seasonal claim law](TRANSFER_RATION.md), the best free success probability is 36.246%. At 10% cue error the results are

| Reader fee | Error below which reading pays | Gain in percentage points |
|---:|---:|---:|
| 0 | 45.163% | +6.367 |
| 1 to 3 | 11.262% | +0.203 |
| 4 | No error rate suffices | −3.162 |

The steps reflect gaps in this discrete claim distribution. A fee of four defeats even a perfect cue. These figures describe an invented economy.

## A control that removes the whole advantage

Let the owner see its bill before choosing, at no cost. Open exactly when the balance falls short. An affordable bill succeeds with the gate closed. An unaffordable bill can only be rescued by opening on an inflow. This matches a free perfect sign reader for every realised bill and sign. A paid reader cannot do better. This argument depends on the single binary objective and fails as an argument about conserving leftovers for tomorrow.

The [two-demand model](TRANSFER_CARRY.md) lets the owner carry unused stock forward.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferGate.lean) proves the waiting policy identity, fee comparison, orientation inequality, bound on constant opening and profitability criterion given the band scores. The probability interpretation is on paper. [Exact checks](../checks/verify_transfer_gate.py) compare all four binary policies against the free alternatives at 5,578 settings, including feasible break-even errors. Run python3 checks/verify_transfer_gate.py and, under lean/mathlib, lake build Unification.Signalling.TransferGate.

**Thesis.** A competing claim can give a receiver a reason to discriminate even without a cooperative sender. The timing of its own needs determines what it stands to gain. The cue, capacity to gate, and cost are assumed. This leaves the origin of the mechanism and its persistence across seasons open.
