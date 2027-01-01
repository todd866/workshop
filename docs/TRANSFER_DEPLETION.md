# Can resource use itself reveal a shared source?

A first contact briefly depletes the supply available for a second probe. If the second contact finds the supply low, both contacts may have reached the same source. Another family can leave the same trace. The population that pays for a shared reader can eventually obscure its signal.

## What makes the alarm?

Keep the [exchange model](TRANSFER_HUB.md) with two sources of traffic shares 3/5 and 2/5. Each of n families makes two independent contacts, whether or not it subscribes. Families choose whether to subscribe before contact. A pair occupies one of B time slots, selected uniformly and independently. Within each slot all first contacts occur before all second probes. Neither identities nor competing traffic are visible to a family.

Each first contact temporarily ties up one unit of probe stock at its source. Each unit independently returns before the second probe with probability 1/2. The probe reports whether the source is below its initial level, with no further withdrawal. Start each slot fully replenished. This assumes enough probe stock for simultaneous withdrawals and a threshold sensitive to one missing unit. The later success of each recruitment source remains independent of these temporary changes. Probe stock, resetting and scheduling are outside the recruitment budget.

With no rivals a duplicate gives an alarm half the time and a distinct pair never does. This recovers the previous detector. The probability that at least one rival still occupies the first or second source respectively is

    a = 1 − (1 − 3/(10B))^(n−1)
    b = 1 − (1 − 2/(10B))^(n−1).

These are marginal probabilities. They need not be independent. Weighting by both contact choices gives the joint masses of true and false alarms

    D = [9(1+a) + 4(1+b)]/50
    F = 6(a+b)/25.

## When do the receipts renew the reader?

The duplicate probability is 13/25. Both free actions score 430.08. Buying a backup only on alarm improves the score before subscription by

    G = 15D − 61.05F = 3.9 − 11.952a − 13.452b.

The coefficients include the 5% alarm cost. Acting on silence instead, always buying and never buying cannot beat the free score. As in [renewal from fees](TRANSFER_SURPLUS.md), a quarter of receipts is lost before the next standby bill of 1/4. The lowest sustainable fee is 1/(3n). A family strictly prefers paying it exactly when (3n−1)G > 430.08. Higher fees cannot rescue a failing case.

| Random slots | Families supporting renewal | First n with G ≤ 0 |
|---:|---:|---:|
| 225 | None | 154 |
| 226 | 71–80 | 154 |
| 256 | 56–115 | 175 |
| 512 | 43–301 | 348 |
| 1,024 | 40–651 | 695 |

Exact enumeration finds 226 is the smallest viable slot count. For fixed B, each added rival can only reduce G. Once G reaches zero the search is complete even though net benefit can initially rise. The family ranges in the table come from checking every smaller count.

**Control.** Assign each family a distinct slot. With 256 slots every cohort from 38 to 256 can renew. In particular 116 families can sustain the reader by changing timing alone, at the same fee and within the same time window. This comparison assumes a free schedule. It leaves open whether the families can develop one themselves.

The [timing model](TRANSFER_RETIMING.md) lets families change slots after alarms without assigning positions.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferDepletion.lean) checks isolated recovery, the payoff identity, competing policies, renewal, monotonic loss of gross gain and the separated threshold. The traffic probabilities are derived above. The [exact check](../checks/verify_transfer_depletion.py) enumerates small contact histories independently and uses integer arithmetic to check the larger cohorts.

    python3 -B checks/verify_transfer_depletion.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferDepletion.lean

**Thesis.** Resource use can leave a cue before a sender has any reason to communicate. A reason to separate activity in time can then arise from the value of keeping that cue interpretable. No biological time scale or physical cost of scheduling is inferred.
