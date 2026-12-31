# Can a timing record repay the heat of resetting it?

At the [contact model's](PAID_CONTACT.md) threshold of one odd slip in 22, retaining the port reading leaves 5/11 of a supply unit per round before memory costs. If a thermal bit costs one unit, erasing a fair bit in isolation would exhaust that margin. Keeping the next port reading reduces the minimum heat debit to about 0.267 units. That leaves about 0.188 units for other costs at the ideal limit.

## What is erased?

Use both ports, keep the same pair and start with a fair port bit. Assume independent odd slips with probability e. The next port reading equals the previous one XOR the slip. After the old reading has served its purpose, apply the reversible map

    (old, next) ↦ (old XOR next, next).

The first cell now holds the slip. The other cell holds a fair bit independent of that slip. For e = 1/n, the joint count table has n−1 on the diagonal and 1 off it. Erase only the old cell and keep the new reading available. The entropy drop in bits is

    H₂(e) = −e log₂(e) − (1−e) log₂(1−e).

The same calculation works across many rounds. The last reading and the sequence of slips recover the complete history. Resetting the last fair reading when closing the system adds one bit if no correlated record remains. Keeping the old bit indefinitely would be a different memory budget.

## What does the second law allow?

For this reset the library's [second-law bound](../lean/mathlib/Unification/Landauer.lean) gives heat to the bath of at least kBT ln(2) H₂(e). Assume that dissipating one thermal bit debits λ supply units and charge any other costs separately. A necessary condition for a positive operating surplus is

    λ H₂(e) < 1 − 12e.

The right side comes from two decoded answers, the contact packet and channel upkeep. We do not equate heat with utility by definition. The conversion here is an additional modelling assumption. With λ = 1 the ideal break-even slip rate lies between 3422/60000 and 3423/60000, about 5.70%. The earlier figure of 8.33% ignored memory cost.

| Slip probability | Available | Conditional floor at λ = 1 | Remaining at floor |
| --- | ---: | ---: | ---: |
| 1/22 | 0.4545 | 0.2668 | 0.1878 |
| 1/18 | 0.3333 | 0.3095 | 0.0238 |
| 1/17 | 0.2941 | 0.3228 | −0.0286 |
| 1/16 | 0.2500 | 0.3373 | −0.0873 |

The contact-selection strategy loses its positive surplus at 1/22. There is therefore an interval where the conditional reset floor leaves room for the recorded strategy while selection alone fails. This calculation does not establish attainable heat, the extra cost of the second output port or a molecular implementation. If port readings are independently redrawn, knowing the next reading saves nothing. If a further physical record of the slip survives, the stated two-cell reset model needs revision.

## Verification

[ContactMemory](../lean/mathlib/Unification/Signalling/ContactMemory.lean) proves the reversible update and budget identities using the existing contact payoffs. [ContactHeat](../lean/mathlib/Unification/Signalling/ContactHeat.lean) applies the existing conditional entropy and Landauer theorems to the joint distribution and specified reset. It certifies room at 1/18 and rules out positive surplus at 1/17 for λ = 1. [Python](../checks/verify_contact_memory.py) enumerates histories through eight transitions, checks the entropy comparisons using integer powers and brackets break-even by bisection. The margin decreases on [0,1/2] because binary entropy increases there.

```sh
(cd lean/mathlib && lake build Unification.Signalling.ContactHeat)
python3 -B checks/verify_contact_memory.py
```
