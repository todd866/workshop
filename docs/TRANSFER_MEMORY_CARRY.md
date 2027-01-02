# Can an exchange pay for its own record?

In the [shared reserve example](TRANSFER_MEMORY_BUDGET.md), the exchanges that produce spare resources give a chooser no reason to read a record. Saving the surplus for a later exchange lets the chooser benefit.

## Why the timing matters

Each pair begins with 270 ticks apiece. Neither private return can leave more than 342. If the pair reaches the joint cap of 540 before clipping, each member must have at least 198, enough for a full search. Renewal then requires both to accept a tie. At this balance every renewed candidate has the same voting rule. Even a perfect record cannot improve the choice between them.

Repeat the two-pair experiment independently with fresh members and equal prior probabilities of the two rules. Keep one shared store at the second pair's position. It starts empty and holds one payment. On renewal, spend any stored payment to record whether the second candidate accepted a tie or gained strictly. Do this before learning whether the first pair matches. After spending, refill if that renewing pair's joint proceeds exceed 540 by at least the price. Discard smaller and excess amounts. On refusal retain the store. No charge comes from either member's capped share.

As before, compare candidates only after both pairs renew at the same balance. Default to the first candidate without a record. Among the four deterministic maps from the second candidate's one bit to a choice, always taking either label gives zero expected gain. Taking the second only on a tie gives the full earlier gain G, about 107.15 extra search opportunities per million trials when funded. Taking it only on a strict gain gives −G. This ranks rules by their consequences without a reward for recording.

## How often is the store ready?

Write r for the probability the second pair renews (about 0.545) and s for the probability it renews with enough surplus. If q is the probability of starting charged, the next probability is s + (1−r)q. Refilling and renewal are dependent. The store starts the next trial charged either by a refill or by keeping a charge through refusal.

Starting empty, after n trials the probability is (s/r)(1−(1−r)ⁿ). Independence of the next draw gives a limiting gain of Gs/r.

| Price in whole ticks | Charged in the limit | Extra opportunities per million trials |
|---|---:|---:|
| 1–33 | 64.25% | 68.84 |
| 34–60 | 62.12% | 66.56 |
| 61–144 | 32.87% | 35.22 |
| Above 144 | 0% | 0 |

The steps come from pairing a first hit (+72) with a low-stock miss (−39), second hit (−12) or another first hit (+72). No pair can spill more than 144.

The [upkeep comparison](TRANSFER_MEMORY_BUILD.md) starts empty and charges for assembly and operation.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferMemoryCarry.lean) checks the cap implication, redundant and opposite choices, the rule ranking given positive gain and the finite recurrence solution in integer counts. The limiting argument uses 0 < r ≤ 1. The [exact checker](../checks/verify_transfer_memory_carry.py) recovers the earlier distribution, compares the four maps with immediate and stored funding, and checks the transition probabilities and stationary equation at prices 1 through 145.

    python3 -B checks/verify_transfer_memory_carry.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferMemoryCarry

**Thesis.** A persistent resource store can support a short-lived record even when no useful record pays for itself at the instant of exchange. This model assumes a store, a vote sensor and a route for the record to reach the chooser. It does not explain their assembly, charge for storage losses or establish population selection. Only the resource persists across trials.
