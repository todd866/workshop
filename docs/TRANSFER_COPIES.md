# How many copies of a receiver pay for themselves?

In the [scarcity example](TRANSFER_SCARCITY.md), a receiver can grow one copy at a time along a path of increasing selection scores. The preferred number depends on the errors that extra copies make.

| False alarm per copy | Schedule A | Schedule B |
|---|---:|---:|
| 0 | 4 | 4 |
| 1/32 | 2 | 2 |
| 1/16 | 0 | 0 |

## What the copies do

Keep the mean endpoint fee at 2338.05, where blind sharing and refusal tie. Each copy costs five score units per carrier before pooling. Fix one of the 30 nonconstant trigger sets on initial stock. Each copy fires with probability one half inside the set and with the stated false alarm probability outside. Copies draw independently given stock, as do different members. Any firing cancels the fourth clockwise contact. With n copies the probabilities of cancellation are 1 − (1/2)ⁿ and 1 − (1 − f)ⁿ respectively. Zero copies always share. Always refusing also remains available without a reader.

The table gives the global maximiser of 22 F less 8.98 times total per-carrier upkeep. A and B use [the two contact orders](TRANSFER_FREQUENCY.md) ending in (5,9) and (9,5). Every positive winner responds only to stock two. Starting at zero and adding one copy of this type raises the score at every step up to the optimum. This gives favourable takeover odds at each step under the [conversion assumptions](TRANSFER_ENVELOPE.md). It does not guarantee fixation or derive the detector chemistry.

## Where redundancy fails

With false alarm probability 1/32, a second copy breaks even at a cost of about 5.110 in A and 5.844 in B. Raising upkeep to 5.5 selects one copy in A and two in B. If copies within each member share a single draw, additional copies have exactly the same response as one and cost more. At the first two error levels one copy then wins. Independently reassigning fee burdens removes every positive winner in all three rows.

The [slot model](TRANSFER_SLOTS.md) derives a decision rule from sequential sampling.

## Why the search can stop

At zero false alarms, along a fixed trigger set the gross score is a p + b p² with p = 1 − 1/d and d = 2ⁿ. For cost c in selection score units, the marginal net gain multiplied by 4d² is

    2d(a + 2b) − 3b − 4cd².

[Lean](../lean/mathlib/Unification/Signalling/TransferCopies.lean) checks this identity after clearing denominators. For b ≥ 0 and c > 0 it proves that all further steps lose once a + 2b < 2cd, and that such a count exists.

The [exact checker](../checks/verify_transfer_copies.py) uses a separate bound covering false alarms. Positive diagonal coefficients make the score convex in each of five response probabilities separately. Moving one coordinate at a time to its better endpoint bounds the gross score by the best of the 32 deterministic rules. In both schedules even that bound falls below the upkeep of 25 copies. The checker compares counts zero through 24. The extension to all counts by coordinate convexity is on paper.

    python3 -B checks/verify_transfer_copies.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferCopies

**Thesis.** A shared resource budget may support repeated sensing when extra observations correct distinct mistakes. A cost per copy and an assumed response mechanism still leave open how a population acquires its first useful distinction.
