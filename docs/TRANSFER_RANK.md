# Can the queue itself assign roles?

The [local waiting rule](TRANSFER_LOCAL.md) used the family's position in line to interpret its own delays. That assumption already supplies enough information to assign roles directly. With a common numbering of the 115 roles, each family can take the role numbered by its position. The 114-sweep bound describes a particular update rule. It is not a lower bound on learning time.

## When the whole waiting history misleads

Choose any [role](TRANSFER_PATTERNS.md). Consider two possible queues of 115 users.

* All 114 other roles come before the focal user, once each.
* Just 57 users come before it, all with the focal role. The remaining users follow it.

On each of the focal user's 58 requests there are exactly 58 active roles in the repertoire. In the first queue 57 other roles are active ahead. In the second queue all 57 copies are active ahead. Both give exactly 57 units of waiting every time. The correct clash decisions are opposite.

Even unlimited repetitions with the same roles and order cannot separate these cases from private waits alone. The claim concerns passive observation. Changing roles to probe the queue, seeing idle rounds or observing the users behind could give different evidence.

## A common demand can supply the missing information

Suppose everyone requests service once at a common start. The order may be arbitrary. Each family measures only the delay until its own service begins. In integer ticks let q be nominal service duration, d the largest absolute duration error per slot, and e the largest absolute clock error. Assume q > d and allow every error within those bounds. Position i, counted from zero, permits readings from max(0, i(q−d)−e) to i(q+d)+e.

All 115 positions are recoverable from a single reading exactly when

    q > 227d + 2e.

The last two positions are the hardest to separate. At equality the latest reading at position 113 equals the earliest at 114. Above the threshold, take the smaller of 114 and the integer quotient (reading + e) / (q−d). That gives the position and hence a distinct role for each user. For example, slots of nine ticks tolerate four ticks of clock error with perfectly uniform service. With perfect clocks, worst-case slot variation must stay below 1/227 of nominal duration.

This is a guarantee over possible queues. It does not require two users in the same queue to receive identical readings when the guarantee fails. It concerns exact rank recovery by a common decoder. Other coordination strategies may tolerate more noise.

## What the shortcut costs

One joint round consumes 115 services and can take up to 115(q+d) ticks. A naturally occurring joint demand could supply it. Creating one deliberately requires a separate budget. The earlier reserve calculation excludes this round. Joint demand, serial service, a common start, a shared role menu and a retained choice are all inputs. The timing channel can assign roles even if the order never repeats.

**Thesis.** A resource encounter can give otherwise interchangeable participants different histories. An individual can use its place in that history as a temporary identity. The model leaves open how a population acquires the common interpretation of those histories.

The [congestion model](TRANSFER_CONGESTION.md) removes shared role labels and tests which differences survive.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRank.lean) checks equal total waits, the trace argument given the active count, disjointness, the ambiguity witness and the decoder. The [exact check](../checks/verify_transfer_rank.py) constructs both traces for all 115 roles and checks 356 timing settings, of which 180 separate every position.

Run `python3 -B checks/verify_transfer_rank.py` from the repository root. With the imported module built, run `lake env lean Unification/Signalling/TransferRank.lean` from `lean/mathlib`.
