# How much storage does collective sampling need?

In the [six-reader model](ECHO_CAPACITY.md), each pair starts with one source. A second source costs two units from that pair's store. At most two pairs can buy one per round. Each store gains one unit after each decision, up to capacity C. Empty stores receive one refill before the first decision. The three digits below track the three pairs in a fixed order.

## Why three units matter

Final stock plus twice the number of purchases cannot exceed starting stock plus elapsed rounds. Each pair can therefore buy in at most half the rounds in the long run. This supplies the average constraint of the previous model.

Write x, y and z for expected decision accuracy with zero, one and two purchases. At 44 observations per reader they increase and x + z exceeds 2y. With C = 1 no purchase is possible. With C = 2 each buyer must skip the next round. Any two sets of two buyers intersect, so consecutive rounds score at most y + z together. Alternating 110 and 001 attains the bound after filling.

At C = 3 this path attains the previous upper bound.

| Stock | Purchases | Next stock |
|---|---|---|
| 112 | 000 | 223 |
| 223 | 101 | 132 |
| 132 | 011 | 221 |
| 221 | 110 | 112 |

Mean accuracy rises from 87.436% to 87.544%, a gain of (x + z − 2y)/4. At a uniformly sampled round each pair of purchase flags is independent, yet any two determine the third. Successive rounds are dependent. At one observation the gain changes sign.

## Why wait when a purchase is possible?

Maximise expected discounted accuracy over three rounds, take the first action and plan again. The search admits every feasible purchase, including single purchases. At 112, waiting scores x + d z + d² z against y + d z + d² y for buying now, for discount 0 < d < 1. Waiting wins when d² exceeds (y − x)/(z − y), about 0.836 at 44 observations.

At d = 0.95 a simple rule always chooses a maximising action. Wait until two stores can pay, then use the two fullest. From every one of the 27 labelled stock states, all ways of resolving equal fullness reach a permutation of 112 within six updates. Every subsequent four-round block from that state returns to it with all four patterns. Without priority, 223 can instead alternate with 113, wasting refill. Shortening the horizon to two or taking d = 0.9 loses the gain. At d = 1 ties in the planner allow several long-run scores.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/EchoStores.lean) checks the ledger, cyclic bound, cooldown, witness and gain identities. Run `lake build Unification.Signalling.EchoStores` in lean/mathlib. The long-run comparison above uses the ledger and the previous allocation bound. The [exact enumeration](../checks/verify_echo_stores.py) checks the decision graphs up to permutation in 90 settings and the priority rule on labelled stocks at the stated setting. Run `python3 -B checks/verify_echo_stores.py` from the repository root.

This model supplies regular refills, access to stock levels, arbitration and an accuracy objective. The cycle can recur without storing a schedule. Resetting the stocks can regenerate it because the same constraints remain. That alone cannot identify a learned memory of earlier exposure. The units have no calibration to metabolic energy.
