# Can an exchange pay for the first comparison?

The value of knowing whether two supplies share a source peaks when the recipient is just indifferent between its two unaided actions. That can happen with only three suppliers. Moving trade towards the largest supplier can first create a market for a comparison and then destroy it.

## Who moves first?

Keep the [shared standby](TRANSFER_STANDBY.md) cost of a quarter of one family budget, with unlimited deliveries. Replace equal sharing by an intermediary that can advance that quarter from its own reserve. It chooses whether to install the detector and post a binding price r per family before anyone subscribes. Fees transfer the same resource the intermediary spends. The intermediary seeks positive net receipts, with no reward for communication. Families know the price and distribution, receive results privately and decline on ties. Each can rely on service even if nobody else subscribes.

Each family draws two independent contacts from source shares p. It cannot see their identities. The probability of drawing the same source twice is s = Σ pᵢ². Each distinct source independently works with probability 3/4. Buying another independent source costs 1/8 of remaining recruitment. Half the duplicates trigger an alarm costing 5% of the remaining budget. Distinct draws never trigger one.

## What will a family pay?

In the [recognition model](TRANSFER_RECOGNITION.md), divide the uniform scores by k to express them per family. Weighting the two outcomes by s and 1−s gives

| Action | Expected score before subscription |
|---|---:|
| Never buy | 480 − 96s |
| Always buy | 441 − 21s |
| Buy on alarm only | 480 − 96s + 15s/2 |

Buying on an alarm beats ignoring it since 420 × 0.95 > 384. Buying even on silence incurs an alarm charge for the same action available free. Thus a sale requires the third score multiplied by 1−r to beat both free scores. The price ceiling is one minus the better free score divided by the third score. It rises up to s = 13/25 and falls thereafter, reaching its maximum 65/7233 at the switch between free actions. Shares 3/5 and 2/5 realise that peak.

For n families, the supplier needs nr > 1/4. A price acceptable to both sides first exists at **28 families** across all distributions. At the peak, 1/112 + 1/100000 works. Every family strictly benefits independently of other choices. With 32 families the exact interval is **320/699 < s < 3008/5701**.

| Relative traffic | s | Can 32 families fund entry? |
|---|---:|---|
| 6, 2, 2 | 0.440 | No |
| 13, 4, 3 | 0.485 | Yes |
| 14, 3, 3 | 0.535 | No |

An intermediary with less than a quarter in reserve cannot use this sequence of moves without credit. A screening cost per family of at least 65/7233 prevents profitable entry at every scale. With strict participation the price ceiling itself is excluded. The argument establishes a profitable offer, leaving optimal price choice on a discrete grid open.

The [surplus model](TRANSFER_SURPLUS.md) builds the reserve from zero and tests whether fee receipts can renew it.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferHub.lean) checks the uniform reduction, cost of always buying, universal price bound, first viable count, 32-family interval and screening obstruction. The interpretation of timing and source draws is on paper. The [exact check](../checks/verify_transfer_hub.py) compares all four paid responses and both free actions at 1,003 rational probabilities, including both interval endpoints.

    python3 -B checks/verify_transfer_hub.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferHub.lean

**Thesis.** Resource flow can give a population a reason to maintain a distinction before senders deliberately encode anything. The calculation assumes an available detector and an intermediary with reserves and credible commitments. It leaves the physical origin of both open.
