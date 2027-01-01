# Can intermittent contact grow into a reliable channel?

One reader can give the other a reason to open a channel simply by being available at an uncertain time. In this example the gain from trading is large enough to pay for longer openings even before either party sends a message. Reliable contact then makes a much smaller gain from signalling worth pursuing.

## A timing decision for each side

Keep the [voluntary exchange](READER_BARTER.md) with independent mismatch probability 0.4, joint mismatch j = 0.16 and trade fee 0.1. Each side chooses how many consecutive slots to open in a four-slot cycle. The relative start is uniform, independent of observations and parcel types. Contact requires overlap. For positive widths a and b the possible relative starts admitting contact run from 1−b through a−1 modulo four. Thus the probability z is min(4,a+b−1)/4. A closed side makes z zero.

Without contact the readers keep their parcels and rely on their own flags. With contact they can trade and use the [one-way signalling game](READER_CONSULT.md) with half visibility. Sending and listening charges are incurred for preparation even if the channel misses. Either reader may change its duration and its own table together whenever this increases its expected return.

Let x be the accuracy of a private choice and d the change in the receiver's accuracy on contact. Omitting a constant private return, the two payoffs before duration and communication charges are

    sender      z j (x + d − 0.1)
    receiver    z [j (x − 0.1) + 0.6 d].

For silent private choices, a slot that adds one possible relative start earns j(x−0.1)/4, approximately 0.016 useful parcels. A slot that adds no possible start earns zero. The gain comes from access to trade.

## What happens from silence?

A free slot is a permanent minimum opening with no incremental fee. In the paid starts below, either side may close completely at the next change. Initial widths describe repeated availability, not one lucky encounter.

| Starting condition at 0.01 per paid slot | Reachable states | Endpoints of strict improvement |
| --- | ---: | --- |
| Both closed | 1 | Closed |
| Sender alone initially pays for one slot | 629 | Closure or active contact |
| Receiver alone initially pays for one slot | 666 | Closure or active contact |
| Both initially pay for one slot | 550 | Active contact only |
| Sender has one free slot, receiver closed | 625 | Active contact only |
| Receiver has one free slot, sender closed | 650 | Active contact only |

Every active endpoint uses the same message and response. The sender actively reports a positive flag and the receiver responds to either positive flag. Four divisions of availability remain possible, (1,4), (2,3), (3,2) and (4,1). Each guarantees contact without synchronising the starts. All four are stable even with every slot charged. At 0.02 per paid slot, starting with only the free minimum on each side, no investment begins for any of the four minimum combinations.

The model leaves the first opening unexplained when both sides are closed. It assumes discrete cycles, individual strict improvements, binding swaps and the ability to tell whether contact occurred. It gives no probabilities for the alternative paths or estimates of cellular energy costs.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/ReaderContact.lean) checks the count formula's boundary and increment properties, the return from added contact under unchanged private choices and cancellation of a common slot subsidy in comparisons between positive widths. The relative-start argument is on paper and the [exact replay](../checks/verify_reader_contact.py) counts every phase directly for four slots. It checks every unilateral table and duration alternative, enumerates stable states and removes terminal states iteratively to rule out reachable improvement cycles. The endpoint claims are finite search results.

    (cd lean/mathlib && lake build Unification.Signalling.ReaderContact)
    python3 -B checks/verify_reader_contact.py
