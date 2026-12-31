# Can a contact retry without creating two permissions?

A missed acknowledgement can trigger a duplicate message. In the [circulating quota model](REPAIR_TOKEN.md), a receiver can avoid duplicate action by keeping a single indication that at least one copy arrived. The price is a shared boundary between transfers.

## Delivery and action

Reserve k slots for one hop. The sender suspends its own permission, repeats the same quota until a receipt returns or slots run out, and retires its copy unconditionally at close. Only the receiver can act at close, once, if it has received a copy. Each scheduled receipt is sent only on arrival of that slot's copy. Late copies cannot cross into a later window. For any pattern of potential deliveries and receipt returns, early stopping gives the same Boolean outcome as testing all k potential deliveries for at least one success. A received copy followed by a lost receipt cannot cause a second repair.

This construction assumes one initial permission, reliable local memory, synchronised windows and no stale arrivals. It can tolerate a missed copy. It cannot regenerate permission after all copies disappear.

## When to send a receipt

Take independent forward and receipt loss probabilities p and q. One outgoing message costs one transmission unit and a receipt costs a units. Suppose the expected cost of the remaining schedule is v. A silent slot costs 1+v in expectation including that tail. A slot with receipts costs 1+pv+(1−p)(a+qv). Sending a receipt saves

    (1−p) [(1−q)v − a].

Start at the last slot with v = 0 and work backwards. Enable receipts exactly when the bracket is positive. Both options are nondecreasing in v, so this minimises expected traffic over all fixed schedules of receipt decisions for k slots. Terminal loss remains p^k. With equal prices and nonzero return loss, a receipt cannot pay when only one more copy remains.

## Does the saving fund repair?

Use 14 rounds, rule 3, a packet worth 184, independent 1% losses in both directions and a price of 0.0002 attempt units for each message in either direction. A margin is the extra mean expenditure per captured packet the equilibrium can tolerate after paying for repairs and messages. Negative means the policy fails to beat free mixing.

| Slots per hop | Acknowledge slots | Mean messages per hop | Margin with receipts | Margin with silent repetition |
| ---: | --- | ---: | ---: | ---: |
| 2 | None | 2 | −0.178685 | −0.178685 |
| 3 | 1 | 2.0298 | −0.000576 | −0.002643 |
| 4 | 1 and 2 | 2.0304 | +0.001261 | −0.002935 |
| 5 | 1 through 3 | 2.0304 | +0.001279 | −0.005046 |

The four-slot policies have the same connection probability. Receipts change whether the group can afford that reliability. The comparison omits costs of synchronisation, storage and waiting. It fixes repair rounds, so longer windows can require more elapsed time.

## A shared disturbance defeats the saving

Keep marginal forward loss at 1%. Independently for each hop, block every slot with probability b = 1/100000. Otherwise let slots fail independently at (0.01−b)/(1−b). Four copies now fail together with probability about 0.00001001 instead of 0.00000001. Even infinitely many copies within that window cannot reduce the failure probability below b. The [terminal loss bound](REPAIR_TOKEN.md) then rules out 184 even for free transfers.

For a biological comparison, the useful statistic is how often *all* attempts in a repair window fail together. A measurement of individual failure rates can miss the difference between affordable communication and a loss pattern that repetition cannot overcome.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/ReceiptWindow.lean) checks the latch outcome and optimality of the backwards recurrence over arbitrary finite slot schedules. The channel assumptions and probability model are explicit above. The [exact replay](../checks/verify_receipt_window.py) checks all schedules through six slots on a 64-point parameter grid and uses the existing bond replay for the price examples.

    (cd lean/mathlib && lake build Unification.Signalling.ReceiptWindow)
    python3 -B checks/verify_receipt_window.py
