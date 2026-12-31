# Can the group afford to produce its own stop signal?

A single circulating permission can implement the [shared stop rule](LOCAL_GATE.md) without any contact observing all four bonds. Its reliability matters sharply near the smallest viable packet value.

## Local implementation

Begin at the idle link with three successes left to obtain. Pass the permission along the ring to each of the next three links. An unbonded recipient makes one fair attempt. A newly formed bond reduces the remaining quota by one. At zero the permission disappears, so no further repairs occur. Otherwise return it to the idle link before another round. If the unused role moves under rule 3, pass it one more step to the new idle link. The uniform site draw and the round boundary are supplied. A successful bond persists to turnover.

This requires three live quota states. A deterministic monitor that sees only new-success events and must halt at the third cannot merge any two of the first three counts. The same suffix of successes would then have to stop one history and continue the other. The bound excludes memory held elsewhere, including the position of a token used as a counter.

## Price and loss

Charge one unit for an attempt and h for every transfer, including empty visits and failed transfers. Loss ends repair without a replacement. Let H be expected transfers, C expected attempts and r connection probability. At packet value 184 the available margin before transfer fees is

    S = 184 r z² / (4 [m−r(1−z)]) − C,

using the [same equilibrium](LOCAL_REPAIR.md). A protocol pays if hH < S. With reliable transfers, the following values are rounded.

| Rounds | Mean transfers | Margin S | Break-even fee per transfer |
| ---: | ---: | ---: | ---: |
| 13 | 10.65043 | 0.000600 | 0.00005637 |
| 14 | 10.65061 | 0.005604 | 0.00052620 |
| 16 | 10.65071 | 0.008381 | 0.00078694 |

At independent loss probability one in a million per transfer, the thirteen-round margin is already negative even for free transfers. Fourteen and sixteen rounds still pay at zero fee.

**A deadline-independent obstruction.** Suppose each attempted transfer has conditional loss probability at least 1/100000. Since only one terminal loss can occur and no transfer follows connection, r + H/100000 ≤ 1. Every attempt requires a transfer and every connection requires three successes, so H ≥ C ≥ 6r. Thus r ≤ 100000/100006. At this reliability even the most favourable attempt cost 6r fails the equilibrium comparison at 184.

This obstruction concerns a single permission with terminal loss. Retransmission, redundant senders or multiple attempts per visit change its premises. The calculation omits the cost of creating the initial permission, maintaining a common orientation, timing the rounds and choosing a site. The fee ceiling leaves room for those costs only to the extent that actual transmission is cheaper. No molecular rate or heat has been inferred.

## Evidence

[Lean](../lean/mathlib/Unification/Signalling/RepairToken.lean) checks quota balance, stopping, distinct live states and the exclusion inequality given the traffic and loss bounds. The probability accounting is analytic. The [exact replay](../checks/verify_repair_token.py) tracks the quota and bonds, checks loss accounting and recovers the shared stop rule's mean attempts and connection probability at every reliable deadline through 24 rounds.

    (cd lean/mathlib && lake build Unification.Signalling.RepairToken)
    python3 -B checks/verify_repair_token.py

For a biological comparison, ask what happens when a signal fails to arrive. A delayed repair and a permanent halt impose different reliability requirements even if the unperturbed groups behave identically.
