# When does selective participation spread a shared clock?

[Lean](KitGame.lean) · [Exact checks](kit_game.py) · [Group optimum](KIT_RANDOM.md) · Predictive cancellation

At unit contact cost, a triangle maximises long-run net output by
taking inputs only in pairs. This keeps completed record counts within
one for every contact sequence. Can individual selection sustain that rule?

## What can a site predict?

Start empty under paired exchange. Edges 01, 12, 20 arrive independently
and uniformly. Site 0 sees 01 then 20, both successful. Its next contact
is 01. It has room. Does site 1?

With no hidden 12, the signed inventories after those two exchanges are
(0,−1,1), so 1 cannot accept. Insert a 12 just before the third contact
and all inventories become zero. The entire local history at 0 agrees,
including its own completed kit. Assume no access to elapsed waits or
other messages. In each of the three gaps including the initial gap,
the probability of no 12 conditional on the next local edge is 2/3.
Both observed exchanges always succeed. Any intervening 12 in these
gaps makes 1 ready at the decision. Thus readiness has probability
19/27 and the best local binary forecast still errs with probability
8/27 on this history. Enumerating zero, one or at least two hidden
contacts per gap suffices because two exhaust that edge.

A one-bit readiness message resolves this ambiguity. We supply that
message for free below. We have not derived it from prediction. This
differs from a predictable background that a receiver can subtract
using memory alone.

## What spreads?

Each site inherits S (take only if both have room) or L (take whenever
possible). Each accepted input earns one unit, equivalent in the long
run to two per completed kit since at most one input is left over.
A pair costs each endpoint half a unit. A solo receipt costs the
recipient a and the blocked partner 1−a. Skipping costs zero.

The exact mean rates per global contact are as follows. P counts paired
receipts, A solo receipts, Z the partner's solo receipts on the site’s
own links. Payoff is P/2 + (1−a)(A−Z).

| S count | Site | P | A | Z |
|---|---|---:|---:|---:|
|0|L|76/225|8/75|8/75|
|1|L|476/1395|16/155|4/75|
|1|S|2404/6975|0|232/2325|
|2|L|128/369|4/41|0|
|2|S|128/369|0|2/41|
|3|S|4/11|0|0|

For each reward the script solves and substitutes g+h(x) =
average over edges of reward + h(next), with h(empty)=0. Summing in
expectation leaves bounded endpoint error. All eight assignments give
140 reachable profile-states and 1,680 rational equations. In both mixed
groups L completes kits faster than S since (P+A)/2 is larger. Their
expected record difference grows linearly.

Let p be S frequency. A fraction r of groups clone a random founder,
the rest draw three independent members. Copy individuals in proportion
to their positive long-run payoffs. The homogeneous S advantage is
32/2475. With k strict partners, the payoff change from switching L to S
in a randomly assembled group is

| Solo billing | k=0 | k=1 | k=2 |
|---|---:|---:|---:|
| Shared equally | −36/775 | −143/3075 | −4/99 |
| Recipient pays | 8/2325 | 18/6355 | 34/4059 |

Weight the row by ((1−p)², 2p(1−p), p²) to obtain B. Overall advantage
is Δ = r·32/2475 + (1−r)B. Frequency changes by p(1−p)Δ divided by
population mean payoff.

With random grouping, shared billing eliminates S from every interior
start. Recipient billing selects S from every interior start, even with
a fixed extra cost per S per contact strictly below 18/6355. This follows
by monotonicity and continuity since no interior limit can be fixed.
Under shared billing, strict advantage at rarity requires r > 891/1139.
Strict advantage at fixation requires only r > 25/33. At r = 0.77 both
pure states resist rare invasion. At r = 0.8 S wins throughout.

Lean checks seven scalar results using the supplied coefficients.
The contact law, billing, inheritance, observation limits and conversion
of long-run yields into copies are model assumptions. This selects
conditional refusal among two policies. It does not establish selection
of prediction, a physical energetic cost for a message, or emergence
of succession from a timeless substrate.
