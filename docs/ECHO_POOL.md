# Can sharing a finite supply preserve two competing codes?

In the [four-round inheritance model](ECHO_INHERITANCE.md), the code that marks a miss narrowly wins with private replenishment. Let a surviving account claim its failed partner's future allocation. When more than 2/9 of pairs have that option, both codes persist in a randomly paired population. With full access the match code reaches a share of 7/9. If trade instead stops on a partner's failure the share is 9/29. These are different assumptions about who can continue to trade.

## Pair accounting

Draw two accounts randomly each generation. Each starts at zero. A fair transfer goes from one to the other and then back. Each prepares the same local direction for the first event, so exactly one first route matches. Both pay 10 per miss, pay 1 per attempted mark and retain a mark with probability 3/4 independently. The two [receipt codes](ECHO_RECEIPT.md) differ in which outcome they mark. Reproduction is proportional to final balances, with no mutation in this comparison.

A pair has 22 maintenance units per round, 11 each while both accounts remain open. Negative settlement closes an account, with unpaid costs forfeited. A survivor keeps trading under the same fair marginal conditions with an outside counterpart. In a pooled pair the survivor receives 22 from the following round. In a private pair it receives 11 and the unused allocation lapses. No extra maintenance units enter a pair on closure. There is still an external supply and the outside counterpart is assumed available.

## Frequency dependence

The table gives expected final balance for the row type in a pooled pair, multiplied by 1024. The [Lean calculation](../lean/mathlib/Unification/Signalling/EchoPool.lean) counts four rounds of directions and mark survival outcomes.

| Row type | Match partner | Miss partner |
|---|---:|---:|
| Match | 17408 | 22974 |
| Miss | 17418 | 22939 |

Let x be the match fraction and t the probability that a pair is pooled, assigned independently of type. In private pairs the first column applies against either partner. The difference in expected balances, match minus miss in table units, is

    45 t (1−x) − 10.

The match code cannot fail in this parameter setting. A miss partner can fail, making more resources available. A match reader benefits slightly more than a miss reader from that opportunity. At t ≤ 2/9 the match code declines from any mixed start. Above it, the unique interior equilibrium is x = 1−2/(9t).

For positive two-by-two payoffs a,b,c,d in row order, selection sends the match-to-miss odds r to r(ar+b)/(cr+d). Lean verifies this map preserves strict order by cross multiplication. Thus the sign of the difference determines motion without overshooting the interior equilibrium. Monotone bounded iteration and continuity give convergence from any mixed start. Pure populations remain pure. This last limit argument is on paper.

## Removing the outside counterpart

Freeze both balances after the first closure, retaining the survivor's balance for reproduction. The exact payoff rows in units of 1/2048 are (34816,30515) and (34836,30506). The difference becomes 9−29x. Closing a partner now removes future income opportunities. Both conventions still invade when rare, but their ranking by equilibrium abundance reverses.

The [exact checker](../checks/verify_echo_pool.py) also tests all fourteen remaining four-entry codes as rare invaders. Each earns strictly less than the residents at either interior equilibrium against the resident mixture. This comparison keeps the first preparation fixed. It gives no global convergence claim for an arbitrary mixture of all sixteen codes. Changing the first match outcomes from opposite to independent or identical in fully pooled pairs raises the equilibrium match share to about 98.8% or 99.4% respectively. Those are controls for correlation between partners.

The [inherited route model](ECHO_ORIENTATION.md) lets populations evolve their first preparation.

**Thesis.** A convention can persist through the dependence of its economic value on other conventions in the population. The model assumes pairing, exchange and a settlement rule. It does not establish the history of any biological code.

```sh
python3 -B checks/verify_echo_pool.py
cd lean/mathlib
lake build Unification.Signalling.EchoPool
```
