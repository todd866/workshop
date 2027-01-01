# Can joint resource movement change which memory rule spreads?

Each of two resources changes position with probability 5/16 before the receiver starts using its inherited bit. Moving them independently favours a receiver that copies every flag. Moving them together favours one that resets only on the flag. Both receivers improve when movement becomes more coordinated.

## What changes?

Begin with a stationary exchange by the resident copier. It writes zero at position 00 and one otherwise. Both contestants inherit that relation. Before the first ordinary gap, relocate the resources once by flipping their two position bits with a random mask independent of the previous exchange. Each flips with probability p. Both flip with probability j. This gives mask probabilities

    (1 − 2p + j, p − j, p − j, j).

The [context model](ECHO_CONTEXT.md) then runs unchanged at ordinary gap probability 13/32. Controllers, free writes, marginal movement and bit frequency stay fixed across the comparison. Only the dependence between the two initial movements varies. The previous position is uniform, so each mask produces exactly the corresponding deterministic starting relation in that model.

## A small reversal

Score a uniformly chosen decision from two exchanges. Lower error wins more often under the [pair contest](ECHO_RESET_INVASION.md).

| Initial movement at p = 5/16 | Both move | Copier error | Selective reset error |
|---|---:|---:|---:|
| Never together | 0 | 0.19205156 | 0.19206438 |
| Independent | 25/256 | 0.19203773 | 0.19204221 |
| Always together when moving | 5/16 | 0.19200730 | 0.19199343 |

The difference in cumulative errors, copier minus selective reset, multiplied by 2⁴¹ is

    1771693299 − 5849903052 p + 375737292 j.

At p = 5/16 the selective rule wins above j = 25067291/166994352. Equivalently, use a single common movement coin in a fraction r of contests and independent coins otherwise, each with bias p. Then j = p² + r p(1−p). The switch occurs at r = 140147981/574043085, about 24.41%. This is also the correlation coefficient of the two binary movements. The absolute differences are small enough that extra costs could change the ranking.

## Why the direction persists

Raising j shifts equal probability from the two middle masks to the near and far masks. The change per unit of j in cumulative advantage is therefore the near value minus twice the middle value plus the far value. [Lean](../lean/mathlib/Unification/Signalling/EchoRelocation.lean) proves this quantity stays strictly positive at every horizon of at least two exchanges using the earlier recurrence. That gives monotonicity for every feasible marginal p. A reversal requires the feasible interval to straddle zero.

For the copier the first error changes by −622854144/2⁴¹ per unit of j. Its first write restores the same joint law for all masks. All later copier errors are therefore unchanged. The selective rule gains even more in absolute accuracy. The [exact checker](../checks/verify_echo_relocation.py) verifies the resident calculation, the two-exchange tie and the three comparisons directly from the exchange kernel.

Run `python3 -B checks/verify_echo_relocation.py` at the root and `lake build Unification.Signalling.EchoRelocation` in `lean/mathlib`.

The [gate comparison](ECHO_GATES.md) derives the movement law from shared routes with and without exclusion.

**Thesis.** A receiver can benefit from relationships in resource movement that separate movement counts miss. A shared external disturbance suffices here. Observing the benefit alone would give no reason to infer cooperation or intentional communication.
