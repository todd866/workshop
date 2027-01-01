# How much history does a receiver need when resources drift?

One old flag suffices in this symmetric exchange model. The key freedom is choosing **how to read the next transfer**. At a movement probability of 1/4 the earlier fixed reader has error 7/32. Choosing the route from the same remembered bit cuts that to 1/8. Even a reader with the full history of these flags cannot improve on it.

## What the reader can use

Keep the [continuous exchange](ECHO_CONTINUITY.md) in stationary operation. The two positions are initially independent and uniform. Between exchanges each unit independently changes sides with probability q. The gap does not advance the phase. During the exchange each unit crosses with probability 7/8 per tick for one or two ticks with equal probabilities. A flag reports whether the end position was 00. Each direction is freshly drawn and fair.

The reader may choose one reversing position from any history of past flags. The local trace copies the direction except at this position. Then the reader can use the trace, current flag and history to predict the direction. Past traces give no further information because the directions are independent fair bits. The reader gets no past direction labels, individual unit observations, payoff feedback or timing signals. It knows q. Choice of route is free and does not change the movement.

## Optimal policy

For q ≤ 1/2 choose 11 after a set flag and 00 otherwise. For q > 1/2 complement both coordinates of the chosen position. In either case simply follow the current trace. Write s = min(q,1−q). The minimum stationary error is

    s / 2.

A switch that almost always happens can be anticipated. History loses its value most completely at q = 1/2.

## Why a longer history cannot help

Swapping the two units leaves the position law and every flag unchanged. After any history ending in a blank flag the relative weights on 01, 10 and 11 therefore have the form x, x and y. A set flag fixes 00. This symmetry also holds for the entire stationary past by conditioning on successively longer finite histories.

For q ≤ 1/2, applying the gap to either case makes the position selected above a least likely position. For q > 1/2 first exchange the labels on both sides and use s. Let m be the smallest conditional probability among the four new positions.

The conditional law contains a component of mass m at each position. In that uniform component, even after observing today's flag, no position has conditional probability above half. The four flag likelihoods in units of 1/8192 are 2564, 1148, 1148 and 3332. Their complements give the same half-bound for a blank. The trace is fair at every position. Thus even a reader optimising separately at each observation must pay at least m error from this component alone. Choosing a least likely position and following the trace pays exactly m overall.

Averaging over the four equiprobable previous positions gives [s² + 2s(1−s) + s²]/4 = s/2. At q = 1/4, using the old flag to correct a fixed 00 route instead gives [1−(1−q)²]/2 = 7/32. The distinction is whether the record can steer the next observation.

## When alternation wins

The [alternating design](ECHO_RELATIVE.md) retains stationary error 1663/8192. Each gap preserves the joint uniform distribution of positions and phase. With equal upkeep, it beats the entire flag-history class exactly when

    1663/4096 < q < 2433/4096.

At either endpoint they tie. The comparison concerns this particular oscillator and readers restricted to anonymous histories. A device combining both information sources is a different competitor.

[Lean](../lean/mathlib/Unification/Signalling/EchoHistory.lean) checks symmetry preservation, the two position minima, the uniform component bound and the comparison arithmetic for integer weights. The conditioning argument and extension to real probabilities are on paper. The [exact checker](../checks/verify_echo_history.py) independently replaces each bit by a fair draw with probability 2s, complementing afterwards when needed. It checks 384 comparisons at each refresh count, covering every site and response table on the three symmetric prior components. Nonnegative mixtures extend the checks to all gap probabilities.

The [combined reader](ECHO_HYBRID.md) puts a price on access to both sources.

**Thesis.** The value of a record depends on what it can change. Giving a small record control over the next observation can remove the advantage of a much larger archive.

```sh
python3 -B checks/verify_echo_history.py
cd lean/mathlib
lake build Unification.Signalling.EchoHistory
```
