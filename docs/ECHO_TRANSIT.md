# When does moving a resource make a clock worth maintaining?

Two conserved units can make the [upstream flag](ECHO_REOPEN.md) valuable at two ticks and misleading at one or three. If the delay varies, a reader can benefit from knowing which delay occurred. Its maximum saving gives a price ceiling for this timing information.

## A physical source of the joint distribution

Each of two distinguishable units occupies one of two sides. Initially their positions are independent and fair. At each tick each unit independently crosses with probability p. Given the crossing choices the update is a permutation that undoes itself on repetition. The model conserves both units. It does not account for the cost of producing or retaining the crossing choices.

Let H be the independent fair direction bit from the exchange. The initial positions route H to a binary local trace X. Require reversible routing for each fixed configuration and accuracy 3/4. Every permutation of a bit either preserves or reverses it, so exactly one of the four configurations must reverse H. Call it A. After k ticks, the upstream flag U signals a specified configuration B. The receiver sees X and U, never H or the crossing choices.

Write z = (1−2p)^k. The probability that one unit finishes on its initial side is (1+z)/2. To see this, count histories ending on the same and opposite sides. Their sum grows by the total weight of the two choices and their difference by the stay weight minus the crossing weight. If A and B differ in d positions, independence gives

    t = P(X ≠ H and U = 1) = (1+z)^(2−d) (1−z)^d / 16.

Every pair among H, X and U has the same distribution for all placements and delays. With one position different, t ≤ 1/16, so the flag never warrants reversing X. With A = B, reversal on a flag is cheaper precisely when (1+z)² > 2. Thus conservation alone is insufficient. The routing assumption and which configuration the flag registers both matter.

## Changing the delay changes the population

Use A = B and p = 7/8. Keep the earlier budget, all sixteen possible response tables and the 1% probability per edit. Each exchange starts afresh. These bounds hold from every starting mixture in the deterministic population.

| Ticks | t | Majority after at most this many generations |
|---:|---:|---|
| 1 | 1/256 | Closed by 83 |
| 2 | 625/4096 | Open by 80 |
| 3 | 1369/65536 | Closed by 81 |
| 4 | 113569/1048576 | Closed by 106 |

At two ticks the best joint rule remains below half after generation 27 despite the eventual open majority. In a slower exchange with p = 1/16 and a one-tick delay, that rule exceeds half by generation 91.

## An upper price for timing

Now draw one or two ticks independently with equal probability at p = 7/8. Without a delay label the average t is 641/8192. The best reader copies X and closed gates exceed half by generation 85. More generally, unlabelled two-tick exchanges must exceed 496/609 of the mixture before flagged reversal pays.

Suppose a binary delay label is independently wrong with probability e at either delay, with 0 ≤ e ≤ 1/2. When flagged, the signed advantage of reversing X in units of 10/4096 per exchange is −992 at one tick and +226 at two. A report of one tick never justifies reversal. Reversing only on a flag and a report of two ticks gives half the weighted sum of +226 with weight 1−e and −992 with weight e. The best achievable saving over ignoring the clock is therefore

    max(0, 10 (113−609e) / 4096).

A perfect label is worth about 0.276 resource units per exchange. At or above 113/609 error, even a free label gives no improvement. These are decision values under the specified charges. They do not establish a heat cost or the evolution of a clock.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoTransit.lean) checks binary routing, history counts, configuration weights, two placement comparisons, the four example path counts and the timing inequalities. The [exact checker](../checks/verify_echo_transit.py) propagates all four configurations and compares the resulting joint laws to the earlier model across 1,296 settings plus a slow-crossing control. It checks the population bounds and optimises decisions at five label error rates. The independence argument and general optimal timing calculation are on paper.

The [inherited timer](ECHO_TIMER.md) lets a receiver pay for a binary state and evolve its update and response tables.

**Thesis.** A reversible movement can give a reader an economic reason to distinguish delays. The useful timing distinction depends on the physical coupling and the receiver's task.

```sh
python3 -B checks/verify_echo_transit.py
cd lean/mathlib
lake build Unification.Signalling.EchoTransit
```
