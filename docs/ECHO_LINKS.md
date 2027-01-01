# Can selection disconnect an unused input?

Allow each of six connections in the [response code](ECHO_ENCODING.md) to change independently. A majority ends up disconnecting the first input beyond the receiver's capacity, even though connections are free. That boundary moves when the selected size changes.

## A receiver with a movable boundary

As in the [storage model](ECHO_STOCK.md), an individual has zero to six sites and prepares for the return of a resource transfer. It observes the number k of full sites. Seven response bits b and six link bits g determine the action at each count.

    a₆ = b₆
    aₖ = bₖ XOR (gₖ AND aₖ₊₁)    for k from 5 down to 0

A zero link stops the influence of higher counts. All links off gives direct storage and all on gives cumulative storage. Every link pattern permits all 128 response tables. There is no reward for opening or closing a link.

Each of fifteen possible edits has probability u. An offspring gains or loses a site, flips one response bit or flips one link. At a size boundary an attempted exit leaves size unchanged. With the remaining probability 1−15u the offspring copies exactly. The 57,344 types reproduce in proportion to expected unspent resources under independent traces.

| u per edit | Equilibrium size | Joint share with the next link closed |
|---|---|---|
| 0.0001 | Over 98% have five sites | Over 57% have five sites and g₅ = 0 |
| 0.001 | Over 89% have three sites | Over 56% have three sites and g₃ = 0 |

Each percentage is a lower bound on the entire population. For example, a three-site receiver cannot encounter four full sites, but its response to four can influence what it does at three. Closing g₃ prevents all such influence. The result concerns one boundary link. It leaves the other links free.

## Why can a free link be lost?

Isolate one connection and one upstream bit. Hold the local response bit at the correct action. Only the combination of an open connection and an active upstream bit reverses that action. Assign that error a relative return q between zero and one. All three other configurations earn one. Each switch flips with probability u between zero and one half, exclusively. Write s = 1−2u for the probability of no edit.

Let a,b,c,d be equilibrium shares for closed/quiet, closed/active, open/quiet and open/active respectively. With mean return λ, the two diagonal pairs receive equal mutation inflows within each pair.

    λa = sa + u(b+c)        λd = sqd + u(b+c)
    λb = sb + u(a+qd)       λc = sc + u(a+qd)

Subtracting gives

    (λ−s) [(a+b)−(c+d)] = s(1−q)d.

All shares are positive when 0 < q ≤ 1 and 0 < u < 1/2. The first equation gives λ > s. Thus closed connections have a majority for q < 1 and exactly half for q = 1. The calculation isolates a mechanism. The full model lets the local response mutate too and derives the returns from exchange.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoLinks.lean) proves that every desired response list can be realised with specified links, identifies silent edits and derives the two-switch equilibrium comparison. The [integer checker](../checks/verify_echo_links.py) verifies all 64 code maps, including both endpoints, and certifies all four bounds using the [averaging argument](ECHO_WIRING.md).

For each size the checker searches for a nonnegative test f supported on its best types. It verifies Tf ≥ Lf on that support and uses nonnegativity elsewhere. The equilibrium average of f is positive. A second test verifies the share inequality on every parent column. The search steps need no accuracy assumption. Positive returns, single edits connecting all types and positive copying probability give convergence from any starting mixture by Perron–Frobenius. This last step is on paper.

The [changing exchange model](ECHO_REOPEN.md) asks when an upstream trace becomes worth reading again.

**Thesis.** An economic reason to maintain a boundary can arise from how a receiver transmits errors. The model supplies the possible connections and their inheritance. It does not explain their material origin.

```sh
python3 -B checks/verify_echo_links.py
cd lean/mathlib
lake build Unification.Signalling.EchoLinks
```
