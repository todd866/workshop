# Can limited storage select a common clock of completed work?

[Lean](ClockKit.lean) · [Exact checks](clock_kit.py) · [Independent contacts](CLOCK_HANDSHAKE.md)

Once the ports deliver reliably, let each neighbour supply a distinct
complementary input. On a tree a range of costs favours bounded differences
in completed work even against competitors with foreknowledge. A triangle
exposes an exception. A single locally wasteful contact establishes a
persistent circulation that increases long-run useful throughput.

## A local production rule

Use a connected finite graph with m positive-cost links. A contact on a
link can be skipped free or run at cost c for both outputs together. Each
endpoint can keep one unit specific to that link if its unit slot is empty.
The cost is the same if only one output is kept. Count a unit of value per
input incorporated into finished work. A site consumes one unit from every
incident link as soon as it can, yielding its degree in value and one
completed record. Start empty. Store capacity, complementarity, a common
cost for both outputs and the externally available contact sequence are
assumptions. No payoff refers to the count differences.

Let Aᵢₑ count retained inputs. Completed records Rᵢ equal the minimum
incident count. Every Aᵢₑ is Rᵢ or Rᵢ+1. The joint rule runs exactly when
both ends have room. Its counts Gₑ are identical at the two ends, so
neighbours differ by at most one record and distant sites by at most their
graph distance. Every link at the current global minimum count has room
at both ends. If every link recurs, the minimum rises without bound. This
gives an ongoing ordinal reference without comparing clocks or waiting for
every neighbour to post an offer. It supplies neither elapsed duration
nor the order of the contact opportunities.

## Competing against arbitrary choices

The joint rule maximises each Gₑ among all policies retaining only pairs,
on any graph. Induct on contacts. When the rule blocks at an endpoint,
some neighbouring link is one behind there. A competitor with room must
have its current count no greater than that neighbouring count. Hence even
after running it cannot pass the blocked count.

Now allow individual outputs to be discarded. On a tree let Jₑ count
paired deliveries and S count all single deliveries under a competitor.
For each single delivery remove its edge conceptually and give one credit
to every vertex on the receiving side. Write uᵢ for accumulated credit,
and aᵢₑ for singles on e retained at i. Across e=ij,

    uᵢ − uⱼ = aᵢₑ − aⱼₑ.

Only that edge's cuts separate its endpoints. Inductively
Jₑ + aᵢₑ ≤ Gₑ + uᵢ. A single gives the receiving endpoint the needed
credit. A paired delivery while the joint rule blocks satisfies the bound
at the blocking endpoint by the one-behind argument using that site's
credit on both links. The displayed identity transfers it to the other
end. Thus Jₑ ≤ Gₑ + S − aᵢₑ − aⱼₑ, since no single on e itself contributes
to uᵢ − aᵢₑ. Summing gives J ≤ G + (m−1)S.

For 2−1/m < c < 2 put ε=mc−(2m−1)>0. The competitor's net completed
value minus the joint rule's is at most

    (2−c)(J−G) + (1−c)S + 2m ≤ 2m − ε S.

At most 2m units can remain in the joint rule's slots. Running with no
retained outputs only worsens the comparison. Every policy keeping up
at every prefix within fixed deficit B therefore makes at most
(2m+B)/ε single deliveries in total. Its neighbouring record counts
stay within one plus that bound. Matching only the asymptotic average
excludes a positive density of singles but allows sparse exceptions.
Progress also needs recurring opportunities and a meaningful cumulative
payoff comparison. The sufficient cost interval shrinks as the tree grows.

## What one loop changes

Take a triangle with clockwise edges 0,1,2 and repeat 001122. At vertex
i let xᵢ be outgoing minus incoming inventory. A paired delivery on i
increments xᵢ and decrements xᵢ₊₁. Each coordinate stays in [−1,1].
Paired deliveries conserve their sum, including through consumption.

| Rule | First six contacts | Subsequent paired deliveries per six |
|---|---|---|
| Require both slots | Four pairs, ending at (−1,0,1) | Four and five alternately |
| Keep each available output | Four pairs and one single, ending at (−1,1,1) | Six forever |

At contact four only the clockwise tail has room. Keeping that unit
changes the sum from zero to one. No further unilateral delivery occurs.
From then on the second rule attains the maximum possible net yield
2−c per contact in the limit for 1<c<2. Every strictly paired rule is
bounded above by three quarters of that value by paired dominance. The
single has negative immediate net yield even crediting the retained unit,
yet unlocks a strictly better recurring pattern. No rule needs to count
to four. The repeating contact word is supplied. This example does not
establish the same gain for irregular contacts.

Both triangle runs retain bounded record skew. The counterexample concerns
the optimality of forbidding every single delivery. It distinguishes
keeping a common count from preserving the initial circulation.

## Verification

Lean checks local induction inequalities, credit transfer, skew along a
path, payoff arithmetic and the triangle transitions. The tree credit
construction and limiting arguments are analytical. Run python3 -B
clock_kit.py for all contact and admission choices through seven contacts
on a four-site path and star, merging identical count states. It checks
31,452 and 26,288 layer states respectively, plus both triangle trajectories.
