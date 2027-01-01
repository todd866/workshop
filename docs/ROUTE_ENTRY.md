# Can a repair strategy spread before the population settles?

Yes, under a specific inheritance rule. In the [two environments with identical three-slot statistics](ROUTE_DIVERSITY.md), weak selection favours maintaining two routes in only one environment. Stronger selection favours maintenance in both. The difference comes from how reproduction changes the mix of inherited arrangements.

## Keep the same physical returns

Start with the [four-member ring](CAPTURE_BOND.md). An odd offset pattern captures a packet with certainty. An even pattern captures with probability 1−z. Each parent passes on its route policy. Offsets survive together if the group connects, otherwise its offspring have equal chances of either parity. Use fresh independent donors uniform within parity, as in the earlier partial exchange model.

Compare the alternating two-route strategy with free mixing without maintenance. Keep the earlier 14 rounds, packet value 184, fee 0.0002 per message, upkeep K = 0.001, and receipts on the first two slots. Let r be the chance of connection given capture and V the packet value left after mean repair and message costs. Net resources per parent in the three classes are

    u = V−K                 odd
    v = (1−z)V−K            even
    w = 184(1−z/2)          free mixing.

Parents pool resources within each strategy and parity class. Every parent in a class has the same offspring multiplier 1 + g times its net return, meaning 1+gu, 1+gv or 1+gw. This assumption separates individual repair outcomes from offspring count within a class. The free-mixing population stays balanced by construction. All offspring compete by common proportional rescaling. There is no bonus for using either strategy.

## An entry criterion from any starting mix

Put A = (1+r)/2 and B = [1−(1−z)r]/2. They are the chances of producing odd offspring from odd and even parents respectively. Before rescaling, the two-route counts (x,y) update by the matrix

    a = A(1+gu)       b = B(1+gv)
    c = (1−A)(1+gu)   d = (1−B)(1+gv).

The free-mixing multiplier is L = 1+gw. In both examples v < w < u, so L > d. Define weighted abundance M = (L−d)x + by. With D = (a−L)(L−d)+bc, two steps give

    M₂ − L² M = D [(a+L)x + by].

The bracket divided by M lies between the two positive numbers 1 and (a+L)/(L−d). Thus positive D gives a uniform multiplicative gain relative to free mixing every two steps. Negative D gives a uniform loss. Weighted and ordinary abundance differ by bounded positive factors, so the two-route share tends to one or zero respectively from any nonzero starting quantity of each strategy. Intermediate steps preserve the limit because both class multipliers are positive and finite. At D = 0 the weighted ratio stays constant each step. Common population rescaling cancels throughout.

## What flips the result?

For positive g the sign is that of α + gβ where

    α = B(u−w) + (1−A)(v−w)
    β = (Au−w)[w−(1−B)v] + B(1−A)uv.

The earlier stationary surplus is exactly α/(B+1−A). It predicts entry under sufficiently weak selection when nonzero. The second coefficient captures the effect of differential reproduction on the composition of the next generation.

| Four-slot failure law | α | β | Outcome for the two-route strategy |
| --- | ---: | ---: | --- |
| Original | +0.000008398 | 0.0420411 | Spreads for every g > 0 |
| Adjusted | −0.000003740 | 0.0399617 | Spreads above g ≈ 0.0000935892, declines below |

The cutoff in the second row is exactly −α/β in these units. At g = 0 there is no differential reproduction. No agent estimates joint failure probabilities. The two strategies and their inheritance are supplied. The calculation explains sorting of existing variants and leaves their origin open. With individual rather than class-pooled reproduction, the association between repair success and offspring count must also be modelled.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/RouteEntry.lean) checks recovery of the earlier neutral update, the one- and two-step identities and the crossover polynomial. The limit argument is analytic. The [exact replay](../checks/verify_route_entry.py) derives both sets of coefficients from the bond and delivery models and checks the two extreme starting compositions.

    (cd lean/mathlib && lake build Unification.Signalling.RouteEntry)
    python3 -B checks/verify_route_entry.py

For a biological comparison, follow descendants as well as repair success. A fixed mixture can give the wrong prediction about persistence when groups that capture more resources also contribute more descendants.
