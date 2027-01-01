# Does pooling decide whether a second route spreads?

In the [four-contact contest](ROUTE_ENTRY.md), removing resource pooling leaves the weak-selection result intact. It shifts the strength of selection needed for a reversal. At an intermediate strength, two populations with the same mean resources and repair probabilities can move in opposite directions depending on how they distribute those resources among parents.

## Keep the individual outcome

A parent with realised net return R now reproduces with multiplier 1+gR. Use 0 < g ≤ 1 so even a missed packet leaves a positive multiplier. A connected parent passes on its offsets. Each offspring of a disconnected parent has equal chances of either parity. Keep the same independent donor assumption, inherited strategy, common rescaling, 14 rounds, packet value F = 184, fee 0.0002 and upkeep K = 0.001.

Conditional on capture, let r be the probability of connection, C the mean cost of attempts and messages, and J the mean of cost times the connection indicator. J is a joint moment. Replacing it by rC would erase the dependence being tested. The expected offspring contributions from connected and disconnected outcomes given capture are respectively

    P = r[1+g(F−K)] − gJ
    Q = (1−r)[1+g(F−K)] − g(C−J).

An odd parent always captures. An even parent misses with probability z and then contributes 1−gK offspring on average, split evenly between parities. Thus the unnormalised offspring matrix has columns

    odd parent     (P+Q/2, Q/2)
    even parent    (b, (1−z)P+b)  with b = [(1−z)Q+z(1−gK)]/2.

The column sums match those of the pooled model. Only the distribution of descendants across inherited arrangements changes.

## What moves the threshold?

Relative to full pooling, the first row gains gh and gk, and the second row loses the same amounts, where

    h = (rC−J)/2
    k = −(1−z)[h+zr(F−C)/2].

The second term in k matters. An even parent that misses the packet both loses reproductive resources and remixes its offsets. Pooling allows those remixing parents to contribute more descendants, some of which become odd.

Let t be the fraction of returns retained individually. Pool the rest within each strategy and parity class. Using the [previous notation and two-step test](ROUTE_ENTRY.md), the sign governing entry from any positive initial presence of both strategies is the sign of

    α + g[β + t((w−v)h + (u−w)k)].

The terms quadratic in t cancel exactly. For both tested laws the coefficient of g stays positive but falls as t increases. The original environment favours two routes throughout. In the adjusted environment the critical g increases from about 0.0000935892 with full pooling to 0.000172086 without pooling. Below the critical value the strategy declines, above it the strategy spreads.

At g = 1/8000 the strategy spreads when the **pooled** fraction exceeds about 44.91% and declines below it. This is a conditional threshold for a supplied sharing rule. The comparison does not model the evolution of sharing or finite-population extinction.

## Verification and biological use

[Lean](../lean/mathlib/Unification/Signalling/IndividualEntry.lean) checks the realised offspring accounting, redistribution correction and crossover identity for arbitrary sharing fractions. The [exact replay](../checks/verify_individual_entry.py) computes J backwards from the terminal states. A failed transfer sends four copies without a receipt. This fixes mean message cost on delivered transfers by subtraction. The backwards connection probability agrees exactly with the existing forward calculation. The numerical thresholds use rational arithmetic, with rounded values above.

    (cd lean/mathlib && lake build Unification.Signalling.IndividualEntry)
    python3 -B checks/verify_individual_entry.py

To distinguish the mechanisms, follow the same groups across resource capture, contact repair and reproduction. Mean reproductive output by parental class is insufficient. The missing observation is how many descendants came from parents whose contacts stayed together.
