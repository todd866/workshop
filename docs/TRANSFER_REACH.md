# How far must a repair signal travel?

With 115 families, perfect coverage and pairwise independent fair shocks require some input to influence at least 58 outputs. This rules out a rapid response confined to a small neighbourhood when inputs start independently. A ring can nevertheless generate the required joint law by passing messages between neighbours.

## Why 58?

The [repair bound](TRANSFER_MUTUAL.md) forces the total signed shock to be either −1 or 115. Both have positive probability. Changing one sign changes the sum by at most two.

Take two independent draws of the inputs. Replace the coordinates of the first by those of the second one at a time. For finitely many independent inputs each intermediate vector has the original distribution. With probability one all intermediate totals are allowed. There is positive probability of starting at −1 and finishing at 115. At least one coordinate change then moves the total by 116 and changes at least 58 signs. This is a worst-case influence requirement. It says nothing about how often a particular input matters.

Include every random choice among the initial inputs, located where it is used. On a fixed ring with synchronous nearest-neighbour messages, an input can reach at most 2t+1 sites in t rounds by induction. At least 29 rounds are necessary, even with unrestricted message size. Pre-existing correlated inputs or a common broadcast bypass this initial locality assumption.

## A local construction

Use n = 2m+1 family sites and one extra marker site in a directed ring. Give each an independent priority from the same continuous law. Each site sends its priority and a marker flag one hop per round, forwarding the packet received in the previous round. A family keeps its own priority, the largest priority seen and its flag, and one sign initially negative.

1. On receiving a smaller family priority, reverse the sign.
2. Update the largest priority and its flag on each arrival.
3. After n hops, report a positive sign if the largest priority belongs to the marker. Otherwise report the accumulated sign.

Each family has then seen every other priority exactly once. In increasing order of family priority the signs alternate, starting negative. There are m positive signs and m+1 negative ones unless the marker wins. The relative order of family priorities is uniform even conditional on the marker losing.

Why a single marker? If the probability of overriding the alternating signs is p, fairness requires p(2m+1)+(1−p)m = (2m+1)/2. Thus p = 1/(2m+2), exactly the chance that the marker ranks first. A specified pair is positive with probability

    [1 + m(m−1)/(n−1)]/(n+1) = 1/4.

The individual and pair constraints therefore hold, and the two totals always pay. This generates the endpoint of the [distributional descent](TRANSFER_EXCHANGE.md) directly. It does not implement the intermediate changes.

## What does the construction cost?

For 115 families the construction uses 116 nodes, 115 rounds and 13,340 one-hop packet transmissions. It assumes a ring, a stopping time, comparisons of distinct priorities and an override rule. Exact continuous priorities are an idealisation. The algorithm supplies the common event through propagation. It assumes that the repair deviations can respond to the resulting signs.

Stopping one hop early sometimes leaves the group unable to pay. Exhaustive enumeration of priority orders gives the following counts.

| Families | Orders | Shortfalls after full circulation | Shortfalls one hop early |
|---:|---:|---:|---:|
| 3 | 24 | 0 | 2 |
| 5 | 720 | 0 | 85 |
| 7 | 40,320 | 0 | 6,889 |

At 115 families, changing only the marker from smallest to largest flips exactly 58 signs. This example does not establish that 29 rounds suffice.

The [deadline model](TRANSFER_DEADLINE.md) samples the same patterns with finite messages and a variable bit count.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferReach.lean) checks the support-path obstruction using the earlier finite moment theorem, the ring arithmetic, the alternating sum and the fairness equations. The independent resampling argument, propagation bound and permutation reasoning are on paper. The [exact check](../checks/verify_transfer_reach.py) simulates individual packets, checks every pair table for the three small sizes and tests the 115-family marker change.

    python3 -B checks/verify_transfer_reach.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferReach.lean

**Thesis.** A joint constraint that no pair reveals can still demand coordination across much of the population. Short-range interactions suffice here only because their effects travel. How the comparison and override rules arise remains open.
