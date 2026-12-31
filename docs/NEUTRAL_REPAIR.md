# Can a group keep its organisation while individual roles change?

A six-link ring stuck at 101010 under [strict improvement](ASYNC_ROLES.md) can reach one mismatch if sites may move a mismatch along the ring. The connected pattern persists thereafter, even as the identity of the unused link changes.

## Local rule

A 1 marks a mismatch. Flip the local phase whenever the incoming link is mismatched. This toggles the incoming and outgoing links, so 10 becomes 01 and 11 becomes 00. A 0 on the incoming link prevents action. The rule assumes a consistent orientation and the ability to inspect the incoming link. Neutral means unchanged mismatch count. It says nothing about heat or resource consumption. Directed transport alone suffices, so the example gives no necessity argument for microscopic reversibility.

## Which starts work?

Take any ring of n ≥ 3 links with an odd number of mismatches. Visit sites in the direction of travel, omitting the last site. Each visit leaves the incoming link clear. No later visit in the sweep touches it. The last link carries the original parity. [Lean](../lean/mathlib/Unification/Signalling/NeutralRepair.lean) proves parity and nonincrease for arbitrary allowed steps on the cut path and constructs a route with at most n−1 flips to a single mismatch (`connected`). The sweep is a witness. A random scheduler need not know the order.

With independent uniform site draws, each block of n−1 draws has probability at least n^(-(n−1)) of completing the sweep. Thus the mean waiting time is finite and the chance of never reaching one mismatch is zero. Every further update preserves the count of one, but the mismatch advances with probability 1/n per draw.

## What does random timing cost?

This is the directed annihilating walk of [Kiefer et al., On Stabilization in Herman’s Algorithm](https://people.mpi-sws.org/~joel/publications/herman11.pdf), expressed here on mismatch bits. The gap argument works for either ring size parity when the initial count is odd.

For three mismatches with positive consecutive gaps a,b,c summing to n, let V = abc and set V = 0 after collision. A hop transfers one unit from one gap to its neighbour. Lean checks the three-hop algebra (`drift`). Summing V after each of the n possible site draws gives nV−n. Consequently the mean number of draws to reach one mismatch is exactly **abc**. To see this, stop at collision or after t draws. Summing the expected decreases gives initial V minus expected remaining V as the expected stopped duration. The remaining term tends to zero by boundedness and the sweep bound. The probability argument is on paper.

If each site has an independent Poisson clock of rate λ > 0, the mean time to organise is abc/(nλ). Mean time until the next role change once organised is 1/λ. Their ratio is **abc/n**, independent of clock speed. At equal spacing on 6, 12 and 24 links this ratio is 4/3, 16/3 and 64/3. Speeding up all sites cannot independently buy rapid assembly and long individual tenure.

## Biological reading

A group might maintain a connected set of repair opportunities despite continual turnover of the particular contacts assigned to repair. A measurement tracking one contact could then underestimate collective persistence. This model counts enabled contacts. It does not establish that a physical bond forms before the assignment moves, or that biological groups use this rule.

## Reproduction

    (cd lean/mathlib && lake build Unification.Signalling.NeutralRepair)
    python3 -B checks/verify_neutral_repair.py

The [check](../checks/verify_neutral_repair.py) runs the sweep on every binary word for sizes 3 through 16, checks single-mismatch motion, and verifies the mean-time recurrence against cyclic site updates on every three-mismatch arrangement through size 24.
