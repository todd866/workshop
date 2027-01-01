# Can alternating ports form a shared clock without an encounter schedule?

[Lean](KitPhaseCut.lean) · [Exact graph checks](kit_phase_cut.py) · [Kit inventory](CLOCK_KIT.md) · [Earlier selection contest](KIT_RULES.md)

Two-phase ports can settle a phase mismatch with a single unilateral
move and thereafter exchange in pairs. The local rule below permits
concurrent adjustment and exchange. All maximal forward runs reach the
same finite target. The cost comparison also allows backwards moves.

## Static substrate

On a finite connected simple graph with at least two vertices, put a
nonnegative integer x on every end of every edge. At a vertex any two
incident x values differ by at most one. Their minimum counts completed
kits. The remainders are one-slot inventories. At a clean boundary all
ends at v equal its record R(v). Begin at zero.

Each end flips sign per receipt. On edge uv let b be 0 if the initial
signs agree and 1 if they differ. A contact can increment either end,
or both when their current signs agree, provided the resulting inventory
is legal. Include every reverse edge in the configuration graph. The
single and paired labelled changes invert by subtraction. This gives
a reversible relation, with no deterministic choice of next move.
Count one unit of contact capacity in either direction. No time
coordinate or probability on paths is needed for graph distance.

## A tight price on every graph

For clean targets a,b' on the ends of an edge with mismatch bit b,
the minimum number of contacts on that edge is

    max(a,b') + 1[b=1 and a=b'>0].

The busier end proves the first term. If equal positive targets were
reached in exactly a contacts, every move would advance both ends.
An initial mismatch forbids the first such move, even allowing reversals.

All edge minima are simultaneously attainable. Rank vertices by target
then break ties arbitrarily. Orient each edge from higher rank to lower.
Aligned edges pair equal receipt numbers then deliver any surplus singly.
On mismatched edges deliver the leader's first receipt alone, then pair
its kth with the follower's (k−1)st when available. Finish any surplus
singly, including the follower's last receipt for equal positive targets.

For existence, group actions by leader receipt k, assigning the final
unpaired follower receipt to k = a+1 for leader target a. Within each
layer process mismatched edges in descending leader rank, then aligned
edges. Before a vertex takes its kth receipt, every other port there has
reached at least k−1. Incoming mismatched edges supply that prerequisite
earlier in the same layer, outgoing ones and aligned edges supplied it
in preceding layers. A follower taking receipt k−1 has its prerequisites
from preceding layers. This proves feasibility. The ordering constructs
one shortest path and is unnecessary for the local rule below.

## What efficiency forces

Waste is twice the number of contacts minus the total useful receipts
at a clean target. It counts unused end capacity on forward paths.
This accounting is a model objective, with no claim about heat.
At minimum contact count it equals

    sum over edges of |R(u)−R(v)| + 2 times the number of initially
    mismatched edges with equal positive end targets.

The first sum counts all crossings of integer level cuts. If the range
of records is D and every separating cut has at least c edges, waste
is at least cD. Apply the Lean cut lemma after subtracting the minimum.

Allow any positive clean targets. Write B for the number of mismatched
edges. For each edge the waste is at least its mismatch bit plus one
if the target parities fail to XOR to that bit. This bound is attained
for any parity assignment by choosing records in two consecutive positive
levels. Hence minimum waste is B plus the minimum number of inconsistent
parity constraints. An odd triangle of three mismatches costs four.
An even cycle of four mismatches also costs four, with no inconsistent
constraint. This optimisation allows variable output. Requiring all
records equal instead costs 2B at any positive common target.

## From local signs to a common order

Suppose each vertex starts all its ports at its own bit s(v). Then
the mismatch constraints are consistent. Every minimum-waste positive
clean endpoint has identical final signs across the connected graph
and adjacent record differences at most one. The endpoint need not be
unique. Here is a way to attain the minimum for any depth d ≥ 1.

* If signs differ, advance the end showing one.
* If equal, advance both.
* Permit only legal moves, stopping each end at d+s(v).

The common depth is a finite test boundary. No rule checks which other
links have acted. An unequal edge is still untouched, so its one end
can always advance from zero. Once aligned it stays aligned. Subtract
s(v) from each end count. On aligned edges the two resulting heights
coincide, including height −1 on an untouched edge joining two ones.
Once all edges are aligned, a minimum-height edge below d can always
advance. At either vertex the other heights lie between that minimum
and one more. Thus the only terminal state is the target, and every
forward move strictly increases a bounded sum. All maximal runs finish.
The cost is one solo per original mismatch. The choice of sign one as
leader breaks a symmetry. Exchanging the sign labels gives a dual rule.

Remove the caps. No untouched mismatch can persist along an infinite
forward run. A frozen end bounds all other ends there by the slot rule,
then the bound propagates through the network since opposite ends
differ by at most one. This would bound the sum of all counts. The same
argument forces every edge to advance without bound. After adjustment,
adjacent edges' heights differ by at most one. To advance an edge from
height k to k+1 all neighbouring edges must have reached k. This gives
local prerequisites and recurring counts without an imposed ordering
of encounters. Disjoint enabled changes commute. There is no assertion
of simultaneous physical ticks or a unique total order.

## Scope and checks

The forward restriction supplies direction. Unrestricted backtracking
can repeat one move and its inverse forever. The pair gate, common
sign convention, empty boundary and resource objective remain premises.
The previous random-contact frequency threshold cannot be imported
into this game. Selection of this rule under an endogenous contact
process, including its resource source, remains open.

Lean checks 13 steps in the cost, parity, cut and local update arguments.
The graph construction and progress proof are analytical. Python compares
4,344 clean targets with shortest paths in reversible boxes containing
221,768 states across mismatch assignments, with one extra level allowed.
It separately checks every reachable forward state across 6,903 cases
on a triangle, square, star and complete four-vertex graph. The analytical
lower bound covers excursions beyond the finite boxes.
