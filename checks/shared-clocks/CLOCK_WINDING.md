# Can a shared clock survive without common rounds?

[Lean](ClockWinding.lean) · [Checks](clock_winding.py) · [Finite stores](CLOCK_SEAM.md)

Replace the synchronous passage in the two-store model by local permissions.
Every neighbour pair shares fresh random kicks. That alone can leave the
entire phase history statistically independent. A single integer decides
whether there is a predictable collective rhythm.

## Local encounters

Use an n-cycle, n ≥ 3. Each edge has one permission pointing to one end.
Only a site with both permissions can fire. It returns both to its neighbours.
Undo at a source by taking the inverse transition. The underlying edges
between configurations may be read in either direction. Calling one
direction forward specifies a polarity. There is no choice of first site,
duration, global step counter or common round gate.

Write c_i=1 when the permission on edge i from i to i+1 points clockwise.
A firing exchanges 10 for 01 on the adjacent edges. Thus K = sum c_i is
conserved. The two uniform orientations are dead. Otherwise some 10 exists
after every finite prefix. Along each edge the endpoints strictly alternate.
Neighbouring event counts differ by at most one. Every infinite forward
schedule serves every site, since one fires infinitely often and propagates
that property to its neighbours. Simultaneously enabled sites have disjoint
edges and commute. Repeated reversals are excluded from this progress claim.

Independently fix one producer per edge, p_i=1 for the clockwise producer
(site i sending to i+1). At its firing it uses a fresh fair bit and places
it on the edge. The consumer uses that same bit at its next firing. A
permission initially at a consumer carries a fresh pending bit. Bits on
different edges and at different productions are independent. A site XORs
both incident bits and its own drift bit into its binary phase. Keep spent
bits and input positions so a local step can be inverted. Distinct initial
phases are allowed, with independent fair phases for the distribution claim.
The randomness is supplied through local tapes.

## A matching rule that needs no timestamps

Number each site's events from one for the proof only. If i uses an edge
bit at its kth event then i+1 uses it at event k+s_i, where

    s_i = c_i + p_i − 1.

If the producer fires first the indices agree. If the consumer fires first
it uses the pending bit and is one ahead. Index zero denotes the missing
partner of that initial bit. The four cases require only local alternation.
Put h_0=0 and h_i equal to the sum of preceding offsets. One circuit changes
the original index by

    W = sum s_i = K + sum p_i − n.

This integer survives every local firing. Moving a site's numbering origin
adds and subtracts equal offsets on the adjacent edges.

For W=0 group the phase just after event k+h_i at each site, once all
indices are positive. The XOR of that row changes by the XOR D of the
drifts at every next row. Each random bit enters twice. For D=1 the sign
alternates and for D=0 it stays fixed. Each row brings n−1 independent
private random increments by the paired-ring argument. Every proper subset
has independent fair phase records, including across arbitrarily many rows.

A reader can accumulate this XOR along a path cutting any one edge. At each
join pair the two streams in order of shared packets, skipping the pending
unmatched end and forwarding the partial XOR. No random bit value is used
as an identifier. A join knows which event produced or consumed the same
packet by edge order. Equivalently, merge ordered partial rows by their
boundary events, discarding leading entries with missing predecessors.
The path through i emits when every site j on it has reached k+h_j.
With eager forwarding, if N_j events have arrived, the last complete index
is min_j(N_j−h_j) once past startup. The spread of these adjusted counts
is at most twice the path length by the neighbour bounds. Thus finite
queues suffice for each fixed ring. This assumes reliable ordered delivery
and enough local processing between arrivals. Arbitrary message stalls
need backpressure. The read cut is an output port, with no authority over
site firing. Other cuts recover the same rows up to index translation.

## Why no finite phase history compensates for nonzero winding

Consider a finite XOR of site increments in which every random bit cancels.
Selecting any event forces selection of the event sharing its outgoing
clockwise edge bit, or cancellation fails at a missing partner. Propagate
around the ring. The selected indices at the starting site must be closed
under k ↦ k+W. A nonempty finite set cannot do this for W ≠ 0, by its
maximum or minimum. Thus the rows of every finite binary incidence matrix
are independent. The fair input bits map uniformly onto every finite vector
of increments. This establishes joint independence, including for nonlinear
readers of phase history. It excludes access to the packet contents,
anticipatory scheduling and side channels. Integrating increments from
independent initial phases preserves the result. In particular the path
reader produces independent fair signs even if it keeps every reading.

## Which structures selection favours

Use odd total drift and the earlier fixed two-store interface with
independent drain probability d between outputs. Conditional on a live
initial orientation, a matched ring earns an extra

    B = d²(1−d)/(1+d)

per probe in steady operation over a mismatched ring. There is no bonus
for alignment. Assume equal cost per producer and redraw the permissions
uniformly over live orientations at assembly, independently of inherited
producer directions. If P edges produce clockwise, the chance of a match
is zero at P=0,n and otherwise

    choose(n,P)/(2^n−2).

This is maximised at the middle count(s). Moving one producer toward the
middle from outside the optimum strictly increases expected yield by the
adjacent binomial comparison. At n=5 the probabilities are 0, 1/6, 1/3,
1/3, 1/6, 0. A fully one-way design never works in a live ring. The
optimum still fails two times in three. At fixed K only P=n−K wins, and
far from it single flips can be neutral. Selection here compares output per
probe across repeated assemblies. A rate comparison would need a physical
arrival law. The earlier clonal invasion formula cannot simply be reused.

## Verification and limits

Lean checks local inversion, conservation, offset bounds and invariance,
path XOR cancellation, integer closure and the finite-set obstruction.
The liveness, distribution, queue and selection arguments are analytical.
Run python3 -B clock_winding.py. The script uses actual mailboxes and two
opposite priority schedules on 21,328 live permission and producer choices
for n=3–7. Their symbolic histories agree. It checks five aligned sums
after startup, exact rank on five raw events per site and the counting
law. Of these choices 4,688 close. The checks use no shared round barrier.

The permission geometry, local polarity, fresh inputs and storage loads
are premises. Dynamics conserve W and cannot correct a mismatch in place.
This gives a recurring collective order for matched populations, leaving
the origin of directed service and recruitment between rings open.
