# Can a population agree on a clock direction without a preferred sign?

[Lean](KitDirection.lean) · [Exact checks](kit_direction.py) · [Alternating ports](KIT_PHASE_CUT.md)

At fixed useful output, opposite directions impose a cost on every
edge crossing between them. A population can therefore select agreement
while retaining exact symmetry between the two uniform orientations.
The price of disagreement comes from the allowed motion of a pair.

## A reversible distance problem

Take a finite connected simple graph with at least two vertices. Start
all port coordinates at zero. Extend the earlier inventory to signed
integers. At each vertex the incident coordinates must have range at
most one. Vertex v has initial bit s(v), and each of its ports at x
shows s(v)+x modulo two. A contact changes one end by ±1, or both by
the same ±1 when their displayed bits agree. Require legal endpoints.
Every move has its inverse. Negating every coordinate preserves the
whole graph and the zero boundary.

Give every site the same target magnitude d ≥ 1. Its local orientation
z(v) is independently allowed to be +1 or −1. A completed group has
all ends at vertex v equal to d z(v). This is an imposed task with two
equally valuable directions. No penalty for disagreeing is in the task.
We ask for the least number of contacts on each link, admitting arbitrary
excursions and reversals. A length is a property of a path in this
graph. No elapsed duration or scheduled encounter stream is specified.

## Exact answer

On an edge put b = s(u) XOR s(v). Its required contacts are

    d + b + (d − b) 1[z(u) ≠ z(v)].

In a common direction the busier end needs d moves. If b = 1 the first
edge move must be solo. The number of solos is even since net useful
motion is 2d. Counting each touch against the final orientation as a
wrong touch gives 2 contacts = 2d + solos + 2 wrong touches, where
the left side means twice the contact count. Hence at least d+b contacts
are necessary. Equality excludes every wrong touch and requires exactly
2b solos.

With opposite directions the difference of coordinates has to traverse
2d. A pair leaves it unchanged. Every single moves it by just one.
Equality requires 2d singles all advancing toward their respective ends.

### Simultaneous attainability without an encounter schedule

Use progress y = z(v)x at each port. Its parity equals that of x.
Choose any legal action from these local rules, advancing only toward
the target and never beyond it.

* Opposite directions allow either unfinished end to move singly.
* Same direction with one finished end allows the other to finish singly.
* With both unfinished in the same direction, advance both if the bits
  agree. Otherwise advance the end displaying one.

While both same-direction ends are unfinished they are either an
untouched mismatch or have equal adjusted progress y−s(v). The first
solo establishes equality and paired moves preserve it. A mismatch
can always start since the port at zero can advance. In the absence
of untouched mismatches choose an unfinished port minimising adjusted
progress. It can advance because all other unfinished ports at that
vertex have at least its progress and finished ones are at d. If it
needs a partner that port has the same minimum, so both can advance.
The minimum is a proof device. The rule never queries a global state.

Every maximal path of this policy finishes since progress is bounded
and strictly increases. A mismatched same-direction edge uses an opening
solo, d−1 pairs and a closing solo. A matched one uses d pairs. Thus
the lower bounds hold jointly and every shortest path in the original
reversible graph has no backtracking relative to its endpoint.

## Selection with finite resources

Assign each link an independent integer contact budget K with
Pr(K ≥ k) = q^k, 0 < q < 1. Each is finite almost surely. This is a
static feasibility test on path lengths, with no physical derivation
of the budget distribution. Groups draw independent fair local signs
with fixed starting phases. Each successful group supplies one copy.
The local policy realises feasibility whenever the budgets suffice.

Write C = sum of d+b over links. A group's viability is exactly

    q^C times the product of q^(d−b) over edges separating signs.

At d ≥ 2, exactly two uniform assignments maximise viability. At d = 1
an initially mismatched edge is indifferent. On a bipartite graph
with alternating phases all sign assignments then tie. If opposite
paired motion were allowed on the same terms as parallel motion,
independent coordinate reflections would remove the advantage at all
depths. The coupling law matters.

On a tree, a root sign and the edge disagreements specify the signs
bijectively. Summing the product weights gives

    Pr(uniform signs | feasible) = 1 / product_edges (1 + q^(d−b)).

On a general graph the expression on any spanning tree is a lower
bound since omitted edge factors are at most one. For a fixed graph the
conditional probability tends to one as d grows. Both uniform signs
remain equiprobable. For fixed d and growing trees the probability
instead tends to zero.

For a 256-site tree with alternating starting phases and q = 1/2,
the conditional share rises from 37.00% at depth 9 to 60.80% at 10.
At depth 10 each uniform group's absolute feasibility is only 2^−2805.
Across random founders overall feasibility is 2^(1−256) times 2^−2805
divided by the conditional share. This would be a poor route to creating
a viable population from limited trials. Free copying or a large enough
population cannot be presumed.

## What remains open

The sign is a direction of winding relative to a prepared zero boundary.
It does not select which end of a history is the past. Traversing the
same path backwards costs the same. The local implementation is given
its own target sign and access to the neighbour's orientation. The
distance theorem allows arbitrary reversals. Neither the budget nor the
controller has been derived from a closed reversible physical system.
The advantage here is between groups. Invasion by individual learners
within groups and retention of private dynamics remain separate.

Lean checks 12 scalar steps including cost, cut, reversal and probability
relations. The graph and tree arguments are analytical. Exact checks
compare 1,728 endpoints to shortest paths across 764,032 signed states
on a path, triangle, star and square. Another 346,564 reachable policy
states check all legal orderings for those cases. Reversible searches
use finite boxes. The lower bounds allow excursions outside them.
