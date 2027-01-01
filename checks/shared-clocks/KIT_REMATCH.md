# Can choosing when to copy give neighbouring families a shared clock?

[Lean steps](KitRematch.lean) · [Reproduction code](kit_rematch.py) · [Inheritance](KIT_BIRTH.md)

In this model the fastest copier produces twelve offspring. A slower
one produces ten. When enough offspring meet new partners, **only
families sharing one timing convention across the connected network
maximise the expected number of productive pairs**. The choice of
convention is free. No test in the competition asks for a clock.

On a five-site line, local replacement gives **96.25% to 96.29%**
probability of a shared count at the 256th lottery from **every**
one of 1,024 starts, under strong selection. The update rule and its
strength matter. The clock is a common numbering of matched events.
Local succession, a graph, a supply of blank sites, finite trials and
a method for allocating resources are inputs.

## What does waiting cost?

Each parent has an intact service providing 108 successive units of
surplus, one per read. A single copying head requires nine such units
per release. The head can wait, but cannot work on the next copy or
accumulate credit during the wait. At release k, the child takes the
parent's alternating posting sign and private pulse from post k+2.
Thus its two bits are (p XOR (k mod 2), x[k+2]) with one-based posts.
Release indices lie in 9,…,108 with gaps of at least nine. A parent
submits an even number of children and may arrange their initial
partners freely. All releases obey the gap rule, including any discarded
ones. The timing rule may even know the whole private signal in advance.

Use the [inherited waveform condition](KIT_BIRTH.md). Each 110-symbol
window follows rotations of 00101101 with at most one change of offset.
As before, when both child bits differ across a pair, the two routes
disagree and a reserve runs out by read 13. No parent can pay for two
copies. Otherwise each earns 108 units. Call a pair productive when it
can pay for a further pair from a single parent's surplus. This counts
usable output without comparing clocks. All tested pairs use fresh
stock. Family membership and the two routes are supplied.

## What changes when siblings meet new partners?

For a pool of H parents keep the original pairs with probability 1−ρ.
With probability ρ uniformly rematch the n submitted children, with
no reference to their signs. In the uniform branch any given child has
each other child as partner with probability 1/(n−1). If the counts
of 00, 01, 10 and 11 are a,b,c,d, the number of incompatible unordered
pairs is B = ad + bc. Two pairs of types matter, not all unequal types.
The expected number of productive pairs is at most

    n/2 − ρ B/(n−1).

Assume n ≥ 2. Empty pools score zero. Let k parents submit twelve.
No parent can submit more. Each of those k must release at reads
9,18,…,108. Within either posting parity the six receiver samples are
18 posts apart. Four consecutive samples on one offset contain two of
each bit. Three contain at least one of each. Either the first four
or last four avoid the offset change, or two groups of three do.
Thus each of the four types occurs at least 2k times.

Expand (a−2k)(d−2k) + (b−2k)(c−2k) ≥ 0. Since 12k ≤ n ≤ 10H+2k,

    B ≥ 2kn − 8k²,
    B/(n−1) ≥ 16Hk/(12H−1),
    expected productive pairs ≤ 5H + k(1 − ρ·16H/(12H−1)).

For the second inequality the residual after clearing denominators is
k[(8H−2)(n−12k)+16(H−k)]. Thus for ρ > (12H−1)/(16H), the maximum
requires k = 0, ten submissions per parent and B = 0. A parent can
achieve either common sender sign by starting at read nine or ten
and using gaps of ten. This gives the upper bound 5H for any allowed
signals and starting signs.

The threshold is sharp across this input class. Give every fast
parent the same first sign and the sampled receiver word 000010110100.
It comes from a permitted change of offset. Pair initial siblings by
sender parity, six of each. Then every original pair works and
B = 16H². At equality the fast family ties. Below it the fast family
beats 5H on this example. The threshold is a worst-case guarantee,
not a fitted physical constant.

## Can neighbours agree without a common global count?

Run the two-parent assay on every edge of a finite connected graph
with at least two vertices. Use the same brood template at each
vertex for all its neighbours. Edge trials use separate replicas.
For ρ > 23/32 each edge has maximum ten. These maxima are jointly
attainable by choosing the same sender bit throughout. All positive
weighted sums of edge returns are therefore maximised only when
every edge is maximal.

A compatible collection of binary pairs lies in one row or one
column of the two-bit square. A vertex could switch axes from one
edge to the next if all ten children were the same two-bit type.
The waveform and copying constraints rule that out.

Indeed, ten children of one type would need even gaps of at least
ten. Any three consecutive such releases on one offset span at
least 24 posts. For smaller spans the only candidate gap pairs are
(10,10), (10,12) and (12,10). None gives three identical private
bits on the motif. Group the first eight gaps into four successive
two-gap spans sharing endpoints. At most one crosses the offset
change. Including the ninth gap therefore requires a span at least
3·24 + 20 + 10 = 102, exceeding the available 99.

Each vertex thus contains two distinct types fixing a unique axis
and bit. Every neighbour inherits that constraint, and connectivity
propagates it. On deployment the [queue](KIT_RECHARGE.md) then admits
one system of post labels. For a common sender p take sender heights
zero and receiver heights −(p XOR rⱼ). For a common receiver r take
sender heights pᵢ XOR r and receiver heights zero. In either case
paired posts have equal index minus height.

## How can the population find it?

Here is an explicit stochastic selection rule. Fix the private inputs
at the ports for the assays. Each vertex has finitely many candidate
release rules, including both starts with spacing ten. A local change
alters that vertex's rule on all its links. Use full rematching. Write
E for the expected number of funded pairs on an edge and set

    A = (1 + E)/13.

There is one independent starter ticket and twelve potential pair
tickets. A uniformly chosen ticket succeeds if it is the starter or
its tray is productive. Empty trays fail. A candidate must succeed
on each incident edge in m independent replicas. The integer m is an
imposed selection strength. No vertex needs the state of distant sites.

Choose a vertex uniformly, then a candidate uniformly at that vertex.
Keep the candidate on success and otherwise keep the resident. On the
finite configuration space a stationary weight is

    W(s) = product over edges of A(edge,s)^m.

For a change at one vertex the unaffected factors are identical.
The product of the old weight and forward transition probability
equals the new weight times the reverse probability. This gives detailed
balance, including for any fixed positive state-independent rates of
site selection. The starter allows every mutation with positive
probability. Self proposals permit holding. Hence the finite chain
converges from every start.

A second rule keeps drawing at the **same** vertex until a candidate
passes. Equivalently draw once from its local candidates with weights
proportional to the products of their incident A values raised to m.
The normalising sum is the same in both directions. This rule has
the same stationary law, but a completed lottery can cost many trials.

Under full mixing a nonoptimal edge loses at least 1/19 of a pair.
For twenty children one incompatible pair suffices. Smaller even
broods lose at least one, and a fast parent costs at least 9/23 by
the previous bound. Hence the weight of a configuration missing
an optimum is at most (208/209)^m times the maximum. On a fixed
finite graph the probability of any such configuration tends to
zero as m increases, by summing over configurations. This establishes
concentration in the stationary law. At finite m conventions can
still change. The result gives no uniform mixing time in graph size.

## What happens in a finite run?

The checker fixes five ports in a line and gives each four rules.
Choose the first release and the subsequent spacing independently
from {9,10}, dropping any last unpaired copy. The test uses differing
initial sender bits and waveform offsets. Exactly two configurations
give a common count. They have opposite sender signs. The initial
chance under uniformly random independent rules is 2/1,024.

| Required successes per edge | Stationary probability of either clock |
|---:|---:|
| 1 | 0.3755% |
| 8 | 12.2829% |
| 16 | 60.8571% |
| 32 | 96.2696% |

At m = 32, after 64 completed local lotteries the probability from
any initial assignment is at least 81.53%. After 256 it is between
96.25% and 96.29%. These figures concern the state **at** the named
contest, including possible losses of an earlier convention. The
enumeration checks every start without simulated sampling.

The difference between attempts and completed lotteries is large.
The lowest pass probability per proposed rule averaged over the
four proposals in a local context at m = 32 is about 3.30 × 10⁻¹¹.
Even at m = 8, after 1,024 single attempts the worst start has only
about 3.8% probability of a clock. The high figure requires the
specified competition and resources.

A bounded implementation of the second rule is available. Cycle
through n−1 matchings by fixing one child and rotating the others
so every unordered pair meets once. Pair counts n are 20, 22 or 24
in this example. If P is the total number of productive pairings,
give an edge (P+n−1)·9177/(n−1) tickets. Here 9177 = 19·21·23.
Divide by 13·9177 to recover A exactly. For each candidate multiply
the incident ticket counts and raise to m. One local integer lottery
therefore suffices. It uses up to 4·2·23·12 = 2,208 pair assays per
update, plus preparation, storage, copying, arithmetic and random bits.
No physical cost model for that apparatus is claimed.

At m = 32 the sum of these four integer weights needs at most 1,090
bits. Sample a site and an integer ticket by rejection from the
smallest covering binary range. Capping each draw at 64 tries and
retaining the resident on failure changes the 256-event bound by at
most 512/2⁶⁴, already included above. The code evaluates transition
probabilities, without drawing tickets. It rounds each of four local
probabilities down at scale 10¹⁶ and rounds once more after averaging
over sites. A stochastic average cannot increase the previous maximum
error. Each step adds at most 5/10¹⁶. The checked bounds include this
error.

## Which assumptions matter?

* Giving the reserve both mixer outputs lets every pair work. The two
  clock assignments then have combined stationary probability about
  6.47 × 10⁻¹⁰ at m = 32. The fastest copier wins the output comparison.
* Pooling individual children changes the production bound. At motif
  offset four a parent can release eleven children with the same
  receiver bit, at reads 9,19,28,38,49,59,68,78,89,99,108. Two such
  parents yield eleven productive pairs. The ten-pair ceiling fails.
* A buffered second copying head removes the gap constraint. Giving a
  parent separate rules for different neighbours breaks the propagation
  argument. Disconnected components can select different conventions.
* The shared count leaves room for distinct active payloads. Complement
  either private train in each second-stage service. Both mixer inputs
  change sign together and the output energy stays the same. Across L
  independently prepared such trains this gives 2^L possible inputs
  with the same competition receipts. The inputs supply that variation.
* Detailed balance is a probability identity. A reversible implementation
  of a local overwrite can retain the old rule, random draws and discarded
  outputs. It needs blank storage. Neither this nor the finite model
  derives a thermodynamic arrow, the trial sequence or the source of fuel.

## Reproduction and proof boundary

Run `python3 -B kit_rematch.py` here with Python 3.10 or later.
The checker uses [kit_birth.py](kit_birth.py) and its dependencies.
It tests 7,104 signal constructions, all 1,024 states and 7,680
bidirectional changes of rule. Stationary weights are exact. Printed
decimals are rounded. The finite-horizon probabilities use the
downward bounds above.

For Lean follow [the inheritance instructions](KIT_BIRTH.md) and
append KitRematch to the compilation loop. The 22 theorems in
[KitRematch](KitRematch.lean) cover the packed release times, motif
counts, impossibility of ten identical types, score inequalities,
propagation on a connected graph, local balance identity, weight
bound, rounding inequality and final conditional interval. The
interpretation of counts, the stochastic process and its convergence
use written arguments. Python supplies the numerical transition
tables and endpoints. They have not been checked end to end in Lean.
