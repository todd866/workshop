# Must a growing shared clock contain ever more distinct rhythms?

[Lean estimates](KitSpan.lean) · [Exact checks](kit_span.py) · [Paid model](KIT_GATE.md) · [Fixed allocation](KIT_GRAFT.md)

Neighbours only ever take turns equally or two to one. Can the entire
population keep growing inside a fixed range of turn counts?

* **Paid offers.** Almost surely, on survival, every sufficiently deep
  line of descent spans an exponentially growing range. For a link
  issuing an offer at depth n, its slower endpoint takes between
  $2^{0.15n}$ and $2^{0.19n}$ turns per turn of the slower founder
  endpoint, averaged over a returning block. This holds simultaneously
  for all such offers, even if the path is chosen in hindsight.
* **Six guaranteed offers per link.** With the same switches and stalled
  neighbours there is positive probability of a family reaching every
  depth using only the three relative counts 1, 2 and 4. We can discard
  every proposed attachment outside this band and still obtain growth.

The paid result is a statement about ratios of counts. No one supplies
seconds. Depth is distance in the recruitment tree. There is no bound
here on how soon the asymptotic regime starts. The model permits very
large ratios because it places no upper limit on the work of maintaining
the assembled population per founder turn.

## How to compare turns without a central tick

On an oriented edge let the integer height difference from left to right
be the base-two logarithm of the ratio of R to L letters in its cyclic
word. The options are −1, 0 and 1. Rotation leaves this difference
unchanged. Give the slower endpoint of the funded founder edge height
zero. An equal edge gives both endpoints the same height.

The replay checks all 72 operating triangles. Their three differences
add to zero. In the first return of their switches, site i acts exactly
$2^{h_i-\min h}$ times. A successful join identifies an existing edge
and adds one site. The new height is therefore consistent and unique,
even if several triangles join along one edge.

For any fixed finite assembly these counts are jointly realisable.
Scale every triangle's block by repeating it until the counts use the
minimum height of the whole assembly. On a shared edge, both projected
lists now start at the current cursor, follow the same word and have
equal length. Interleave the private moves between consecutive common
moves, including the initial and final gaps, as in the
[joining argument](KIT_GRAFT.md). Induct over the attachments. Any
nonempty return of all switches has the same ratios because each word
is primitive and the graph is connected. Three repetitions also return
the three-state site angles. This concerns operating switches and
angles alone. Spent fuel and recruitment records do not return.

## Where the spread comes from

Use exactly the paid offers of [the heritable gate model](KIT_GATE.md),
including failed draws, both prices, the 1% redraw and all 25 rules.
An offer's height b is the smaller of its two endpoint heights. For a
parent whose slower endpoint is at zero, compute both new side heights
from the actual admitted triangle. These are the shifts d of its
children, each in {−1, 0, 1}. Keep the work and birth cursor on the
same side as the shift. Swapping sides or averaging the work first
would change the calculation.

Write $M_d(i,j)$ for the expected number of offers of type j at shift d
from one offer of type i. The replay checks all 64 raw types, grouping
them into 32 equal rows after projecting the child cursor. Summing over
d recovers the previous mean table exactly. Grouping concerns first
moments only. Siblings may be correlated.

For each z the replay gives a positive integer column w such that
$T_z w \le r w$, where $T_z=\sum_d z^d M_d$. Every comparison uses
rational arithmetic.

| z | r | s | Exact gap |
|---:|---:|---:|---|
| 9/10 | 9842/10000 | 15 | $r^{100}<z^{15}$ |
| 23/20 | 102688/100000 | 19 | $r^{100}<z^{19}$ |

Let $S_n(z)=\sum z^b$ over all offers at depth n. Conditional expectation
and iteration give
$\mathbb E S_n(z)\le r^n w_{\rm founder}/\min w$.
This sum includes every candidate path. No independence between paths
is needed. Fix a remainder j and put $n=100k+j$, $0\le j<100$.

* For z below one, even one offer with $100b\le15n$ makes
  $S_n(z)\ge z^{15(k+1)}$.
* For z above one, test the stronger event $S_n(z)\ge z^{19k}$.
  This includes every depth with an offer satisfying $100b\ge19n$.

Markov's inequality bounds either event by a constant depending on j
and the founder times $(r^{100}/z^s)^k$. These bounds sum to a finite
number over k and the 100 remainders. The first Borel–Cantelli lemma
excludes infinitely many exceptions with probability one. The earlier
survival proof gives the conclusion content on a positive-probability
set. Nothing guarantees survival of a particular founder.

In fact the upper bound controls **total** turns. Eventually
$S_n(23/20)<(23/20)^{19k}$. Then each b is at most 19k. Multiply each
term by $(2/z)^b\le(2/z)^{19k}$ to get $\sum 2^b\le 2^{19k}$.
Each successful offer adds at most one site, at height at most b+1.
Summing the geometric bound over depths gives at most a random constant
times $2^{0.19n}$ site actions per slower founder turn in the finite
assembly through depth n. On survival, a depth-n link alone eventually
requires more than $2^{0.15n}$. Along a path to this link the adjacent
heights pass through every intervening integer. This gives many distinct
turn ratios even though each particular finite assembly is periodic in
its switch state.

## Can the same local words grow in a narrow band?

Use the six-offer experiment, counting generations of links. Retain an
attachment only if the new vertex has height 0, 1 or 2. An E link has
equal endpoints, a U link unequal ones. Label either by its lower
height. In order E0, E1, E2, U0, U1, the retained mean matrix times
eight is

    3 0 0 6 0
    0 3 0 3 6
    0 0 3 0 3
    2 2 0 4 0
    0 2 2 0 4

The replay checks each starting cursor. Multiplication by the column
(115, 144, 42, 100, 75) gives strictly more than eight times that
column in every row. The result also holds before grouping the cursors,
using the weight of the corresponding link. Each outcome has at most
12 children and their later trials use independent supplies. Thus the
positive survival bound in [KitGate.survives](KitGate.lean) applies
with these weights (every ratio exceeds 1.0002). Equivalently one can
keep this subtree inside the unrestricted six-offer family. Other
descendants of the unrestricted family need not stay inside the band.

This control changes the allocation regime. It rules out an explanation
from the permitted words and joining geometry alone. It does not isolate
the effect of one price, prove a universal law of selection, or equate
more relative rhythms with more independent information. The experiment
still supplies local turn rules, fresh inputs, fuel and heredity. It
does not show that a growing infinite assembly executes a common cycle.

## Reproduce

Run `python3 -B kit_span.py` here with Python 3.10 or newer. Its
dependencies are `kit_gate.py`, `kit_yield.py` and `kit_graft.py` in
this directory. With Lean 4.36 and mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, use
`lake env lean -DwarningAsError=true /path/to/KitSpan.lean` from the
mathlib project. Five Lean theorems check the two numerical gaps,
operator iteration, summability for a residue class and the aggregate
turn comparison. The table construction is checked in Python. The
identification with the assemblies, probabilistic argument and use of
the survival lemma are written mathematics.
