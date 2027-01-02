# Does competition among loops close a surface?

[Lean proof](LoopContest.lean) · [Exact enumeration](check_loop_contest.py) · [Origin of the loops](OPERATOR_NOISE.md) · [Inheritance model](OPERATOR_UPKEEP.md)

**At the original reset price, the best team leaves one triangular face missing. At a higher price, the fourth face wins. Both arrangements have exactly the same vertices, edges and joint reset cost.** The difference lies in which triples operate as units.

## One more level of selection

Take the previous winning three-link loops as available members. Admit any nonempty finite set of distinct triangles on abstract labels. Allow intersections and disconnected teams. No embedding, distance, target dimension, surface bonus, or requirement to close a shell enters the score.

As before each used vertex receives an independent fair bit per round. Each edge reads the XOR of its endpoint bits. A loop carries its three edge records. Overlapping copies of the same edge report the same value. Assume a team can reversibly collect and compress all its records before ideal reset, with no overhead. If the union graph uses $v$ vertices and has $b$ connected components, its joint entropy in bits is

$$H=v-b.$$

Indeed the readings determine all bits in each component once one reference bit is chosen. Every attainable reading has exactly $2^b$ preimages among $2^v$ equally likely assignments. This calculation uses the original vertex disturbances again. Charging the lower-level erasure as well would count the same records twice.

The upper-level ecology is a modelling choice. Each loop carries one reversible harvesting move. Every one- and two-move route competes for fresh sites. The team pays $cH$ site yields for reset. Daughter slots sample independently in proportion to the members' gross harvests. We count daughters retaining the whole set. Thus the same harvesting and inheritance bounds give the following ceiling for a team of $k$ loops.

$$G(k,H)=[k(k+1)-cH]_+\frac{k!}{k^k}.$$

We let resource moves vary independently of the disturbance links. Both contenders can attain full harvest and equal shares on the same 51-site patch. For example, use $T_i(u,v)=(u+1,4v+i)$ modulo 3 and 17. The first three or all four moves work, starting at index zero. The labels witness feasibility only. All comparisons concern intact reproduction with positive initial representation and common population normalization. We supply distinct loops, a new group level and the inheritance schedule. No process of building new loops is assumed in the growth formula.

## Why four vertices?

A singleton costs two bits. Two or more distinct triangles require at least four vertices. Every component has at least three vertices, so $3b\le v$. Thus $H\ge3$, with equality only on four connected vertices. Three triangles there use every edge of the complete graph. A fourth triangle adds no edge and no new error information.

Lean bounds all other group sizes. In the interval $2/5<c<28/9$, one or two loops lose to the three-loop benchmark. Teams of five or more lose to the four-loop benchmark. For sizes three and four any additional entropy strictly reduces the attainable score. The difference is

$$G(4,3)-G(3,3)=\frac{37c-76}{96}.$$

| Reset price per bit | Best team | Intact multiplier | Winners on six labels |
|---|---|---:|---:|
| $4/5$ | Three faces on four vertices | $32/15$ | 60 |
| $76/37$ | Either arrangement | $48/37$ | 75 |
| $12/5$ | All four faces | $6/5$ | 15 |

In particular the **entire earlier price window** $3/5<c<1$ favours the open arrangement at this next level. Closure needs a change in the effective price, for instance less work per fresh site at the upper level. The model does not predict that change. Higher costs lower both teams' absolute growth. The four-member team gains relative ground because it generates more routes on the same maintenance bill.

If each active triple is represented by a filled abstract face, the first complex is a disk and the second is the tetrahedral boundary, a two-dimensional sphere. Counting vertices and edges alone cannot distinguish them. The bare graph in both cases is the same complete graph on four vertices. The model produces no filled three-dimensional body, spatial metric or preferred embedding.

## Founding barrier and control

Throughout the closed-winning interval, a one- or two-loop team has zero intact offspring. At $c=12/5$ the open triple still grows by $16/15$ and the full shell by $6/5$. Even a mutation rule that adds one loop only after reproduction could not reach this shell starting from a singleton at that fixed price. A simultaneous founding event or a different initial environment would be needed. With separate resets of each loop's two independent bits, **no team size** reaches replacement at that price.

## Checks and limits

Lean checks 22 declarations including the vertex and face counts, conditional rank bounds, all-size comparisons, conditional classification, reversible four-move witness, founding barrier and separate-reset control. It imports the two preceding modules. The graph entropy argument, assembling the physical assumptions, topology and evolutionary interpretation are written reasoning. The exact checker enumerates all 1,048,575 nonempty triangle sets on six labels, computes entropies directly from all 64 disturbances for each of 6,114 distinct edge sets, and checks both harvesters at every start. This is exhaustive for that finite comparison, not a simulation of discovery.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_loop_contest.py
cd lean/mathlib
src="$PWD/../../checks/cut-readout"
out=$(mktemp -d)
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in OperatorUpkeep OperatorNoise; do
    lean -j1 -DwarningAsError=true --root="$2" -o "$1/$m.olean" "$2/$m.lean"
  done
  lean -j1 -DwarningAsError=true "$2/LoopContest.lean"
' sh "$out" "$src"
~~~
