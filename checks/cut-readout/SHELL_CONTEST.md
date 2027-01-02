# Can a closed three-dimensional arrangement reproduce?

[Lean proof](ShellContest.lean) · [Exact checks](check_shell_contest.py) · [Previous loop competition](LOOP_CONTEST.md)

**Under the previous two-step harvesting and independent inheritance rules, a closed team can win in relative terms while shrinking. No closed team matches both the best four-shell competitor and absolute replacement at any nonnegative reset price.** This is a limitation of the life cycle, independent of how many labels are available.

## What a shell contributes

Each member is one distinct tetrahedral boundary on four abstract labels. We allow all nonempty finite teams, including overlaps and disconnected teams. As in the [loop game](LOOP_CONTEST.md), vertex disturbances are independent fair bits and each link reads the XOR of its endpoints. Pool all records for one reset. The joint entropy is $H=v-b$ bits for $v$ used labels in $b$ connected components. There are two choices of reference bit per component. Repeated copies add no entropy.

We again supply one harvesting permutation per member. A fresh endpoint pays once, and the two-step routes and parental sampling rule give the intact daughter ceiling

$$G(k,H)=[k(k+1)-cH]_+\,k!/k^k.$$

The reset price $c$ is work per bit divided by work per fresh site. The model assumes one site yield funds one daughter before sampling losses. Counting records needs no metric or clock. The work conversion assumes a physical reset model, and reproduction has generations. The [first fold](../../docs/ONTOLOGY.md) interprets the hot/cold transition of the prime system. We have no derived conversion between its inverse temperature and this ecological price.

## The comparison

At least two distinct shells use at least five labels. Each component uses at least four, so $4b\le v$. This forces $H\ge4$, with equality only on five connected labels. Four of the five possible shells there leave one missing. All five form the boundary pattern of a 4-simplex.

Both benchmark teams can attain full harvest and equal shares. Take $T_i(u,v)=(u+1,5v+i)$ modulo 3 and 26 for the first four or five indices starting at zero. These maps are invertible because $5\cdot21=1$ modulo 26. The first and second steps land in different layers, with second-step offsets $5i+j$. The two controller teams need no particular embedding. We allow independent choice of harvesting moves and error links.

For $57/37<c\le4$ all contenders reaching both benchmark scores have $H=4$ and either four or five members. The score difference is

$$G(5,4)-G(4,4)=(1107c-3615)/5000.$$

| Reset price | Best member count | Intact daughters per parent | Winning teams on six labels |
|---|---:|---:|---:|
| 2 | 4 | 9/8 | 30 |
| 12/5, carried over from the previous example | 4 | 39/40 | 30 |
| 1205/369 | 4 and 5 | 80/123 | 36 |
| 10/3 | 5 | 16/25 | 6 |

Under common normalization the five-shell group can increase in share. At fixed absolute resources each parent still leaves fewer than one intact daughter in the last row. At the original price the four-shell winner also falls below replacement.

## Why a larger closed team cannot rescue the result

Treat each member provisionally as a formal tetrahedral cell. Closure requires every triangular face of each cell to have another incident cell. Pick one cell. No distinct cell can cover two of its four faces, since their union recovers the first cell. Thus closure needs at least five members. The Lean proof of this bound works at arbitrary uniform cell size.

Even with free maintenance, six members score at most $35/54$, below $80/123$, and the ceiling decreases thereafter. For five to match the four-shell benchmark its price must be high enough to cap its score at $80/123$. Consequently **any closed team that matches the benchmark needs a common productivity multiplier of at least $123/80$ to reach replacement**. At equality the five-member team ties four. Strict victory with replacement requires more. This multiplier scales all daughter output after costs and leaves relative rankings unchanged. No mechanism providing it is assumed.

## What is actually three-dimensional?

The four- and five-shell winners both contain the same ten triangular faces on five vertices. Their union of unfilled surfaces has dimension two. If active four-way memberships are promoted to tetrahedral cells, the four-cell arrangement triangulates a 3-ball and the five-cell arrangement a 3-sphere. That filling rule is an extra interpretation. The game does not supply spatial interiors, distances or a physical spacetime.

## Verification

Lean checks 18 declarations including the closure bound, conditional rank classification, price comparison, replacement obstruction, all-size productivity bound and conditional arrangement. The entropy model, supply of both harvest benchmarks, topology and biological interpretation are written arguments. Python checks 156 harvest cases, enumerates all 32,767 nonempty teams on six labels, computes entropy from 64 vertex assignments per team and calculates binary boundary ranks. The original winning face unions have second Betti number four. Adding formal tetrahedra gives third Betti number zero for four and one for five.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_shell_contest.py
cd lean/mathlib
src="$PWD/../../checks/cut-readout"
out=$(mktemp -d)
lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in OperatorUpkeep OperatorNoise LoopContest; do
    lean -j1 -DwarningAsError=true --root="$2" -o "$1/$m.olean" "$2/$m.lean"
  done
  lean -j1 -DwarningAsError=true "$2/ShellContest.lean"
' sh "$out" "$src"
~~~
