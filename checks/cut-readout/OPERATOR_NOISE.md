# Can the cost of correcting errors select a loop?

[Lean proof](OperatorNoise.lean) · [Exact checks](check_operator_noise.py) · [Underlying selection game](OPERATOR_UPKEEP.md)

**A closed triangle can win even when every pair of its error signals is independent.** The advantage comes from a cheaper joint reset. It vanishes when controllers have to erase their records separately.

## Keep the harvest fixed

Use the same two-step resource competition and independent inheritance of the previous game. A team with $k$ distinct moves can harvest at most $k(k+1)$ site yields. Each daughter samples $k$ members independently with probabilities proportional to gross harvest. We count daughters retaining every type. The intact fraction is at most $k!/k^k$ by AM–GM. Equal shares attain this, and the earlier 30-site example attains full harvest with either two or three moves.

Each member also has one fair binary error record to clear per generation. Let $c$ be the ideal work for one fair bit in units of site yield, and $H$ the joint entropy of the records in bits. With pooled reset work the intact growth ceiling is

$$G(k,H)=[k(k+1)-cH]_+\, k!/k^k.$$

We assume degenerate memories, independent rounds, no usable side information outside the group, and reversible preprocessing before ideal isothermal erasure. The [Landauer limit](https://www.nature.com/articles/nature10872) is used as a price assumption. In particular we supply the error source, reliable correction, physical access to the records and inheritance machinery. Reversible moves alone need no such erasure. The resource moves and error links can be chosen independently. This assumption lets the best harvest coincide with the cheapest eligible reset.

## Why a third bit can be free to clear

Restrict attention to fair, pairwise independent errors. If $A,B,C$ are three such bits, the four conditional probabilities of $C=1$ given $A,B$ have to be $t,1-t,1-t,t$ in binary order. Every pair looks independent for every $t$. Reversibly replace $C$ by $A\oplus B\oplus C$. This residual bit is independent of the first two and has probability $t$ of being one. Hence $H=2+h_2(t)$ by the entropy chain rule. At $t=0$ or $1$ the residual is known. It needs no information erasure. Undoing the transformation recovers the original triple before reset.

For $0\le c<1$ a fully productive pair scores $3-c$. Even giving free upkeep to every team of four or more leaves them at or below $15/8$, and a singleton cannot exceed two. Thus the only challenger is a triple. If joint processing costs it an extra $w\ge0$ site yields relative to the pair, it wins exactly when

$$c(5-2h_2(t))>3+2w.$$

With $w=0$, pairs win below $c=3/5$. At that price a pair and a perfect parity triple tie. For $3/5<c<1$ the best possible team has three members and parity or complemented parity, assuming such a team is available. Independent reset instead charges $H=k$ and selects two throughout this interval. The comparison concerns rates of intact reproduction with a positive seed. No mutation or discovery mechanism is claimed.

At $c=4/5$ the pair scores $11/5$, an independent triple $32/15$, and a parity triple $104/45$. The last wins by $5/99$ of the pair's score. Its margin permits less than half a site yield of additional work at perfect parity. With free processing it tolerates residual entropy strictly below $5/8$ bit.

## When this is a geometry

Give each substrate vertex a fresh independent fair disturbance bit. A link reads the XOR of its two endpoint disturbances. Allow any set of distinct undirected links without loops from a vertex to itself. No adjacency pattern is privileged. Every two distinct link readings are independent, even for links sharing a vertex, because the two different nonzero binary linear forms have rank two.

Three links have a deterministic parity exactly when every vertex appears an even number of times. Indeed, changing one vertex bit toggles the parity precisely for odd incidence. Equivalently the third endpoint set must be the symmetric difference of the first two. For two-element sets that requires one shared endpoint and closes a triangle. Otherwise the three binary forms have rank three and all eight readings are equally probable. A triangle therefore gives a specific geometry for the cheaper reset. Without the two-endpoint premise, the same parity law need not describe a spatial loop.

The exact checker enumerates all 32,767 nonempty simple link sets on six vertices. It evaluates all 64 disturbance assignments per set and scores the full-harvest ceiling. At $c=4/5$ all 20 triangles and only those triangles win with shared reset. All 105 two-link sets win under separate reset. This is a comparison of possible controller networks. It does not show that the three resource moves trace a triangle, that a network rewires itself, or that space has three dimensions.

## Verification

Lean imports the earlier all-size bound. Its 22 declarations check the conditional probability pattern, binary entropy steps, reversible transformation, price comparisons including every larger size, winning resource inequality, symmetric difference criterion for two-element sets and closed-loop cancellation. The physical accounting, probability-to-entropy interpretation, binary rank argument and assembly of the graph result are written arguments. Python also checks pair statistics under 101 residual noise settings.

From the Workshop root with Mathlib built, use a temporary module directory.

~~~sh
python3 -B checks/cut-readout/check_operator_noise.py
cd lean/mathlib
src="$PWD/../../checks/cut-readout"
out=$(mktemp -d)
lake env lean -j1 -DwarningAsError=true --root="$src" -o "$out/OperatorUpkeep.olean" "$src/OperatorUpkeep.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j1 -DwarningAsError=true "$2/OperatorNoise.lean"' sh "$out" "$src"
~~~
