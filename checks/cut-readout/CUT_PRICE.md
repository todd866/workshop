# Can boundary cuts detect nine-fourths?

[Lean proof](CutPrice.lean) · [Exact controls](check_cut_price.py)

**The three singleton cuts tell us exactly when a positive weighted tripod reaches 9/4. Even all eight labelled boundary cuts together cannot determine its adjusted ratio in general.** This is a distinction between detecting a maximum and reconstructing the quantity being maximized.

## Two rules on the same star

Use the finite models in Nine Fourths at [5dc3d309](https://github.com/todd866/nine-fourths/tree/5dc3d30922c48325c0a364f11f0b4d8a5dd40ebc/lean/mathlib/Unification). [WholeHyperbolic](https://github.com/todd866/nine-fourths/blob/5dc3d30922c48325c0a364f11f0b4d8a5dd40ebc/lean/mathlib/Unification/WholeHyperbolic.lean) already proves the bipartition cut formula and the upper bound. For positive arms $a,b,c$, put $W=a+b+c$. The perimeter is $2W$. Pricing the shared record at $W$ gives ratio 2. The separate resistance rule gives

$$R=(1/a+1/b+1/c)^{-1},\qquad Q=2W/(W-R).$$

The boundary reports the cheapest way to separate each subset of leaves from its complement. The hub can sit on either side. The singleton costs are $C_a=\min(a,b+c)$ and its permutations. Complementary pairs repeat these values. Empty and full cuts vanish.

The theorem **diagnostic** uses the library's graph minimum directly:

$$Q=9/4\quad\Longleftrightarrow\quad C_a=C_b=C_c.$$

Indeed equality in $W/R\ge9$ requires identical arms. Equal cuts also force identical arms, since any arm at least as large as the other two together gives a cut strictly larger than either of theirs. The resistance rule is an input throughout. Equal cuts would also occur with the unadjusted pricing rule.

## What disappears at saturation?

| Arms | Singleton costs | Adjusted ratio |
|---|---|---|
| 1, 1, 1 | 1, 1, 1 | 9/4 |
| 2, 1, 1 | 2, 1, 1 | 20/9 |
| 3, 1, 1 | 2, 1, 1 | 35/16 |

Every $a\ge2$ with $b=c=1$ gives the same full cut function. Theorems **same**, **values** and **obstruction** rule out any universal decoder of $Q$ from this function. If $a\ge b+c$, **gap** gives $Q\le20/9$, sharp at $(2,1,1)$. The identity behind the bound, with $s=b+c$, is

$$4abc(W/R-10)=(9a-s)(b-c)^2+s(a-s)(4a-s).$$

Hence any price above $20/9$ lies in the regime where all three cuts directly recover their arms. The converse fails. For example $(1,3,3)$ has unsaturated cuts and $Q=35/16$.

A way to complete the record is to retain the total weight too. If the singleton costs satisfy strict triangle inequalities, all arms equal their respective costs. Otherwise the largest cost equals the sum of the other two. Those smaller costs are their arms, and subtracting both from $W$ recovers the missing arm. This last reconstruction is a written deduction.

## Conditional entanglement interpretation

[EntanglementSpacetime](https://github.com/todd866/nine-fourths/blob/5dc3d30922c48325c0a364f11f0b4d8a5dd40ebc/lean/mathlib/Unification/Rivals/EntanglementSpacetime.lean) includes the Ryu–Takayanagi equality as a premise. **boundary** links a bipartite model to a singleton when its area equals that graph cut. With three such identifications and common positive $G_N,\hbar$, equal entropies therefore diagnose the maximum. No common quantum state is constructed here. The obstruction concerns the cut record alone. It says nothing about whether the full boundary quantum state determines a bulk geometry.

In the fold interpretation, the map from weighted stars to cut records preserves a decision while losing a continuous parameter. This does not derive the resistance rule from entropy, establish AdS/CFT, or identify this ratio with an arithmetic complexity exponent.

## Reproduce from the repository root

~~~sh
python3 -B checks/cut-readout/check_cut_price.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/CutPrice.lean
~~~

Use a built Workshop mathlib project with the two imports available. The Python check enumerates both hub placements for all eight cuts of each labelled star with integer arms 1 through 24. Among 13,824 stars it finds 7,752 records, of which 759 have multiple ratios. This finite check is independent of the real-variable Lean proof.
