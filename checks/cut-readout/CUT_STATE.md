# Does a fixed boundary state select a unique tripod?

[Lean proofs](CutState.lean) · [Exact controls](check_cut_state.py) · [Boundary cuts](CUT_PRICE.md)

A single four-qubit wavefunction fits infinitely many weighted tripods under the three singleton entropy constraints. **Minimising total arm capacity selects exactly one tripod for every state in this model that admits a solution.** The minimum also maximises the resistance-adjusted ratio among solutions for that same state.

## A common state instead of three independent fits

Group two qubits at A and one each at B and C. Use two Bell pairs,

$$|\psi\rangle=\tfrac12\sum_{b,c=0}^1 |bc\rangle_A|b\rangle_B|c\rangle_C.$$

Lean reshapes this one amplitude array three ways and verifies the reductions $I_4/4,I_2/2,I_2/2$. The von Neumann entropies are $(2,1,1)$ in bits. For a star with arms $a,b,c>0$, define compatibility by equating each entropy in bits to the corresponding graph minimum cut. For instance $S_A/\ln 2=\min(a,b+c)$. The helper **model** packages an entropy equality into the library's bipartite RT structure using area units $4G_N\hbar\ln 2$ per bit.

All stars $(a,1,1)$ with $a\ge2$ fit the exact same wavefunction. Even an arbitrary function of all its complex amplitudes cannot recover the ratio of every compatible star. In particular $(2,1,1)$ gives $20/9$ and $(3,1,1)$ gives $35/16$. The ambiguity comes from allowing unused graph capacity. No tensor-network encoding, dictionary of boundary operators or family of bulk solutions is imposed. **noDecoder** is limited to this compatibility rule.

## A resource criterion

For any compatible state let $s_i$ denote its three singleton entropies in bits. Every compatible arm satisfies $a_i\ge s_i$. Replace all arms by the vector $s$. Lean proves it satisfies the triangle inequalities, still realises the same state, and costs strictly less total capacity than every distinct compatible star. This is **trimArm**, **tight**, **preserves** and **optimal**. The conclusion also follows for any cost strictly increasing in each arm. Equal benefit for equal boundary performance and a cost of capacity are modelling assumptions.

There can be at most one oversized arm. Write it as $a>b+c=s$. The previous pricing convention uses $J=(a+b+c)(1/a+1/b+1/c)$ and $Q=2+2/(J-1)$. Trimming reduces the index by

$$J(a,b,c)-J(s,b,c)=(a-s)(1/b+1/c-1/a)>0.$$

Thus $Q$ strictly increases. Lean proves the inequality for the oversized arm in the first position (**better**). Permutation symmetry gives the other positions. The only possible trim is to the minimum, so it maximises this ratio for the given state.

The example stops at $20/9$. Reaching $9/4$ would require changing the state to have equal singleton entropies, by [the earlier criterion](CUT_PRICE.md). Resource efficiency alone does not select that symmetry.

## Scope and checks

The proof uses Workshop's copies of [WholeHyperbolic](https://github.com/todd866/nine-fourths/blob/5dc3d30922c48325c0a364f11f0b4d8a5dd40ebc/lean/mathlib/Unification/WholeHyperbolic.lean) and [EntanglementSpacetime](https://github.com/todd866/nine-fourths/blob/5dc3d30922c48325c0a364f11f0b4d8a5dd40ebc/lean/mathlib/Unification/Rivals/EntanglementSpacetime.lean) via CutPrice. The resistance formula is supplied. Capacity is an abstract cost, with no conversion to heat or claim of dynamical convergence. These finite entropy constraints do not establish AdS/CFT.

Run from the Workshop root with the imported library built. The exact Python control checks three reductions and 13,824 integer tripods, including 6,072 strict improvements.

~~~sh
python3 -B checks/cut-readout/check_cut_state.py
src="$PWD/checks/cut-readout"
out=$(mktemp -d)
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true --root="$src" -o "$out/CutPrice.olean" "$src/CutPrice.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -j1 -DwarningAsError=true "$2"' sh "$out" "$src/CutState.lean"
~~~
