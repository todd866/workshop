# Can a reversible reservoir produce the phase bias?

[Lean](ActionBath.lean) · [Exact tours](check_action_bath.py) · [Exchange criterion](ACTION_EXCHANGE.md)

The previous comparison assumed that a string with higher aggregate phase rate is less probable. Here the preference comes from counting configurations along one reversible orbit. It has plateaus, yet it suffices for the common-action conclusion when arbitrarily large finite assemblies are available.

## A rule for spending capacity

Use the [static clock conventions](ACTION_EXCHANGE.md). Write $x=Nu/(Mv)$ for the redshifted rate ratio and $y=NE/(MF)$ for the energy gap ratio. For $k$ sites of the first type and $m$ of the second, a binary string with $i,j$ excitations has total rate $z=ix+j$ in units of the second rate.

**Assumption.** The substrate charges one integer unit per started unit of total rate. With integer capacity $R\ge\lceil kx+m\rceil$, two labelled nonnegative integer counters hold the remainder in every possible split. Exactly

$$W_R(z)=R+1-\lceil z\rceil$$

states complete this string. A single counter instead gives exactly one completion. The rate charge is an input. No energy gap, preferred action, exponential distribution or temperature occurs in the counting rule.

## A finite permutation that samples every completion

Make a vertex for every string and allowed first-counter value. The second counter is determined. Connect adjacent counter values at fixed string. At counter zero, connect each nonzero string to the string obtained by clearing its lowest set bit. These edges form a tree. Every vertex reaches the all-zero root by first lowering the counter and then clearing bits, with exactly one parent for every nonroot vertex.

Each vertex has the same cyclic list of ports, two for the counter and one per bit. Traverse the selected edge to its reverse port, or stay at an unused port. Then advance the port by one modulo the list length. Both operations are permutations. The procedure visits all vertex-port states in one cycle. To see why, start with isolated vertices, each a cycle of ports. Adding a tree edge swaps the two successor destinations at its endpoint ports. Since its endpoints are in separate components this joins two cycles into one. Repeat over all edges.

Every string therefore occurs with frequency proportional to $W_R$. Any initial port gives the same full-period counts. Each step changes at most one bit or one counter unit. The bit rule still inspects lower bits and the construction supplies a port order, a step parameter and a capacity rule. A uniform sample over the cycle gives a diagonal ensemble. A definite initial state stays definite under the permutation. Lean's variation identity rules out full-state relaxation to uniform by permutations alone.

## What the bath forces under the swap test

Compare the two strings with all first sites excited or all second sites excited. Up to a positive normalization their expected energy drop under interchange is

$$[W_R(kx)-W_R(m)](ky-m).$$

A strict ordering conflict could be hidden by rounding. Replicate the two bundles an integer $d>1/|kx-m|$ times within a single larger bath. Their total rates then differ by more than one, so their completion counts are strictly ordered. The energy ordering is unchanged. This is a larger prepared assembly, not a tensor product of independent small baths.

Consequently **no positive drop for every finite assembly and admissible capacity is equivalent to $E/u=F/v$**. The Lean theorem `ActionBath.clocks` imports the previous exchange proof. The result holds for real positive rates including irrational ratios. It does not require one fixed finite apparatus to resolve every discrepancy. With one counter all drops vanish for arbitrary ratios.

For $k=3,m=4,x=1,y=3/2,R=7$ the two-counter cycle has 5,184 states. The strings occur 45 and 36 times. The mean energy drop is $1/1152$ of the second redshifted gap. With one counter they occur nine times each, giving zero.

## Physical limits

Apply the ideal site swap **after decoupling** the prepared register from the counters, in a space allowing either site string with the same reservoir state. Swapping sites alone inside the constrained shell generally violates the capacity rule. The calculation omits preparation, decoupling and control work. No net work cycle or spontaneous selection of passivity follows. A different capacity charge can change the ratio selected. In particular, charging by energy would align populations with energy by construction. The universal numerical scale and the spacetime geometry remain open.

Lean checks counting, resolution by replication, the conditional equivalence, a capacity-guarded bit flip and the permutation identity. The tree argument is written above. Python exhaustively checks 320 tours totalling 442,134 vertex-port states, including the one-counter controls. It tests classical permutations, which extend linearly to unitary maps on the corresponding finite basis.

From the Workshop root with Mathlib built

~~~sh
python3 -B checks/shared-clocks/check_action_bath.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Exchange,Bath}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionExchange.olean ActionExchange.lean; lean -j1 -DwarningAsError=true ActionBath.lean' _ "$d"
~~~
