# What does a stationary whole pay for several local clocks?

[Lean](ActionJoint.lean) · [Exact checks](check_action_joint.py) · [Local access](ACTION_PORTS.md) · [Earlier relational construction](ACTION_RADAR.md)

With exact additive energy conservation, $g$ disjoint readers of the same $m$ ticks require a reference spanning at least $g(m-1)$ energy steps. At equality even the probabilities are fixed. For four binary readers the five weights are $1,4,6,4,1$ divided by 16. The readers need not start in a product state.

## A state with no running time parameter

Following the [relational time framework](https://arxiv.org/abs/1610.04773), take a single state

$$\sum_i v_i |i\rangle |Q-q_i\rangle,\qquad
q_i=\sum_{a=1}^g k_{ai},\quad p_i=|v_i|^2,\quad \sum_i p_i=1.$$

Labels are nonnegative integer energies in a common unit. The occupied basis indices suffice if the readout operators are compressed to that support. The full state has one total energy $Q$. There is no external sequence of updates.

Condition the reference on a Fourier outcome with bra coefficients proportional to $z^{-jr}$ at reference energy $r$, for a primitive $m$th root $z$. Up to one common phase the reader vector has components $v_i z^{jq_i}$, checked by **relational**. For an ordinary discrete Fourier measurement choose a reference dimension divisible by $m$ and larger than all occupied labels, padding unused levels. Use the $m$ equally spaced outcomes for the conventional negative exponential root. Other outcomes may exist. This avoids treating aliased energies as distinct outcomes of an incomplete measurement.

The phase basis, selected outcomes and their cyclic order are inputs. Reversing the root reverses the labels. This construction does not select an arrow of time.

## Why the full distribution matters

Each reader has a self-adjoint test accepting label zero and rejecting the other $m-1$ conditional vectors exactly. It commutes with outside phase evolution and every diagonal function of the **other readers' exact energy labels**. These are satisfied by separate tensor factors with local energy operators and local tests. No commutation with the reference measurement is charged as a clock resource.

The proof has three steps.

1. **fromReads** inserts arbitrary weights depending on the other labels into the overlap calculation. Fourier cancellation implies that even conditional on those exact labels, the remaining reader's energy modulo $m$ is uniform.
2. Let $A(X)=1+X+\cdots+X^{m-1}$. In a weighted sum of products, replace each factor $mX^k$ by $m(X^k-X^{k\bmod m})+A(X)$. Conditional uniformity preserves the sum at every replacement. Each new factor is divisible by $A$. Consequently $A(X)^g$ divides the reader energy polynomial $\sum_i p_i X^{q_i}$ over the complex numbers. The formal statement **divides** retains a nonzero factor $m^g$.
3. **trimmed** removes any common initial energy offset since $A(0)=1$. The remaining polynomial must have degree at least $g(m-1)$. Reflecting reader energies around $Q$ gives the same width for the reference. At equality the quotient is constant and normalisation fixes it. By **tight** the shifted distribution has generating polynomial

$$\left(\frac{1+X+\cdots+X^{m-1}}m\right)^g.$$

The reference has the same shifted distribution by symmetry. This is the law of a sum of independent uniform digits. It does not identify the underlying state as independent. Width counts gaps in the energy lattice. Only at equality do we infer that every intermediate level is occupied.

## Sharpness and failure control

Use $g$ registers with labels zero through $m-1$, uniform amplitudes and $Q=g(m-1)$. Each conditional vector is a product of Fourier states with the same tick. A local projection onto the uniform vector distinguishes zero from all other ticks. This saturates the bound.

For a control, let $s$ be the sum of a digit tuple and $D=g(m-1)$. Increase its first label by $m\lfloor(D-s)/m\rfloor$. The entire joint residue table is unchanged. All sums now lie between $D-m+1$ and $D$. For $g,m>1$ this is too narrow. The statistics of phases alone miss the loss of local access because the exact energy labels now carry information about the other readers. The integer script checks 24 parameter pairs, including correlated mixtures of shifted cubes.

This prices spectral width under a specified split into readers and reference. It requires exact energy conservation rather than conservation modulo $m$. The result does not price a measurement, bound the number of degenerate states or derive a dimensional energy unit. Lean checks the phase identity, local algebra, polynomial factorisation and bounds. The physical tensor model and sharpness construction are written arguments.

## Reproduce

From Workshop with Mathlib built

~~~bash
python3 -B checks/shared-clocks/check_action_joint.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Budget,Response,Period,Shell,Ticks,Steer,Ports,Joint}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; for f in ActionBudget ActionResponse ActionPeriod ActionShell ActionTicks ActionSteer ActionPorts ActionJoint; do lean -j1 -DwarningAsError=true -o "$f.olean" "$f.lean"; done' _ "$d"
~~~
