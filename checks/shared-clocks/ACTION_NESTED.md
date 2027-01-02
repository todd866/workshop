# Can a second shell supply the clock at fixed total mass?

[Lean](ActionNested.lean) · [Checks](check_action_nested.py) · [Reset budget](ACTION_BUDGET.md) · [One shell](ACTION_RECOIL.md)

## What competition can tell apart

Give each type in each group a trial energy $E>0$, a finite allowance $B$, and a reset cost $L>0$. Reversible phase advance adds $Et/H$ to a phase, with unknown positive action scale $H$. Any periodic useful fraction $g$ may include an initial offset or describe the output of the reversible pair mixer in the budget note for fixed amplitude ratio. The reproductive weight is

$$w=\lfloor B/E\rfloor\max(0,g(Et/H)-L/E).$$

A funded trial pays for one reset from the useful port. The ideal symmetric independent fair-bit memory convention gives $L=k_BT\ln 2$ for erasing a used bit. Registration itself need not erase anything. We assume fresh substrate per generation and fixed type inheritance.

For frequencies $p_{gi}$ let $Q_g=\sum_i p_{gi}w_{gi}$ and $P_g=\sum_i p_{gi}$. Groups receive share $Q_g/\sum_a Q_a$. Within each group half is allocated by contribution and half by previous membership. Thus zero contributors can survive in productive groups. Extinct groups get zero. Interpret as population frequencies while total output is positive.

Lean proves exact invariance for every finite number of rounds under $(t,H)\mapsto(ct,cH)$ for any $c>0$, leaving all energies, the bath and the budget fixed. The proof even allows nonperiodic responses. The same substitution works for every type-specific action scaled together. This rules out determining an absolute action from these outcomes alone. It leaves open selection of relative scales. An independently fixed delay, a rate cost or another time standard would change the question. The clock and energy-to-phase rule are assumed. Only the phase step is reversible.

## A fixed-mass example with four internal readings

This separate construction illustrates what the scale ambiguity means for conditional states. Use geometric units and measure energies in units of inner radius $r$. Take static shells at $r,2r$, flat interior and exterior ADM mass $r/2$. Use the ordinary positive-root junction branch, with branch-dependent supports. For context see [concentric shells](https://arxiv.org/abs/2407.02718) and [interacting quantum clocks](https://arxiv.org/abs/1712.00081).

Set $k=(22,11,9,0)$ in binary order $00,01,10,11$, $f_k=21/20+ks$, $n_k=\sqrt{f_k^2-1}$, $W_k=1-n_k$. Lean brackets a root of $n_{22}+n_0-n_{11}-n_9=0$ between 0.001 and 0.004. Thus the inner proper energies are sums of two binary contributions plus an offset. All are strictly between zero and one. The middle mass is $m=W-W^2/2$, so $\sqrt{1-m}=f/\sqrt2$. The outer proper energy $V=\sqrt2(f-1)$ gives the same total on every branch,

$$m+V\sqrt{1-m}-V^2/4=1/2.$$

Assume a diagonal mass operator, orthogonal outer levels and the stationary pure state $\sum_k |ij(k)\rangle |V_k\rangle/2$. Project the outer register onto the equal superposition with phases $\exp(-i rV_k t/H)$. At $t=j\Delta$, $\Delta=\pi H/(2\sqrt2 rs)$, the conditional inner amplitudes up to a common phase are $i^{j(k-22)}/2$. The residues exhaust four classes, so these four reference readings are orthogonal and equiprobable. The unnormalised amplitude determinants are 0, −2, 0, −2. After normalisation the two inner labels are alternately separable and maximally entangled. Dephasing the initial branches instead gives the same reading frequencies and a maximally mixed conditional inner state at every reading.

These are correlations within one prepared state. The spectrum was engineered. We have assumed coherence, tensor factors and access to the reference basis. We have not derived a physical measurement commuting with the constraint, shell stability, causal communication in one tick, or a quantum theory of gravity. The fixed mass example supplies an energy gap. Turning that gap into seconds still requires $H$ or an independent timing experiment. The group contest does not evolve these shells.

## Reproduction

From the repository Lean environment run

~~~bash
cd lean/mathlib
lake env lean -DwarningAsError=true ../../checks/shared-clocks/ActionNested.lean
python3 -B ../../checks/shared-clocks/check_action_nested.py
~~~

Lean checks the root, lapse range, energy identities, finite complex table, phase reversal and score and population invariance. The junction interpretation, phase-to-table calculation and quantum interpretation are written arguments. Python recomputes the spectrum and conditional states numerically and checks eight generations of two groups with two types each using rational arithmetic. Varying action alone at fixed delay changes this example.
