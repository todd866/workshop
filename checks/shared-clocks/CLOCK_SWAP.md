# A relative phase survives an unknown final volume

[Endpoint uncertainty](CLOCK_JITTER.md) · [Gravitational reduction](CLOCK_BUDGET.md) · [Scalar checks](ClockSwap.lean) · [Numerical control](clock_swap.py) · Output

The $1/C$ timing scale in the previous example is preparation-dependent. Here two distinguishable sets of matter fields share the same expanding metric and clock charge. Their bare energies match across branches, while their couplings to the clock differ. A fixed exchange measurement retains a signal under **any distribution** of the common endpoint in a fixed compact interval away from zero. This changes both the preparation and the coupling pattern. Uniform coupling would eliminate this exchange signal exactly.

## Match the energy and exchange the loading

Round the population of [the duration example](CLOCK_DURATION.md) down to an even integer $N$. Keep its volume, charge and oscillator scaling, $r=6N\omega/C^2\to1/12$, $C/N\to\infty$. Split the amplitude labels into equal sets A and B. In the reduced Lagrangian replace the clock inertia $V+2KB$ by $V+2(\kappa_A B_A+\kappa_B B_B)$, where $B_i$ sums that group's gradient energies and $0\le\kappa_i\le1$. All gradients still contribute to the ordinary energy. This is an explicit differential interaction with the material clock field. The metric coupling remains common. The unit-coupling and zero-coupling groups can be present in the same model.

Use $\alpha$ for log expansion and $W_i=12VB_i$. With $d=36e^{-6\alpha}/C$, the bare and loaded roots obey
$$
 X^2=(G_0/C)^2=I+(U+W_A+W_B)/C^2,\qquad
 Y^2=(G_\kappa/C)^2=X^2-dZ(I+dZ)^{-1},\quad
 Z=(\kappa_A W_A+\kappa_B W_B)/C^2.
$$
The cutoff removal in [Clock uncut](CLOCK_UNCUT.md) applies with this nonnegative multiplication operator in the inverse. In particular its unscaled numerator is bounded in form by $W_A+W_B$, so the derivative and compactness estimates persist.

Take branch $l$ with A in vacuum and B in first excitations, and branch $h$ with these assignments swapped. Start from their equal positive superposition. Both have $j_0=N/2$ initial excitations and bare fraction $2r\le1/6$. The swap $S$ exchanging matched amplitudes commutes with the bare generator at every volume. Thus the entire bare trajectories satisfy $h(\alpha)=Sl(\alpha)$ exactly, even during squeezing. Every amplitude has opposite parity in the branches, preserved in both theories. Discarding any one amplitude kills their cross term exactly. This last statement concerns branch coherence, not other signatures of the interaction.

## Read the phase without a stored final volume

Let $P$ be parity of the first amplitude of A. Use the Hermitian contraction
$$
 M=\tfrac i2(SP-PS),\qquad E_+=(I+M)/2 .
$$
On the occupied sectors $P$ has signs $+1,-1$ and $M=iSP$ there. The commutator defines a valid observable on the whole space even where anticommutation fails. If $S_j$ swaps pair $j$, then
$$
 M=\tfrac i2[S_1,P]\otimes \bigotimes_{j=2}^{N/2} S_j .
$$
Measure the factors on disjoint pairs and multiply the results. An outcome zero can be converted to a fair coin. This implements the binary effect without undoing the expansion. It still needs access to all pairs at a common endpoint and coherent operations within pairs. For evolved unit branches $l_\kappa,h_\kappa$, the mean is $\operatorname{Im}\langle S l_\kappa,h_\kappa\rangle$ (inner product linear in the second entry). The bare mean is zero. For equal couplings the loaded generator also commutes with $S$, so the mean remains zero exactly for every population and endpoint. Dephasing the initial branches gives zero for every coupling.

## Limiting signal

Write $f(\alpha)=\sqrt{1+e^{2\alpha}/6}$. The bare concentration argument in [Clock jitter](CLOCK_JITTER.md) gives $(X-f)\psi=o(1)$ in norm on either bare branch. To apply the root difference calculation we need the separate gradients. In the dilation frame use a ladder for each group with level $k_i$, parameter $s_i=N/4+j_{0i}$ and $j_i=j_{0i}+2k_i$. Their tensor span contains the bare evolution. Indeed raising and lowering in each group preserve its ladder and $X$ is diagonal in total number. The total ladder at level $k$ lies in $k_A+k_B=k$ by expanding the total raising power.

The previous moment estimates therefore give $k_i/N\to0$ in all fixed moments. The individual diagonal terms in $W_i/C^2$ are $r e^{2\alpha}(j_i+N/4)/N$. The off-diagonal coefficients have size $r e^{2\alpha}\sqrt{(k_i+1)(k_i+s_i)}/N$ on upward edges. Their squared means vanish by the same moment bounds. This also gives the required bound relative to $1+(k_A+k_B)/N$ and bounded second-power norms. Consequently $Z$ concentrates respectively at
$$
 z_l=e^{2\alpha}(\kappa_A+3\kappa_B)/48,\qquad
 z_h=e^{2\alpha}(3\kappa_A+\kappa_B)/48 .
$$
The mixed-root integral of the preceding note gives $l_\kappa=e^{i\theta_l}l+o(1)$ and likewise for $h$, uniformly on compact intervals, with $\theta_i'=18 e^{-6\alpha}z_i/f$ and zero initial phases. Thus
$$
 \boxed{\langle M\rangle_\kappa=\sin\Delta(\alpha)+o(1),\quad
 \Delta(\alpha)=\tfrac34(\kappa_A-\kappa_B)
 \int_0^\alpha \frac{e^{-4u}}{\sqrt{1+e^{2u}/6}}\,du .}
$$
Among swap-related assignments of $N/2$ first excitations and $N/2$ vacua, putting $k$ excitations in A instead of zero multiplies this signed contrast by $1-4k/N$ with the phase orientation defined by the assignment and its swap. This follows by subtracting the two diagonal loadings. A parity used to label those branches must have its sign chosen accordingly. The extreme assignments maximise absolute contrast in this restricted family.

For $(\kappa_A,\kappa_B)=(1,0)$ the phase increases from zero and stays below $3/16$. Hence for any endpoint law supported in $[a,b]$, $0<a\le b<\infty$, even varying with population, the limiting inferior of the plus-probability shift is at least $\sin\Delta(a)/2$. For $a=0.05$ this is about 0.015675. A conservative bound above 0.015 follows from $e^{-4u}\ge1-4u$, $f(u)<1.1$ through 0.05 and $\sin x\ge x-x^3/6$ on this interval. No distributional shape or individual endpoint tag enters this bound. It concerns common endpoint uncertainty, not independent timing offsets across pairs.

## Checks and interpretation

Seven Lean statements check scalar algebra, the allocation bound and positivity. The operator argument is analytical and inherits the assumptions of the uncut and late-limit notes. The two-ladder NumPy test compares an independent propagation of each loaded branch after relabelling the second. It uses $C=24N^{3/2}$ and $r=1/12$, four endpoints, two ladder cutoffs and two step counts changed together. It checks reversed and equal couplings. The finite runs are diagnostics, not error bounds on the continuum calculation.

This provides an internal reference for a phase within a model already ordered by expansion. It does not generate that order. The coupling difference is supplied, so a positive result here cannot establish species-dependent gravitational interactions in nature. The symmetry control also prevents attributing this signal to a universal change of the common clock alone.

[Symmetric charge allocation](CLOCK_CHARGE.md) replaces unequal coefficients with two material clocks and tests their entanglement with the amplitudes.
