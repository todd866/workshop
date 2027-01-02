# Can an infinite oscillator record reproduce a spatial slice of AdS₃?

[Lean](AdSModes.lean) · [Checks](check_ads_modes.py) · [Finite boundary example](CUT_STATE.md)

**One infinite mode family gives the hyperbolic disk metric and the logarithmic interval law of the vacuum CFT on a circle.** Its equal-time distance record is insensitive to an independent phase rotation in every mode. A comparison between two records using a retained phase reference can detect a change invisible within either record. This is a restricted bridge to the static AdS₃/CFT₂ dictionary.

## From the whole to the record

Use a countable complex oscillator space with squared norm given by the sum of squared amplitudes. For $|z|<1$ let

$$F_u(z)_n=u_n z^n/\sqrt n,\qquad n=1,2,\ldots,\qquad |u_n|=1.$$

The label $z$ has two real parameters. The family of common phase choices $u$ has infinitely many. Rotating every mode by its own phase is invertible. The record compares two preparations in the same phase frame by $D(z,w)=\|F_u(z)-F_u(w)\|^2$. Lean sums the infinite series; the zero-index convention for division by zero contributes zero.

$$D=\sum_{n\ge1}\frac{|z^n-w^n|^2}{n}
=\log\frac{|1-z\bar w|^2}{(1-|z|^2)(1-|w|^2)}.$$

Each $u_n$ cancels exactly (**phase_freedom**). Change just mode $j$ between two frames at the same nonzero label. The squared difference becomes $|u_j-v_j|^2|z|^{2j}/j>0$ (**delayed_signal**). This requires a reference carried between frames. Without one, a common rephasing can be purely a change of basis. The record by itself supplies no chronology.

## Why the weight is reciprocal

There is a local variational realization. For a real angular harmonic $n>0$ on a half-cylinder with depth $x$, fix $f(0)=d/n$ and require decay. The action density is

$$f'^2+n^2 f^2=(f'+nf)^2-n(f^2)'.$$

Lean bounds its integral to any finite depth and proves equality for $(d/n)e^{-nx}$ (**least_action**, **attained**). Sending depth to infinity gives minimum $d^2/n$. Apply separately to the real and imaginary components of $d=z^n-w^n$. For $z=r e^{i\alpha}$ and $w=r e^{i\beta}$ the input is the Fourier integral of an interval indicator, up to a unit phase, Fourier convention and smoothing by $r^n$. The mean mode is omitted. The action, circular ordering and harmonic input are assumptions. This is a static minimization, with no energy loss or dynamical selection implied.

## Intrinsic geometry versus the recorded difference

The speed squared of the feature map in a tangent direction $\delta z$ is

$$|\delta z|^2\sum_{n\ge1}n |z|^{2n-2}=\frac{|\delta z|^2}{(1-|z|^2)^2}.$$

The derivative series converges locally uniformly in squared norm by comparison on every closed subdisk. Lean checks the scalar sum (**metric_sum**). Multiplying the induced metric by $4L^2$ gives the Poincaré disk, a constant-time slice of global AdS₃ with radius $L$. Independently, **hyperbolic** proves

$$e^D=1+\frac{|z-w|^2}{(1-|z|^2)(1-|w|^2)}
=\cosh^2\!\left(\frac{\ell(z,w)}{2L}\right),$$

where the last equality uses the standard disk distance formula. Thus the intrinsic geodesic length is $2L\,\operatorname{arcosh}(e^{D/2})$. The squared ambient difference is nonlinear in this length. This logarithmic kernel is familiar from [Dirichlet space, §2.3](https://www.dm.unibo.it/~arcozzi/dirichlet_survey.pdf), with the constant mode removed.

## Boundary dictionary

For distinct unit endpoints $p,q$, the theorem **boundary** gives

$$\lim_{r\uparrow1}\left[D(rp,rq)+2\log(1-r^2)\right]=2\log|p-q|.$$

Use the unit boundary circle and a dimensionless UV cutoff $\epsilon$. Restoring the interval-independent cutoff term gives $2L\log(|p-q|/\epsilon)$ in the geodesic convention. The asymptotic relation $\ell/L=D+2\log 2+o(1)$ accounts for the constant shift between radial conventions. With $\hbar=1$, the RT prescription and $c=3L/(2G)$ give

$$S=\frac{c}{3}\log\frac{2|\sin((\alpha-\beta)/2)|}{\epsilon}.$$

**interval_match** checks the normalization algebra. This is the universal interval dependence up to regulator conventions in [Ryu and Takayanagi, §II](https://arxiv.org/pdf/hep-th/0603001). The calculation supplies no independent value of $c$, no boundary density matrix and no proof that this quadratic cost is a von Neumann entropy.

For two disjoint intervals with cyclic endpoints 1,2,3,4, supply the usual minimum over pairings [as in Headrick, §3.1.3](https://arxiv.org/pdf/1006.0047). The cutoff cancels. The disconnected candidate wins precisely when $|12|\,|34|<|14|\,|23|$, where the bars are chord lengths. By Ptolemy this is cross ratio $|12|\,|34|/(|13|\,|24|)<1/2$. Lean checks the log-product comparison. The choice of admissible surfaces and minimization are inputs.

## A finite-radius failure

Take unit endpoints $(1,0),(0,1),(-3/5,4/5),(-35/37,-12/37)$. The squared chords in order 12,34,14,23 are $2,256/185,144/37,2/5$. Put $t=r^2$. After removing common endpoint costs each oscillator pair contributes $\log((1-t)^2+t|\mathrm{chord}|^2)$. The difference of the disconnected and connected products inside these logarithms factors as

$$\frac{168}{185}t(3-t)(t-1/3).$$

Consequently the oscillator sum prefers disconnected for $0<t<1/3$ and connected for $1/3<t\le1$ (**switch**). At $t=1/4$ the actual sum of disk geodesic lengths for disconnected minus connected is approximately $+0.12585L$, so the intrinsic comparison already prefers connected. This numerical control rules out substituting the raw difference for geodesic length at arbitrary depth. The formulas agree on the limiting boundary choice.

## Verification and limits

Lean proves 19 series, algebra, limit and variational statements. The termwise tangent argument, geometric dictionary, limiting action interpretation and physics identifications are written steps. The following check uses exact arithmetic for 300 pairing comparisons and floating point for the geodesic control, 160 disk pairs and mode perturbations.

~~~sh
python3 -B checks/cut-readout/check_ads_modes.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/AdSModes.lean
~~~

The match concerns a selected two-real-parameter family in an infinite-dimensional space. Deriving the family from competing dynamics, producing Lorentzian time, and reconstructing bulk operators from a boundary field theory remain separate problems. No claim of a derivation of full AdS/CFT or a nine-fourths law follows.
