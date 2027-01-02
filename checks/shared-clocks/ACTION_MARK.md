# Can the clock keep a crossing record invisible at every later tick?

[Lean](ActionMark.lean) · [Checks](check_action_mark.py) · [Shell schedule](ACTION_APERTURE.md) · [Folded spectrum](ACTION_SURVIVAL.md)

Below one full turn of spectral phase spread, any informative smooth real timing marker must disturb at least one later return probability. Above two turns we can arrange that the clock keeps a binary crossing record and reproduces every positive tick of the reciprocal law. The interval between these bounds is open.

## A timing record with no energy exchange in the model

Retain the coherent static shell postulate of ActionAperture. Write $x=M\Delta/\hbar$ for the mass phase, with support of width $A$. Apply a controlled isometry which leaves each mass branch in place and attaches a real unit pointer $v(x)$ in an initially blank register. The register can be degenerate in energy. We assume control, timing and a retained pointer without including the stress or energy of an actual propagating probe. For crossing delay $\tau=R/N$, the shell relation gives

$$\tau(M)-\tau(F)=\frac{2(M-F)}{NP(N+P)}$$

for lapses $N,P$. Thus a pointer Lipschitz in delay is Lipschitz in phase on a fixed shell bounded away from zero lapse. Denote its phase Lipschitz constant by $L$. We fix the branch phases in this interaction. Arbitrary complex phase kicks are outside the result.

After marking, evolve undisturbed and test the original shell state alone at a chosen tick. Use a fresh preparation for each measurement. With independent phases $x,y$ drawn from the spectral weights, the unmarked probability minus the marked probability is

$$D_k=\mathbb E[\ell(x,y)\cos(k(x-y))],\qquad
\ell=1-\langle v(x),v(y)\rangle=\tfrac12\|v(x)-v(y)\|^2.$$

This follows by expanding the projection and tracing the register. In particular $D_0$ is the mean squared spread about the mean pointer. Zero forces a constant pointer almost surely. The implication is one-way for physical distinguishability, since even a pointer sign can change the shell phase without storing a distinguishable bit.

## Finite test below one turn

Suppose $A<2\pi$. Set $K_n(z)=|\sum_{j=0}^{n-1}e^{ijz}|^2$. The geometric series gives $K_n(z)\sin^2(z/2)\le1$. For $|z|\le A$, the two linear lower bounds on sine give $(1-A/(2\pi))|z|\le\pi|\sin(z/2)|$. Hence

$$\sum_{i,j=0}^{n-1}D_{|i-j|}=\mathbb E[\ell K_n(x-y)]\le C,\qquad C=\frac{\pi^2 L^2}{2(1-A/(2\pi))^2}.$$

If $D_k\ge-\epsilon$ for $1\le k<n$, the diagonal of this sum gives

$$D_0\le C/n+(n-1)\epsilon.$$

Thus exact agreement at every positive tick precludes a retained distinction. More strongly, for $D_0>0$ and $n>C/D_0$, at least one marked probability must **exceed** the original by at least $(D_0-C/n)/(n-1)$. If only the initial state is compared, this later increase is easy to miss. The test applies to any unmarked law. It also applies at arbitrary width when the pointer depends Lipschitz-continuously on phase modulo one turn, by using shortest circular distances and $A=\pi$ in the estimate.

By the previous [shell inequality](ACTION_APERTURE.md), an informative marker invisible at all positive ticks requires $\Delta^2\ge6\sqrt3\pi\,t_P^2$. This uses the serial crossing assumption. No lower bound on fundamental time follows.

## A record hidden by the sampling grid

Use the positive jump construction in [ActionSurvival](ACTION_SURVIVAL.md). Let $B=2\pi/\Delta$ in angular frequency units. Its intensity density on $[B,2B]$ dominates the constant

$$c=\frac{d(1-e^{-1})}{\pi(d^2+4B^2)}>0$$

by restricting the integral to $0<s<1$. Split off an independent Poisson component of this constant density. Adding independent Poisson components adds their characteristic exponents and restores the original law. With probability $w=1-e^{-cB}$ at least one such jump occurs. Conditional on that event the total modulo $B$ is uniform, because adding any independent random variable to a uniform angle preserves uniformity. Otherwise the folded law is some residual distribution.

Keep the residual in the first phase band $[0,2\pi]$. Move the uniform part to $[2\pi+g,4\pi+g]$ for any $g>0$. Its Fourier amplitude vanishes at every nonzero integer tick regardless of the shift. A common positive mass offset is harmless. The unmarked reciprocal return is therefore unchanged. Mark the two bands by orthogonal pointers, interpolating by a quarter turn over the empty delay gap. This is a Lipschitz function of crossing delay with distinguishable outputs. At each positive tick the cross term removed by marking is zero. At zero the loss is $2w(1-w)>0$, so by continuity it is also positive at sufficiently small intermediate times. Access to the whole continuous history would distinguish the cases.

Any allowed phase width greater than $4\pi$ accommodates this separated construction. In the ideal shell schedule it suffices that $\Delta^2>12\sqrt3\pi\,t_P^2$ by taking $R=\Delta/\sqrt3$ and fitting both bands below $R/3$ in mass units with $G=c_{\rm light}=1$. This uses continuous spectral weights. No physical mechanism selecting them is assumed.

## Scope and reproduction

Lean checks the finite diagonal bound, sine estimate, pointwise kernel bound, finite averaging, zero-loss implication, delay identity and scalar controls. The projection formula, geometric series, probability integral, spectral split and shell interpretation are written arguments. Python checks 896 windows and 99 delay identities. Its separate finite control replaces the residual by one atom and the uniform band by equally spaced points. All 243 tested positive ticks before recurrence cancel. A half-tick and the first recurrence reveal the difference. This control does not synthesise the exact reciprocal law.

~~~bash
python3 -B checks/shared-clocks/check_action_mark.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionMark.lean
~~~
