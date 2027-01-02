# How much information can the timing record carry?

[Lean](ActionBit.lean) · [Checks](check_action_bit.py) · [Short arc](ACTION_ARC.md) · [Shell schedule](ACTION_APERTURE.md)

The short-arc construction made one label rare. Here we hold the dimensionless decay per tick $q>0$ fixed and allow the phase width to vary. In the ideal model a fully hidden fair binary label is impossible for $q\le1.5$ and possible for $q\ge8$. These are sufficient tests on opposite sides. They do not locate the transition exactly.

For a binary label let $p\le1/2$ be the smaller probability. The supremum over all allowed spectra satisfies

$$\min\left(\tfrac12,\frac{\sqrt{1+q}-1}{\sqrt{1+q}+1}\right)
\le p_*(q)\le q/4+q^2/4.$$

In particular $p_*(q)=q/4+O(q^2)$ as $q$ goes to zero. For example at $q=0.01$ the smaller probability can reach 0.00248758 (rounded) and cannot exceed 0.002525. The maximum binary label entropy is consequently $(q/4)\log_2(1/q)+O(q)$ bits. No claim about heat or communication capacity of an arbitrary quantum channel is implied.

## What is hidden

As in [ActionMark](ACTION_MARK.md), attach a pointer controlled by the branch phase. Each label occupies one of finitely many orthogonal pointer states, with a single fixed vector per label. Let the corresponding spectral submeasures have masses $p_j$. For fresh preparations tested at integer tick $k$, the unmarked probability is the squared modulus of the sum of their Fourier coefficients. Tracing the pointer gives the sum of squared moduli. Require both probabilities to equal $1/(1+qk)$ for every **positive** integer $k$. The original-state test at zero changes by

$$D=1-\sum_j p_j^2.$$

For a binary record $D=2p(1-p)$. The label is perfectly readable from the pointer. Hiding applies only to this particular whole-tick test on the system alone.

## A width-independent obstruction

Define $B_n(q)=n+2\sum_{k=1}^{n-1}(n-k)(-1)^k/(1+qk)$. For each submeasure integrate the nonnegative kernel $|\sum_{l=0}^{n-1}(-e^{ix})^l|^2$ against two copies of that submeasure, using their phase difference as $x$. Sum over labels. The result is $B_n(q)-nD$, hence $D\le B_n(q)/n$. If only the marked readings at ticks 1 through $n-1$ are known within $\epsilon$ of target, add $(n-1)\epsilon$ to this upper bound.

With $s$ an exponential variable of mean one and $r=e^{-qs}$ we have $\mathbb E r^k=1/(1+qk)$. The [alternating sum identity](ACTION_APERTURE.md) gives

$$B_n(q)/n=\mathbb E\left[\frac{1-r}{1+r}+\frac{2r(1-(-r)^n)}{n(1+r)^2}\right].$$

The second term lies between zero and $1/n$. Thus $D\le H(q)=\mathbb E[(1-r)/(1+r)]\le q/2$ by the tangent inequality for hyperbolic tangent. Since $p\le1/2$, first $p\le q/2$, then $p\le q/4+p^2\le q/4+q^2/4$. Also $H$ is increasing and $H(3/2)\le B_{64}(3/2)/64<0.499271$ by exact rational arithmetic. This excludes $D=1/2$ through $q=3/2$.

## A constructive lower bound

Take $Z$ standard normal and $r=e^{-q Z^2/2}$. Mix the positive circular densities $(1-r^2)/(1-2r\cos x+r^2)$ relative to $dx/(2\pi)$ over $Z$. By the geometric series and Gaussian integration the $k$th coefficient is $\mathbb E r^{|k|}=1/\sqrt{1+q|k|}$. Every density is at least $(1-r)/(1+r)$. Convexity, or the tangent inequality in Lean, gives a uniform floor of at least $(1-b)/(1+b)$ for $b=\mathbb E r=1/\sqrt{1+q}$.

Set $p$ to the smaller of that guaranteed floor and one half. Subtract the constant $p$ from the mixture and place the removed uniform mass on another full turn separated by a positive gap. Each positive integer sees zero amplitude from this second turn. Marking the bands leaves all those returns unchanged. The gap allows continuous Lipschitz interpolation of the pointer outside the support. At $q\ge8$ the construction gives a fair bit. For small $q$, the floor is at least $(1-b)/2\ge q/4-q^2/4$, which gives the matching leading order.

## Many labels and the cost of distinguishing them

Split the removed mass among $m$ separated uniform turns of equal weight. The same cancellation survives. The initial loss becomes $1-(1-p)^2-p^2/m$ and label entropy is $h_2(p)+p\log_2 m$, where $h_2$ is binary entropy. Thus the width-independent loss bound alone cannot cap the number of bits. This family spends increasing phase width and assumes an increasing pointer dimension.

Conversely, for a pointer with fixed Lipschitz constant $L$ per unit phase and width $A$, any $m+1$ occupied orthogonal labels require $m\sqrt2\le LA$. Choose one phase per label, sort them and sum the consecutive separations. Under the [serial gravitating shell assumptions](ACTION_APERTURE.md) this implies

$$3\sqrt3\,t_P^2 m\sqrt2\le L\Delta^2.$$

This conditional detector bound is independent of the construction. A bound on sensitivity per unit physical delay need not fix $L$ as the apparatus changes. The shell model assumes coherent mass branches and omits the cost of preparing and reading the pointer. The result does not show that nature selects these spectra or that the record is invisible between ticks.

## Checks

Lean verifies the alternating estimate, tangent and limiting inequalities, scalar probability bounds, density comparisons, entropy splitting and spacing algebra. Kernel integration, the Gaussian mixture and the spectral construction are written proofs. Python checks 441 finite bounds with rational arithmetic, including the exclusion at $3/2$. It integrates the mixture coefficients numerically at seven decay rates and tests 896 combinations of harmonic, decay and label count. Its 64-point uniform quadrature is used only for harmonics 1 through 32. A finite grid would eventually recur.

~~~bash
python3 -B checks/shared-clocks/check_action_bit.py
d=$(mktemp -d)
cp checks/shared-clocks/Action{Aperture,Bit}.lean "$d/"
cd lean/mathlib
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -j1 -DwarningAsError=true -o ActionAperture.olean ActionAperture.lean; lean -j1 -DwarningAsError=true ActionBit.lean' _ "$d"
~~~
