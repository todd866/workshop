# How narrow can a reciprocal clock be while hiding a record?

[Lean steps](ActionArc.lean) · [Numerical checks](check_action_arc.py) · [Marker bound](ACTION_MARK.md) · [Offset test](ACTION_OFFSET.md)

The infimum phase width is **one turn** when the positive decay parameter may vary. This now holds for reciprocal survival itself. The previous sharp example for general returns had an atom and constant survival after tick zero. Here both spectral components have densities and the target decreases to zero. Neither component has to vanish at the observed ticks.

## Precise scope

Write $x=M\Delta/\hbar$ for mass phase in the [conditional shell model](ACTION_APERTURE.md), or simply use a spectral phase. For $0<a\le1$ and $a\sqrt q\ge64$, there exists a probability law on an interval of width $2\pi+3a$ with a Lipschitz real binary pointer that separates its two occupied bands. For every integer $k\ge1$ the unmarked and marked return probabilities both equal

$$R_k=1/(1+qk).$$

Here $q=d\Delta$ is dimensionless. Marking reduces the time-zero return by $2p(1-p)>0$, where $p$ is the short-band probability. Use independent preparations for different readout times. No erasure is needed for the mathematical marking operation.

The lower bound from ActionMark forbids widths below one turn. Taking $a\downarrow0$ and $q=4096/a^2$ gives the matching infimum. This does **not** prove attainment, a fixed positive amount of hidden information near the infimum, or sharpness at fixed $q$. At fixed $q\ge4096$ the construction gives width at most $2\pi+192/\sqrt q$. The constants are sufficient and deliberately conservative.

## Constructing a short positive component

We first represent $b(k)=(1+qk)^{-1/2}$ for real $k\ge0$ as a mixture of squared sinc functions. Take independent positive variables $Y,Z$ with density $2/(\pi(1+y^2))$ on the positive half-line. Set $c=(1+Y^2)/q$ and $s=cZ$. Given $s$, draw a length $l$ with density $s^3 l^2 e^{-sl}/2$. Given $l$, draw the difference of two independent uniforms on $[0,l]$. This gives a symmetric triangular density on $[-l,l]$ with transform

$$H_l(k)=\left(\frac{\sin(kl/2)}{kl/2}\right)^2.$$

Use the continuous value at zero. Three elementary integrations give

$$\mathbb E[H_l(k)\mid s]=\frac{s^2}{s^2+k^2},\quad
\mathbb E\left[\frac{s^2}{s^2+k^2}\mid c\right]=\frac c{c+k},\quad
\mathbb E\frac c{c+k}=b(k).$$

For the first, integrate $s^3 e^{-sl}(1-\cos kl)/k^2$. For the second, multiply by $2c/(\pi(s^2+c^2))$ and use partial fractions and the arctangent integral. At $c=k$ use continuity by dominated convergence. For the third, cancellation leaves $2/(\pi(1+y^2+qk))$ to integrate over positive $y$.

Keep the subprobability law from $l\le a$, without renormalising. It has mass $p>0$, support in $[-a,a]$ and real Fourier coefficients $u_k=\mathbb E[H_l(k)\mathbf1_{l\le a}]$ with $0<u_k<b(k)$ for $k\ge1$. The strict inequalities follow from the continuous positive length density and isolated sinc zeros. The discarded tail is used only to bound the coefficients.

## Completing the missing power in quadrature

Put $v_k=\sqrt{b(k)^2-u_k^2}$. On $[2a,2a+2\pi]$ take density with respect to $dx/(2\pi)$

$$f(x)=1-p+2\sum_{k\ge1}v_k\sin(kx).$$

Its positive integer coefficients in the $e^{ikx}$ convention are $i v_k$. The two bands have a gap of length $a$. Choose orthogonal pointer states on them and join them by a quarter-circle through the empty gap. A common shift makes all masses positive and changes no return probability. The delay relation in ActionMark lets the pointer be implemented mathematically as a Lipschitz function of delay on this compact range.

Before marking, the squared modulus is $|u_k+i v_k|^2$. After marking and tracing the pointer it is $u_k^2+v_k^2$. Both equal $b(k)^2$. At zero the components instead add as positive real masses $p$ and $1-p$. Since the width is below two turns, [half-tick comparisons](ACTION_OFFSET.md) must expose the record.

## Why the completing density is positive

Write $Q=\sqrt q$. For any $t>0$, on $l\le t$ we have $H_l(1/t)\ge1/3$ by the sine chord bound. Thus $F(t)=\Pr(l\le t)\le3b(1/t)\le3\sqrt t/Q$. In particular $p\le3/(aQ)$. By integrating $l^{-2}=\int_l^\infty2t^{-3}\,dt$ over the discarded lengths,

$$\mathbb E[l^{-2}\mathbf1_{l>a}]\le\int_a^\infty 2t^{-3}F(t)\,dt
\le4/(Qa^{3/2})\le4/(Qa^2).$$

Consequently $b(k)-u_k\le16/(Qa^2k^2)$. Multiplying by $b(k)+u_k\le2/(Q\sqrt k)$ and taking square roots gives $v_k\le6/(aQ k^{5/4})$. The sum of $k^{-5/4}$ is at most five by integral comparison. Hence

$$p+2\sum_{k\ge1}v_k\le63/(aQ)<1.$$

This gives absolute uniform convergence and a strictly positive density, with total mass $1-p$.

## Physical limits and checks

Under the [serial shell assumptions](ACTION_APERTURE.md) and allowing $q$ to vary, the spacing infimum for these hidden reciprocal records is $\sqrt{6\sqrt3\pi}\,t_P$. Every strict excess allows a sufficiently short arc and a common mass shift. The shell prescription assumes coherent static branches and an external readout. This is no claim about a minimum time in nature. The record also becomes weak in the displayed limiting family since $p\le3\sqrt a/Q$ vanishes. No selection mechanism for the spectral weights has been derived.

Lean checks algebra inside the transforms, a small-angle bound, tail and square-root estimates, finite density positivity, the budget inequality, quadrature cancellation, initial loss and width. The probability integrals, infinite series argument and physical interpretation are written proofs.

Python integrates over log rate using the density $2\operatorname{Im}(1-iqs)^{-1/2}/\pi$ with respect to $d\log s$, obtained by integrating the conditional Cauchy density over $Y$. It evaluates the complementary gamma tail analytically, samples a truncated sine series and recovers its Fourier coefficients. For $a=1,1/2,1/4,1/8$ at the sufficient threshold it checks 128 positive harmonics each. The maximum relative probability error was below $4\times10^{-11}$. The first case had $p\approx0.00935$ and initial return loss about 0.01853. These are floating-point controls.

~~~bash
python3 -B checks/shared-clocks/check_action_arc.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionArc.lean
~~~
