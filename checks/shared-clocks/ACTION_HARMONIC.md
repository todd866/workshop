# Is there a single threshold for hiding a fair timing bit?

[Lean](ActionHarmonic.lean) · [Rational certificate](check_action_harmonic.py) · [Previous bounds](ACTION_BIT.md)

With unrestricted spectral width, the fair-bit question has one transition. In the model below it is possible exactly for $q\ge q_*$, where

$$1.71<q_*\le2.45.$$

The previous bounds were 1.5 and 8. The improvement uses the phase relation at the first two harmonics to obstruct hiding, then shares the first and third harmonics across the two labels to construct it.

## Assumptions and reduction

Use the [real pointer model](ACTION_MARK.md) with two orthogonal fixed label vectors. Each label has mass one half. Conditional on the label, let $a_k,b_k$ be the Fourier coefficients of the two probability measures on the phase circle, using $e^{ikx}$. Unmarked and marked probabilities are respectively $|a_k+b_k|^2/4$ and $(|a_k|^2+|b_k|^2)/4$. Equality to the target $1/(1+qk)$ at every integer $k\ge1$ is equivalent to

$$\operatorname{Re}(a_k\overline{b_k})=0,\qquad |a_k|^2+|b_k|^2=4/(1+qk).$$

The equivalence is exact with unrestricted width. Reduce the two physical bands modulo one turn to get the measures. Conversely put each measure on a separate full turn with a positive gap and rotate the pointer across that gap. This lift can use any available width above two turns. Integer harmonics are unchanged when each phase is lifted by an integer multiple of a turn. Choose the representative of each phase in its designated interval, including when the interval starts at a noninteger turn. This need not preserve fractional-time observations or the minimum required shell mass.

## Why feasibility persists

Suppose a pair works at $q$ and take $Q>q$. Convolve both measures with the same circular probability law having coefficients

$$t_k=\sqrt{\frac{1+qk}{1+Qk}}.$$

This multiplies both complex amplitudes by $t_k$, preserving orthogonality and giving the new power. To construct the law use a Poisson number of independent angular jumps. The mixing intensity on $s>0$ is

$$\lambda(s)=\frac{e^{-s/Q}-e^{-s/q}}{2s}.$$

This is positive with finite integral $\tfrac12\log(Q/q)$. Use that integral as the Poisson mean and draw each $s$ with density proportional to the intensity. Conditional on $s$, draw the angle from the circular Poisson kernel with radius $e^{-s}$, whose $k$th coefficient is $e^{-ks}$. The sum of the jumps modulo one turn has coefficient $\exp(\int_0^\infty(e^{-ks}-1)\lambda(s)\,ds)=t_k$ by the exponential series. The log integrals follow by integrating $e^{-us}$ first over a finite interval of positive rates $u$, then over $s$. No physical randomisation during evolution is required.

The set of probability measures on the compact circle is sequentially compact for weak convergence. Along any sequence of feasible parameters converging to a positive limit, take a jointly convergent subsequence of the two measures. Every fixed Fourier coefficient passes to the limit by continuity. The same pair therefore satisfies every constraint at the limit. This proves attainment once the following bounds are established. The limiting measures need not have densities.

## Two samples rule out 1.71

For a unit complex random variable $Z$ with mean $a_1$,

$$|a_2-a_1^2|=|\mathbb E(Z-a_1)^2|\le\mathbb E|Z-a_1|^2=1-|a_1|^2.$$

The second measure has the same disk constraint. Orthogonality gives $|a_1^2-b_1^2|=|a_1|^2+|b_1|^2$ and $|a_2-b_2|=\sqrt{|a_2|^2+|b_2|^2}$. The triangle inequality between the disk centres forces

$$\frac8{1+q}-2\le\frac2{\sqrt{1+2q}}.$$

At $q=171/100$ the left side exceeds 0.952 and the right side is below 0.952. Upward closure excludes all smaller positive parameters for the full law.

## A positive pair at 2.45

Here use **half-mass** densities relative to $dx/(2\pi)$, so their coefficients are $a_k/2,b_k/2$. Fix $q=49/20$. Write $r=\exp(-qZ^2/2)$ for standard normal $Z$, $m_j=\mathbb E r^j=(1+qj)^{-1/2}$ and

$$F(c)=\mathbb E\frac{1-r^2}{1-2cr+r^2}.$$

As in [ActionBit](ACTION_BIT.md), $F(\cos x)$ has mass one and Fourier coefficients $m_j$. It may diverge at a point. Set $v_1=7/25$, $v_3=3/100$, all other positive $v_j=0$, and $d_j=2(m_j-\sqrt{m_j^2-v_j^2})$. Choose

$$f_1(x)=F(\cos x)-1/2-d_1\cos x-d_3\cos(3x),$$

$$f_2(x)=1/2+2v_1\sin x+2v_3\sin(3x).$$

The coefficients are $\sqrt{m_j^2-v_j^2}$ and $i v_j$ respectively at positive ticks. Squared moduli add to the exact target. Both densities integrate to one half. For $s=\sin x$ the second density factors as $(1+s)(25+12s-12s^2)/50$, nonnegative on the whole interval.

For the first, the accompanying standard-library Python certificate bounds a continuum via 1,024 rational cells in $c=\cos x$. On a cell with left endpoint $l$, $F(c)\ge F(l)$. For $z=1-2lr+r^2$ we have $0<z\le4$ almost surely. Replace $1/z$ by the lower polynomial $\sum_{j=0}^{47}(1-z/4)^j/4$. Integrating the resulting polynomial in $r$ only requires $m_0$ through $m_{96}$. Each radical is enclosed by consecutive multiples of $10^{-60}$ using integer square roots. Bound the two subtractions from above using the cell width and the derivative bound nine for $4c^3-3c$. With outward rounding, every cell gives $f_1>0.0015177$. No sampling assumption or floating-point tolerance enters that test.

## Verification boundary

Lean checks the complex-coordinate algebra, scalar disk comparison and exclusion, sine density, truncation and cell inequalities, and coefficient rescaling. Python certifies positivity of the other density. Measure compactness, convolution, expectation steps, the spectral lift and assembly of the theorem are written mathematics. No threshold for fixed bandwidth, biological selection rule or derivation of quantum kinematics is claimed.

~~~bash
python3 -B checks/shared-clocks/check_action_harmonic.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/shared-clocks/ActionHarmonic.lean
~~~
