# Can a resource contest force a common period across a diverse population?

[Contest and gates](CLOCK_RAY_FILTER.md) · [Inheritance](CLOCK_RAY_WEAVE.md) · [Lean](RayOrbit.lean) · [Checks](check_ray_orbit.py) · [Index](README.md)

Two triples of rotating gates meet at random. The only return is energy stored. A fifth of the time the input goes through all three gates in series. Otherwise it can be caught by either gate of a random pair.

**Every exact maximiser in the stationary model below shares a three-way phase relation and a finite common return time.** We allow a distribution of speeds and angles, including mixtures and singular laws. We do not prescribe the number of competing groups, their frequency ratios, a preferred phase or a menu of phase relations.

There are three qualifications.

* Equal kinetic energy per triple matters for a population-wide period. Even with that assumption, a population can come arbitrarily close to the maximum without a common return.
* Given compatible rates, a small phase bias can grow by energy-weighted reproduction while every pair of angles stays independent. Exact uniformity persists.
* If a population starts with a continuous density of rates, simply reweighting successful triples cannot reach the optimal work, even asymptotically under the stationary scoring rule. A process that adjusts rates would have another job to do.

## The game and the scope of the result

Use the [same encounter](CLOCK_RAY_FILTER.md) with series probability $1/5$. A type is now an arbitrary probability law of a triple $(\theta,v)$ with positive speeds, $\|v\|_2=1$. The norm fixes the kinetic energy at $1/2$ for unit inertias. Draw two triples independently from the law and face them in opposite orientations. Their relative phase starts at $\phi=\theta-\theta'$ and runs as $\phi+tw$, where

$$w=(v+v')/\min_j(v_j+v'_j),\qquad 0\le t\le2\pi.$$

The variable $t$ is angular progress of the slowest relative shaft. Each encounter gets one energy unit metered uniformly over this turn. This stopping rule is supplied. A common physical return time for different triples is an additional conclusion.

Given $v$, the angle law is invariant under common rotation and translation along $v$ for every duration. This is a stationary ensemble with no preferred absolute phase. For instance, average arbitrary starts over an independent uniform common rotation and an independent long free run. A Fourier mode $k$ then averages to zero unless $\sum k_i=0$ and $k\cdot v=0$, by integrating the exponential. We work with the stationary limit, which can give a different answer from a finite wait close to resonance.

Write $h_i=((1+\cos(\phi_i+tw_i))/2)^2$. The route fractions are $h_1 h_2 h_3$ and $h_i+h_j-h_i h_j$. Denote the turn averages by $X$ and $Y_{ij}$. A receiver of independent uniform capacity between zero and one stores an expected $U(z)=z-z^2/2$ from delivery $z$. Put $Y=Y_{ij}$ for a uniformly drawn pair. Our criterion is

$$R=(\mathbb E U(X)+4\mathbb E U(Y))/5.$$

The source, gates, resource metering, random encounters, constant speeds and capacity distribution are assumptions. This is yield per encounter. The model does not charge for building or driving the gates, model their recoil or derive the direction of time.

## A bound that covers mixtures

Let $D=4096$, $M(k)=|\mathbb E e^{ik\cdot\theta}|^2$ and $e_i$ be a coordinate vector. Define

$$A=\sum_{i<j}\left[M(e_i-e_j)+M(2e_i-2e_j)/16\right],\qquad
T=\sum_{i=1}^3 M(\mathbf1-3e_i).$$

For fixed velocities the conditional angle law on each side is stationary under its own motion. Thus the relative phase has the same conditional distribution at every fractional turn, even though the metering speed depends on both velocities. At the start the independent draws give the squared moduli $M$. Common rotation kills all nonzero sums of indices. Expanding the [gate coefficients](CLOCK_RAY_FILTER.md) gives

$$D\mathbb E X=216+192A+32T,\qquad
D\mathbb E Y=2496-512A/3.$$

Set $s=\mathbb E(DX-248)^2$, $u=\mathbb E(DY-2496)^2$ and $W=919359/2621440$. Expanding the receiver function about these two reference deliveries gives an exact accounting identity

$$15D^2(W-R)=1060352A+369408(1-T)+3s/2+6u.$$

The dangerous case is $T>1$. For example, add a uniform common angle to a uniformly chosen multiple of $(0,2\pi/3,4\pi/3)$ with all speeds equal. All three triple harmonics have modulus one. The series mean rises from $248/D$ to $312/D$. But storage falls from about 0.350708 to 0.348975 because the arrivals fluctuate.

Let $p$ be the mass with all three rates equal. For each $i$, let $x_i$ be the mass with unequal rates and $2v_i=v_j+v_k$ for the two other indices. At most one index can qualify outside the equal class. Put $m=\max_i x_i$. Stationarity kills a triple harmonic off its corresponding classes. The triangle inequality then gives

$$T\le\sum_i(p+x_i)^2\le1+2p^2-(1-p)(1-p-m).$$

For the second inequality use $\sum x_i\le1-p$ and $\sum x_i^2\le m\sum x_i$.

When both draws have equal rates within their triples, all relative speeds agree. With $z=\phi_i-\phi_j$, averaging one turn gives $DY_{ij}-2496=-512\cos z-32\cos 2z$. Its square is

$$131584+16384\cos z+131072\cos 2z+16384\cos 3z+512\cos 4z.$$

Every cosine has nonnegative conditional mean because the two draws are independent from the same equal-rate class. Each mean is a squared modulus. The event has probability $p^2$, so $u\ge131584p^2$. Combining the estimates gives

$$\boxed{15D^2(W-R)\ge1060352A+50688p^2+369408(1-p)(1-p-m)+3s/2.}$$

This bound is sharp. The uniform plane with speeds proportional to $(1,4,7)$ from the earlier contest achieves $W$. At equality we must have $p=0$, $m=1$, $A=s=0$. The identity and $T\le1$ then force $T=1$ and $u=0$.

It follows that almost every triple has the **same middle index** and the same phase value $\delta=\theta_1-2\theta_2+\theta_3$ modulo a turn after relabelling. Indeed only one of the three harmonics can survive and its expectation has modulus one. Each conditional angle law is uniform on that plane. Common rotation and motion along the nonconstant arithmetic progression of rates span both directions of the plane. Every pair of starting angles is therefore independent and uniform.

## Why the entire population must recur

At equality every pair of speeds in the support must give constant series delivery on the relative plane. The conditional squared error is continuous in the two positive speed vectors when calculated with uniform relative starts on that plane. It vanishes almost everywhere, hence on the product of the supports, including identical draws of a speed with itself. This last step also covers distributions without atoms.

By the [one-turn harmonic test](CLOCK_RAY_FILTER.md), the relative rates must be proportional to $(1,1+q,1+2q)$ up to endpoint reversal, for an integer $q\ge3$. In brief, the series has positive coefficients in the box $[-2,2]^3$. On the plane all harmonics in one character class add with the same temporal factor. Single-site terms require integer windings. The spacings 0, 1 and 2 leave unwanted stationary harmonics, while larger integers leave only multiples of $(1,-2,1)$.

Apply this to a draw paired with itself. Each individual speed vector is therefore a normalised ladder

$$v(q)=z_q(1,1+q,1+2q),\quad z_q=1/\sqrt{F(q)},\quad F(q)=5q^2+6q+3.$$

All ladders must have the same orientation. With opposite orientations each endpoint sum exceeds $1/2$ because the largest coordinate of a positive unit triple is at least $1/\sqrt3$. Neither endpoint sum exceeds 2. The ratio would be below 4, whereas the required endpoint ratio is at least 7.

Take the smallest spacing $a$ in the support. For every larger spacing $b$ the mixed spacing

$$j=\frac{az_a+bz_b}{z_a+z_b}$$

must be an integer strictly between $a$ and $b$. In particular

$$(j-a)z_a=(b-j)z_b<1/\sqrt5.$$

Only finitely many integers $j$ are possible. For each such $j$, squaring and factoring out $b-a$ gives a unique candidate

$$b=\frac{(2j-a)F(a)+(5a+6)(j-a)^2}{F(a)-5(j-a)^2}.$$

The denominator is strictly positive by the preceding bound. Thus there are finitely many speeds. Moreover $z_b/z_a=(j-a)/(b-j)$ is rational. Choose a common multiple $L$ of the denominators. After physical time $2\pi L/z_a$ every rotor has completed an integer number of turns. This is a return of all free angles, with no requirement for the phases to coincide.

* If $a=3$, only $j=4,5,6$ need checking. None gives an integer $b$. The least spread optimum has one speed vector up to labels.
* Distinct compatible speeds exist. With $a=142$ and $b=15494$ the mixed spacing is exactly 282. Any mixture of these two with the same phase value achieves $W$. The integers can be large despite the three physical rotors per group.

**Limits of the clock conclusion.** Drop equal energy and allow arbitrary positive multiples of $(1,4,7)$. All pair encounters still attain $W$, even for two multipliers with irrational ratio. There is then no common physical period. Even with equal energy, take a single spacing $3+\sqrt2/N$ and the same uniform phase plane. There is no exact return, but bounded continuity of the turn integrals gives $R\to W$. Shortfall bounds on the order of the phase relation do not force exact recurrence.

## Can selection find the phase?

Hold the speeds at a compatible ladder, for example $q=3$. Each individual has a relative phase $\delta$ with the two remaining phase coordinates uniform on its plane. For a pair with phase difference $x$, one turn supplies $DX=216+32\cos x$ and $DY=2496$ for every parallel route. Thus the conditional return multiplied by $83886080$ is

$$K(x)=29295584+124160\cos x-256\cos 2x.$$

Consider a large population with independent random contacts, equal shares and offspring proportional to expected stored energy. Offspring inherit $\delta$ and sample their free phases uniformly. The proportional update and faithful copying are supplied. The [mechanical relay](CLOCK_RAY_WEAVE.md) transmits one of two signs per relation and does not implement arbitrary continuous phase copying.

Suppose the phase density relative to the uniform circle is initially $1+\epsilon\cos x$ for $0<\epsilon\le1$, measuring angles from any chosen bias direction. Write $m_1=\mathbb E\cos x$ and $m_2=\mathbb E\cos 2x$. Symmetry makes the sine moments vanish. With $z=\cos x$ each generation multiplies density by

$$f(z)=29295584+124160m_1 z-256m_2(2z^2-1)$$

and normalises to total mass one. No individual reads the group moments.

1. For any even density increasing in $z$, $|m_2|\le m_1$. Split it into superlevel sets, each a central arc $[-b,b]$. The cosine integrals are $2\sin b$ and $\sin 2b$, giving the inequality after integration over levels.
2. Hence for $z>w$, $f(z)-f(w)\ge123136m_1(z-w)$. The multiplier is positive and increasing, so the density retains that form. The next $m_1$ is at least the old one because $\operatorname{Cov}(z,f(z))\ge0$, by averaging $(z-w)(f(z)-f(w))/2$ over independent draws. Thus $m_1\ge\epsilon/2$ throughout.
3. For any $-1<c<d<1$, the mass ratio of $z\le c$ to $z\ge d$ is multiplied each generation by at most

$$1-\frac{123136\,(\epsilon/2)(d-c)}{30000000}<1.$$

Here $f$ is at most 30000000. The higher cap has positive initial mass. Therefore the phase distribution converges weakly to a point at the original bias direction. The mean stored energy tends to $W$. At every generation each pair of angles still has a uniform joint law. The collective phase becomes ordered while every such pair remains uninformative about it.

For $\epsilon=0.01$, numerical quadrature gives $m_1$ of about 0.005 initially, 0.318 after 2,000 generations and 0.925 after 4,000. At $\epsilon=0$ the density stays exactly uniform. The argument works for arbitrarily weak positive bias, with no uniform time to reach a given concentration.

## Where selection fails

A smooth speed distribution on the positive unit sphere assigns zero probability to every exact arithmetic progression. In the stationary ensemble $T=0$ then and $p=0$. Using $s\ge(192A-32)^2$ in the exact identity gives $R\le183099/524288$, strictly below $W$. Any finite number of updates that only reweight the same speed law preserves those null sets. The uniform gap in achieved return consequently persists along the whole sequence, even if its weak limit concentrates on resonant speeds. Taking a stationary average first matters here.

A mechanism that creates the speed relation from initially unrelated rates, maintains it against perturbations and reproduces it at a competitive cost remains open. The result gives an exact condition on a winning population and a conditional route to phase selection. It does not derive a universal clock or irreversible chronology.

## Verification

[RayOrbit.lean](RayOrbit.lean) checks 26 algebraic steps covering the energy accounting, concentration bound, equality implications, mixed speed constraints, finite common denominator argument and phase selection inequalities. The integrals, statements about probability laws and supports, inference of integer winding from flat delivery, and convergence are written arguments. [RayFilter.lean](RayFilter.lean) supplies the earlier harmonic box checks.

[check_ray_orbit.py](check_ray_orbit.py) uses [the previous gate spectra](check_ray_filter.py). It checks 495 stationary mixtures with rational Fourier arithmetic at integer relative windings, including the three-offset control. That check fixes the slowest speed across types to test the general energy inequality. A separate equal-energy calculation enumerates every compatible larger partner for smallest spacing 3 through 300. The 128 and 256 point quadratures of the phase update are numerical controls.

~~~sh
lake env lean -j1 -DwarningAsError=true RayOrbit.lean
python3 -B check_ray_orbit.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or newer with assertions enabled.
