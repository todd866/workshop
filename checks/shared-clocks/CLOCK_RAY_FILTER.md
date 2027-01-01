# When does a three-way phase relation win a resource contest?

[Inheritance model](CLOCK_RAY_WEAVE.md) · [Lean](RayFilter.lean) · [Reproduce](check_ray_filter.py) · [Index](README.md)

Give two groups of three rotors one unit of energy to route through their contacts. A series path needs three gates open together. A parallel path can use either of two gates, so opening both can waste an opportunity. The only return is energy stored before the receiver fills.

**At a 20% share of series encounters, the winning organisation preserves a three-way relation while every pair has independent uniform starting phases.** The least spread in positive speeds attaining that optimum has ratios 1, 4, 7. Independent starts instead favour 1, 3, 9 at their own minimum speed cost. Increasing the series share past $1088/3623$ (about 30.03%) makes full alignment optimal.

There is a barrier to adoption. In the two-type example below the better collective arrangement loses when rare. It can invade if just over 9% of encounters are guaranteed to be with its own kind.

## What competes?

An organisation has three angles with uniform initial law on a translate of a connected subtorus $H$ of the three-torus. We require $H$ to contain the common rotation direction. This leaves the absolute phase unspecified. Its constant angular velocities are tangent to $H$. These are restrictions on the competing families. They permit fully independent motion, any one primitive integer relation invariant under common rotation, or rigid rotation.

Two independently prepared members of a type meet in opposite rotational orientations with velocities $v,-v$, where all components of $v$ are positive. They use the same offset convention. Their relative angles start uniformly on $H$, since the offsets cancel. This is how two populations with the same inherited sign in [RayWeave](CLOCK_RAY_WEAVE.md) can present a zero relative difference even though the individual difference angles are nonzero. The $n=3,d=2$ case there has exactly this constraint. Here the kinetics and the load are specified separately.

Meter the unit input uniformly over one turn of the slowest relative shaft, ending when all three have completed at least one turn. Thus for angular progress $0\le t\le 2\pi$,

$$\theta(t)=\phi+tw,\qquad w=v/\min_i v_i.$$

No external frequency is prescribed. The metering device and the one-turn encounter rule are supplied. Each side can have the same rotor kinetic energy by scaling its velocity to unit length for unit inertias. Yield is per encounter. Encounter duration, switching work, preparation, and the cost of maintaining those velocities against back reaction are outside the comparison.

One gate passes the fraction $h(x)=((1+\cos x)/2)^2$. In each encounter select one route independently of the phases.

* With probability $r$, use the series transmission $S=h_1h_2h_3$.
* Otherwise use a uniformly chosen pair with transmission $P_{ij}=h_i+(1-h_i)h_j$. The second gate can capture what the first missed.

For example a real orthogonal splitter with first column $(\sqrt h,\sqrt{1-h})$ can implement each fraction for one incoming channel. Use distinct outgoing paths and sum energies. Retaining every output makes the fixed-angle splitting invertible. This ideal kinematic model does not derive an autonomous rotor drive or the thermodynamics of reusing the receiver.

Write $X$ for transmitted energy, the average of the route over this turn. The receiver has independent uniform capacity on $[0,1]$. Storing the smaller of arrival and capacity gives conditional mean $U(X)=X-X^2/2$. For each route,

$$\mathbb E U(X)=U(\mathbb E X)-\tfrac12\operatorname{Var}(X).$$

The random initial mounting matters. A reliable delivery loses less to overflow. With unlimited capacity the variance penalty vanishes and the speed selection below disappears.

## Which relations earn energy?

A uniform start on $H$ stays uniform under the allowed velocities. Hence mean route energy is an integral over $H$. Applying the variance bound separately to each route gives the following ceilings. All are attained. The last column uses $r=1/5$.

| Relative starting law | Mean series × 4096 | Pairs locked | Example speeds | Mean stored |
|---|---:|---:|---|---:|
| Independent, or a plane invisible to the gates | 216 | 0 | 1, 3, 9 for independent | 0.349234 |
| $\theta_1-2\theta_2+\theta_3=0$ up to permutation | 248 | 0 | 1, 4, 7 | **0.350708** |
| One equal pair | 420 | 1 | 1, 1, 5 | 0.342235 |
| All equal | 924 | 3 | 1, 1, 1 | 0.330434 |

For any unlocked pair the mean parallel transmission is $2496/4096$. For a locked pair it is $1952/4096$. A plane invisible to the gates shares the independent ceiling. Its admissible speeds can differ from the displayed free example.

Here is the classification. In frequency order $-2,-1,0,1,2$, the complex Fourier coefficients of $h$ are $(1,4,6,4,1)/16$. Integrating a character over a connected subtorus gives zero unless the character restricts to the constant one, by translation invariance. On a plane its integer index must be a multiple of the primitive normal. The normal sums to zero by rotation invariance.

* With one zero component the primitive normal fixes an equal pair.
* For three nonzero components to fit in the Fourier box, the only possibilities up to sign and permutation are $(1,-2,1)$. This conclusion comes from the gate bandwidth. No test for a preferred relation appears in the return.
* All other planes have the independent means. The only admissible line is the diagonal.

For instance the three-way plane adds $2\cdot4^2/16^3$ to $(6/16)^3$ in series. Each pair still projects onto the whole two-torus. On the diagonal the series average is $\binom{12}6/4^6$. For one locked pair the two-gate moment is $70/256$. Substitution gives the table.

For a row with series numerator $s$ and $k$ locked pairs, the ceiling is

$$r U(s/4096)+(1-r)\big((3-k)U(2496/4096)+kU(1952/4096)\big)/3.$$

The three-way plane beats the independent mean for every $r>0$. Its ceiling crosses the diagonal at $1088/3623$. The pair row is below the winner on both sides. At $r=0$ every law with no locked pair can reach the same ceiling, and at the crossing both leading types tie.

## Why a shared period emerges

Consider the series branch for $r>0$. The one-turn average of mode $m$ multiplies its coefficient by

$$J(m\cdot w)=\frac{1}{2\pi}\int_0^{2\pi}e^{it m\cdot w}\,dt.$$

This is zero precisely at nonzero integers. Modes with the same restriction to $H$ have the same temporal frequency because $w$ is tangent. Their positive series coefficients add. Every single-site first harmonic is nonconstant on $H$. Consequently a flat series delivery across starts requires **each speed ratio to be an integer**. It also requires every zero-frequency mode in the box to be constant on $H$. These two conditions suffice for all routes because the parallel spectra lie in the same box. Each admissible plane can meet them by choosing a positive integer tangent vector outside the finitely many unwanted resonance lines, with one coordinate 1. Indeed take the common direction plus a large positive integer times a nonconstant integer tangent vector shifted to have minimum zero. Unwanted modes constant along that vector have nonzero sum, and every other unwanted mode excludes at most one multiplier.

On the winning plane, reorder the endpoints so that $w=(1,1+q,1+2q)$ for $q\ge0$. The only optimal spacings are **integers $q\ge3$**. For $q=0,1,2$ unwanted resonances include respectively $(1,-1,0),(2,-1,0),(2,1,-1)$. For $q\ge3$ write the frequency as $i+4j+7k+(q-3)(j+2k)$. In the box $[-2,2]^3$, the first part is strictly positive when $j+2k>0$ and strictly negative when $j+2k<0$, by the integer bounds. When $j+2k=0$, zero frequency requires $i=k$. The surviving modes are exactly the allowed multiples.

At the same slowest rate the least sum of squared speeds is therefore $66$ at $(1,4,7)$. Equal speeds on that same plane with random offsets store only $0.346979$ at $r=1/5$. Every optimal relative trajectory here repeats in one slow turn. **The two-dimensional family of starting phases is explored across encounters. A single winning trajectory is periodic.** Competitive benefit here does not require a dense orbit on the torus.

## Where a geometric ladder comes from

For independent starts on $n$ angles, take an analogous series gate with strictly positive coefficients throughout $[-p,p]$ and none outside, $p\ge1$. For example use $h=((1+\cos x)/2)^p$. Perfectly repeatable delivery across all starts holds exactly when the normalised speeds are integers and all the digit sums

$$\sum_{j=1}^n a_j w_j,\qquad a_j\in\{0,\ldots,p\}$$

are distinct. Indeed differences of digit vectors fill the entire Fourier box. Any collision gives an unwanted stationary harmonic. These integers arise from repeatability and the one-turn rule.

For $N=(p+1)^n$ sort the sums as $x_0<\dots<x_{N-1}$. Their variance under uniform digits is $p(p+2)\sum w_j^2/12$ by independence. Each gap $x_j-x_i$ for $j>i$ is at least $j-i$. Summing squared differences over all pairs gives

$$\sum w_j^2\ \ge\ \frac{N^2-1}{p(p+2)}.$$

Equality requires consecutive sums starting at zero. The smallest weight must be 1. If the first $k$ sorted weights cover $0,\ldots,(p+1)^k-1$ uniquely, the next weight cannot be smaller than $(p+1)^k$ without a collision or larger without a gap. Induction yields the unique minimum up to permutation, $1,(p+1),\ldots,(p+1)^{n-1}$. For three gates with $p=2$, the minimum squared speed sum falls from 91 to 66 when the inherited plane is allowed. The plane permits some digit collisions. This contact model supplies a mechanism for selecting a geometric ladder under a speed budget. It establishes neither matrix multiplication nor a nine-fourths exponent.

## Can the winner invade?

Let $W,F$ be the optimal three-way and free returns at $r=1/5$, using $(1,4,7)$ and $(1,3,9)$ respectively. Scale the two speeds to equal kinetic energy before pairing. A mixed encounter has a uniform full-torus start by the independent free partner. Its relative rate vector is proportional to

$$(1,4,7)/\sqrt{66}+(1,3,9)/\sqrt{91}.$$

Normalise by its first entry as before. Its second component is strictly between 3 and 4, so the series delivery has positive variance. The mixed return $C$ is strictly below $F$, even though its mean incoming series and parallel energies agree with the free case. For each route with coefficients $b_m$ the variance is $\sum_{m\ne0}|b_m J(m\cdot w)|^2$ by orthogonality. Numerically $C\approx0.34908753$.

Assume equal sharing of stored energy, equal encounter counts, faithful inheritance of type, and propagation proportional to expected share. The common factor of one half cancels. With probability $a$ the partner is of the same type, otherwise drawn randomly from a population with three-way fraction $x$. The difference of expected returns is

$$a(W-C)-(F-C)+(1-a)x(W+F-2C).$$

Positive difference increases the fraction for $0<x<1$ by the proportional update. Under random mixing the three-way type grows exactly above $(F-C)/(W+F-2C)\approx 8.27\%$. Its limiting advantage as $x$ tends to zero is positive exactly when $a>(F-C)/(W-C)\approx 9.02\%$. Neutrality at the latter equality concerns the limit only.

The thresholds assume those particular two speeds and mixing rules. They compare group types. The model does not derive assortment, account for a selfish change within a group, evolve the gears from arbitrary initial mechanics or demonstrate spontaneous emergence of physical time. The energy source is supplied. The shared period and the dependence of stored work on the order of the phase relation are consequences within that setup.

## Checks

[RayFilter.lean](RayFilter.lean) checks 25 steps including the variance identity for finite mixtures, gate expansion, bounded integer classification, switch and resonance inequalities, the packing bound given the sorted gaps and variance formula, and selection thresholds given the returns. The integration, classification of subtori, necessity of integer winding, digit variance and equality case are written arguments.

[check_ray_filter.py](check_ray_filter.py) uses rational Fourier arithmetic for the four rows, 33 spacings and 625 direction controls. It checks 655 speed tuples in seven finite energy searches. The mixed encounter and 9,999 update checks use floating point. The reported decimal invasion thresholds are numerical illustrations.

~~~sh
lake env lean -j1 -DwarningAsError=true RayFilter.lean
python3 -B check_ray_filter.py
~~~

Use Lean 4.36.0 with Mathlib and Python 3.10 or newer with assertions enabled.
