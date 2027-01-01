# Can a frequency mismatch help a rhythm spread?

[Matched pairs](CLOCK_RAY_SPREAD.md) · [Lean steps](RayTune.lean) · [Checks](clock_ray_tune.py) · [Index](README.md)

Two initially unequal oscillators can support one persistent beat. Put two such pairs next to each other and join them with the same passive spring in both directions. Give just one pair the initial vibration. How much reaches the other?

**A small mismatch can help in one direction and hinder in the other.** At a link stiffness of 5% of the local stop stiffness, matched pairs exchange at most about 6.35% in our numerical solution. For a whole interval of scaled frequency offsets, the averaged equations give the following strict bounds.

| Where the vibration starts | Share reaching the other pair |
|---|---:|
| Slower pair | Exceeds 75% at some finite scaled time |
| Faster pair | Stays below 3.5% at all scaled times |

There is a consequence that does not require stopping at the right moment. Across separate two-pair systems with equal initial bound energies, let 49% start on the faster side and 51% on the slower. **The faster side holds a majority on long-time average** in the limiting equations. A conservative lower bound is 50.345%. Numerical cycle averages give about 64.7%.

This is an advantage in retained energy under specified preparations. Nothing copies a phase, pays for synchrony or labels a winning frequency in the equations. The energy moves back and forth. The comparison exchanges which side starts excited. Reversing a trajectory would require reversing the full state, including the waves. There is no one-way spring, source of free energy or claim of evolutionary replication.

[Prior work on targeted energy transfer](https://arxiv.org/abs/cond-mat/0101415) considers how amplitude-dependent frequencies affect exchange between nonlinear oscillators. Here the specific question is what happens to the passive contact model of RaySpread when the available frequencies differ on the scale of its weak interaction.

## How small is the mismatch?

Use the [RaySpread mechanics and encounter law](CLOCK_RAY_SPREAD.md) with two vertices. Each has two different endpoint oscillators attached to semi-infinite chains. Each local stop has unit stiffness and the link potential is $\gamma (|x_0-x_1|-1)_+^2/2$ at the A endpoints, with $\gamma=1/20$. A random site receives a lower-channel pulse of uniform strength in $[0,1]$ on each encounter. Pulse gaps are independent uniform on $[L,2L]$. There is no periodic drive. As before the pulse ensemble, physical time, passive coupling, reservoirs and a single seed are supplied.

Write $\varepsilon$ for the initial bound amplitude at A, $\beta\simeq0.000612576$ for the angular and contact factor of RaySpread, and $\Delta s=\gamma\beta\varepsilon^{3/2}$ for the scaled time step per encounter. Choose the two available angular frequencies so that

$$\Omega_{\rm fast}-\Omega_{\rm slow}=d\,\frac{\Delta s}{3L/2},\qquad 11/4\le d\le 3.$$

Keep one internal coupling at $3/20$ and increase the other slightly. The upper endpoint eigenvalue $b=7/10+g+\sqrt{1/25+g^2}$ gives $\Omega^2=3+b+1/b$ with $b>1$ and positive derivative near this coupling, by the [chain calculation](CLOCK_RAY.md). Thus these frequencies are realisable. Use each pair's own lower-channel pulse normalised to peak one at A. All contact and spectral constants converge to the matched values. The pulse gaps from threshold away from the peak are uniform nearby by continuity of the lower-channel densities in the integral norm, with the lower endpoint eigenvalue separated from the band-edge transition.

This is a **shrinking frequency window**. At fixed $\varepsilon$ take $L\to\infty$ with the indicated mismatch, then take $\varepsilon\to0$ on each fixed scaled time interval. Only after obtaining the limiting equations do we take long-time averages. Holding a nonzero physical mismatch fixed while gaps grow instead gives the silent-neighbour control of RaySpread. Neither argument guarantees performance at a fixed bandwidth or for an infinite physical packet train.

## Phase drift and conserved energy

Use the seeded pair's frequency for the rotating reference. Take $\delta=d$ when the receiver is faster, $\delta=-d$ when slower. Its coefficients rotate by $-\delta\Delta s\,G$ between contacts, where $G$ is the gap divided by its mean. In the long-gap limit the reference phase increment modulo a turn is uniform and independent of $G$. To see this, average a continuous test function over the gap, split it into whole periods and two end pieces, and freeze $G$ on each period. Uniform continuity controls the error. The semi-infinite chains disperse previous local tails as in RaySpread.

Consequently the mean first-order contribution is $-\delta\Delta s\,J u_1$ with $J(a,b)=(-b,a)$. Its extra second moment is $O((\Delta s)^2)$. On bounded sets the change in the leading contact drift from this pre-rotation is also $O((\Delta s)^2)$ by local Lipschitz continuity. RaySpread's stopped martingale and integral comparison therefore give the following averaged equations with $P(v)=v|v|^{3/2}$, $u_0(0)=(1,0)$ and $u_1(0)=0$.

$$u_0'=-J[10P(u_0)+P(u_0-u_1)],\qquad
 u_1'=-J[10P(u_1)+P(u_1-u_0)+\delta u_1].$$

The total squared norm is one. This is the normalised bound energy in the limit since the two frequency and weight factors agree there. Put $y=|u_1|^2$, $D=|u_0-u_1|^2$, $p=7/4$, $F=1-y^p-(1-y)^p$, $z=2\sqrt{y(1-y)}$. The Hamiltonian is the earlier one plus $p\delta y$. Its gradient divided by $2p$ gives the brackets above. Conservation and the determinant identity give

$$D^p=1+10F-p\delta y,\qquad
 (y')^2=D^{3/2}\left[z^2-(D-1)^2\right].$$

The receiver initially moves in quadrature, $u_1'(0)=J u_0(0)$. Hence $y$ starts increasing. Any attainable share must obey

$$(1-z)^p\le 1+10F-p\delta y\le (1+z)^p.$$

At $y=1$ this forces $\delta=0$. The mismatch helps cross an intermediate barrier while forbidding exact full transfer. For a slower receiver the right inequality fails already at $y=7/200$. There $F\ge0.057$ and $(1+z)^p\le1.73$. Continuity rules out all larger shares from the specified start.

## Why a faster receiver crosses three quarters

Both inequalities are strict for $0<y\le3/4$ and $11/4\le\delta\le3$.

For the left inequality, $1+10F-(1-z)^p$ is concave in $y$. Indeed $F,z$ are concave and $1-(1-z)^p$ is increasing and concave in $z$. Its value is zero at zero and exceeds $5.3(3/4)$ at three quarters. The chord gives a lower bound of $5.3y>p\delta y$.

For the right inequality use

$$F\le py-y^{7/4}-\tfrac{21}{32}y^2,\qquad
 (1+z)^p\ge1+pz+\tfrac35 z^2.$$

The first follows by bounding the second derivative of $(1-y)^p$ below by $p(p-1)$. In the second, the second derivative decreases, so the quadratic remainder divided by $z^2$ is smallest at 1, where it exceeds $3/5$.

Set $t=\sqrt{(1-y)/y}$, $b=y^{3/4}$. Subtract $1+10F-p\delta y$ from the right barrier and divide by $y$. The result is bounded below by

$$\tfrac72 t+\tfrac{12}{5}(1-y)-\tfrac{35}2+10b+\tfrac{105}{16}y+\tfrac74\delta.$$

| Interval | Lower bound for $t$ | Lower bound for $b$ |
|---|---:|---:|
| $(0,4/25]$ | $13/4-25y/4$ | $79y/50$ |
| $[4/25,2/5]$ | $14/5-578y/135$ | $y+9/100$ |
| $[2/5,3/4]$ | $2-2y$ | $y+1/20$ |

The first column of bounds follows by multiplying the difference by $1+t^2$ and factoring out a square. The second follows from concavity and the endpoint inequalities checked with rational fourth powers. Substitution gives a uniform lower bound of $7/100$. Thus the speed stays positive on the outward leg through $3/4$. Near zero it is asymptotic to $2\sqrt y$, so passage takes finite time.

## Why timing the observation is unnecessary

Take the faster receiver. Below $y=3/50$ we have $1\le D\le 1+(29/4)y$. For the lower bound use concavity of $F$ from zero to $1/2$, giving $10F\ge20(1-2^{-3/4})y>p\delta y$. For the upper bound use $F\le py$ and $D^p\ge1+p(D-1)$. The speed identity then gives $(y')^2\ge(3/5)y$. Traversing this low-share region takes at most $2\sqrt{(3/50)/(3/5)}<2/3$ per leg.

Every leg also crosses $[1/4,3/4]$. Since $D\le2$ and $z\le1$, the speed is at most $2^{3/4}<2$ there, giving at least $1/4$ time in that interval. Thus each full leg has positive integral of $y-3/50$. Its negative part costs at most $(3/50)(2/3)$ and its positive part contributes at least $(1/4-3/50)/4$.

For completeness, until the first turning point the scalar speed depends only on $y$. If the outward branch never turns, it remains above three quarters once there. At a finite turning point the vectors are collinear since $y'=2D^{3/4}\det(u_0,u_1)$ and a zero difference also implies collinearity. Reflection across their common line reverses $J$ and fixes that state. Uniqueness therefore makes the return leg retrace the same shares. At zero the same argument repeats. This proves the long-time mean lower bound of $3/50$ without a phase-specific stopping rule.

Now let $q$ be the fraction seeded on the fast side. Write $f$ for the mean fraction transferred into a faster receiver and $r$ for that into a slower one, or use the pointwise upper bound for the latter. The limiting lower average share held by faster sites is at least

$$(1-q)\frac{3}{50}+q\left(1-\frac7{200}\right)\ge0.50345\quad\text{for }q\ge0.49.$$

This ensemble has one initial vibration per link. The result does not cover a pair with both sites initially active at arbitrary phases, or selection between many sites on a connected graph. It measures a redistribution of stored energy. Turning that into differential persistence or a self-maintaining common clock requires a further mechanism.

## Reproduction

[RayTune.lean](RayTune.lean) checks 13 algebra and inequality steps including the speed identity, the three rational bounds for $t$, the forward margin conditional on the stated chord bounds, the reverse obstruction, the low-share speed bound and the population arithmetic. The scattering limit, calculus, recurrence and time-average proof are written mathematics.

From a Mathlib project with Lean 4.36.0, run the following with [clock_ray_gain.py](clock_ray_gain.py) beside [clock_ray_tune.py](clock_ray_tune.py).

```sh
lake env lean -j1 -DwarningAsError=true RayTune.lean
python3 -B clock_ray_tune.py
```

The script checks the endpoint bounds by exact rational arithmetic and integrates the complex equations at two resolutions, monitoring both invariants and the scalar speed identity. The following numerical values use the finer step of 0.0001. They illustrate the bounds.

| Scaled offset magnitude | Peak into faster pair | Peak into slower pair | Mean fast share from 49% |
|---:|---:|---:|---:|
| 2.750 | 78.14% | 3.33% | 64.76% |
| 2.875 | 76.95% | 3.26% | 64.75% |
| 3.000 | 75.76% | 3.18% | 64.68% |

At the middle offset, two random leading-impulse runs per direction with $\varepsilon=0.001$ give 76.47–76.48% forward and 3.24–3.29% reverse at the respective predicted first peaks. The runs skip zero impulses geometrically and replace the accumulated gap drift by its mean. They test the random contact approximation, not the full physical wave trains. The two directions reach their peaks at different times.
