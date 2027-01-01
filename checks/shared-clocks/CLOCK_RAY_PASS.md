# Can a trio pass its phase relationship to two new trios?

[Energy contest and matched contact](CLOCK_RAY_DOCK.md) · [Lean](RayPass.lean) · [Reproduce](check_ray_pass.py) · [Index](README.md)

Three wheels can carry a joint phase $Q=\theta_1-2\theta_2+\theta_3$ even while all three turn at different rates. In [RayDock](CLOCK_RAY_DOCK.md) the population inherited $Q$ by assumption. Here two fresh trios acquire their settings through three elastic contacts. The first gets the donor's setting exactly. The second gets it with an error determined by the spacing of available stops. Each keeps two motions of its own.

**One exact copy per family can still lose the population's shared phase.** In the same energy contest, one randomly located stop per family washes out an initial bias. A rack of 2,048 equally spaced stops with a fresh random orientation suffices for any small cosine bias to grow and persist. The number is a conservative sufficient bound. We do not know the minimum.

## The contacts

Use the ideal differential $g=(1,-2,1)$, three unit inertias and the matched sliders of RayDock. The shaft speed is $g\cdot v$ and its effective inertia is $1/6$. At equality of two lifted shaft angles a frictionless elastic contact exchanges their normal speeds. With incoming rotor vectors $a,b$ the outgoing vectors are $a-kg,b+kg$ for $k=g\cdot(a-b)/6$. This preserves total kinetic energy and the two tangential components of each trio. The same exchange with a free slider of inertia $1/6$ is the earlier single-shaft rule.

Start with a donor whose shaft is stationary at $x$. Its wheels can be moving. Two incoming trios have nonzero shaft speeds $u,v$. The rack has $M$ resting sliders, one at each stop. Only the first slider encountered is used. Arrange three one-pass couplings in this order, with each next contact enabled by the preceding one.

| Contact | Donor speed | First trio | Used slider | Second trio |
|---|---:|---:|---:|---:|
| Start | 0 | $u$ | 0 | $v$ |
| First trio reaches donor | $u$ | 0 | 0 | $v$ |
| Donor reaches next stop | 0 | 0 | $u$ | $v$ |
| Second trio reaches donor | $v$ | 0 | $u$ | 0 |

The donor retires. After contact each new trio has a stationary shaft. Matching angles modulo one turn suffices. With the contacts enabled as specified the two arrivals take at most one turn each, and the donor travels at most $h=2\pi/M$ before it reaches a stop. Coincident starts can be excluded as null events. There is no timed trigger or parent setting written onto the rack. The order, switches, matched inertias and allocation of donor and receiver roles are supplied. The calculation reverses the free flights and impulses given the reverse itinerary and all outgoing states. It does not construct a reversible switch controller.

This route uses one resting auxiliary shaft. With only the three trios, any sequence of equal-inertia shaft exchanges permutes $(0,u,v)$. For nonzero $u,v$ it cannot leave two stationary shafts. This obstruction concerns exchanges alone.

## What is passed on?

Draw new velocities from the normalised RayDock box. Independently choose the first arrival's sign fairly by either keeping its velocity $a$ or reflecting it to $a-(g\cdot a)g/3$. Reflection preserves the incoming norm and the outgoing tangential vector. It allows either direction of travel, including some negative incoming component speeds. All outgoing velocities of the new trios are exactly the positive projections used in RayDock. Both normal energies leave with the spent donor and slider. Debiting both costs at most $1/5472$ per two recruits. Each recruit brings its own initial kinetic energy.

Take the rack origin uniformly modulo $h$, independently for each family and independent of all settings. The distance along the chosen direction to the next stop is uniform on $[0,h]$. Thus the two outputs have settings $x$ and $x+E$ modulo $2\pi$, with $E$ uniform on $[-h,h]$. Neither fresh trio is prepared with a prescribed angle. A founding stationary shaft itself can be prepared at an independent uniform angle with one RayDock contact. This procedure alone produces no systematic bias.

The contact times depend on normal phases and rates. Conditional on them, the two free angular coordinates of each arrival are still uniform on its phase plane for independent uniform starts. The flights only translate those coordinates. Conditional on the setting every pair of wheel angles in the trio remains independent and uniform. Fresh velocities have the same projected law regardless of the handedness, donor setting or offset. With independent continuous draws as in RayDock, $n$ recruits generically have $2n$ rationally independent frequencies. Sharing the relation leaves no requirement of a common return.

## Resource selection with imperfect transmission

Consider an infinite, randomly mixing population. Count both recipients equally. Weight donor families by expected net energy from the RayDock one-turn encounter, with two independent participants, equal sharing and one normal-energy debit per participant from its own preparation. Use the ensemble mean over fresh speeds conditional on settings. This is pooled allocation within setting classes. Individual speed differences do not select which descendants are kept within a class. Siblings have correlated settings, and encounters use independent samples from the population. Persistent sibling pairing would change the law.

In units of $5D^2$ with $D=4096$, that earlier calculation gives the net kernel at setting difference $d$,

$$K(d)=C+B\cos d-J\cos(2d),\qquad
43264\le B\le 32D,\quad 0\le J\le784.$$

The expected return divided by $5D^2$ lies between $0.34$ and $1/2$. Indeed the linear loss in the series mean is at most $(1-\cos d)/640$ after route weighting. The uniform variance ceiling and both debits in RayDock imply

$$K(d)/(5D^2) > F+1/4500-(1-\cos d)/640,\qquad F=183099/524288.$$

Here $F$ bounds the independent-phase benchmark before preparation costs. Applying one debit at each recruitment accounts for the two outgoing normal energies once. The contest excludes fabrication, stocking idle sliders, resetting the rack, gate back reaction, contact control, delay and turnover. The advantage below is too small to presume those costs are negligible.

Let $p$ be the phase density relative to uniform measure on the circle. Write $f=K*p$ for the expected return, $p_s=pf/\mathbb E_p f$ for the selected density and $U_h$ for the wrapped uniform error. The new density is

$$p_{\rm next}=\tfrac12 p_s+\tfrac12 U_h*p_s.$$

This is a generational resource allocation model. The energy changes the share of occupied sites. A literal mechanism manufacturing the trios or paying for the rack from the return is still missing.

## Why a small initial bias survives

Choose the origin at the peak of $p=1+\epsilon\cos x$ with $0<\epsilon\le1$. More generally suppose $p$ is even and nonincreasing in angular distance from zero. Set $z=\cos x$, $m=\mathbb E_p z$ and $t=\mathbb E_p\cos(2x)$. Such a density mixes uniforms on centred arcs by slicing it into superlevel sets. On an arc of half-width $a$ the moments are $s=\sin(a)/a$ and $s\cos a$. Thus $|t|\le m$. Moreover $3s\le2+\cos a$ because the function $a(2+\cos a)-3\sin a$ and its first two derivatives vanish at zero and its third derivative is $a\sin a\ge0$ on $[0,\pi]$. Hence by convexity

$$t\ge3m^2-2m,\qquad \operatorname{Var}(z)\ge(1-m)^2/2.$$

The fitness $f(z)=C+Bmz-Jt(2z^2-1)$ has slopes between $40128m$ and $(32D+4\cdot784)m$. Selection preserves the density class. So does averaging over a centred arc when $h\le\pi$. For example the derivative of the sliding average has the sign of $p_s(x+h)-p_s(x-h)$ almost everywhere, nonpositive on $[0,\pi]$ by circular distance. For $M=1$ averaging gives a constant instead.

Taking an independent copy of $z$ and averaging the product of the two differences in $z$ and $f$ gives twice their covariance. Thus the selected first moment satisfies

$$m_s=m+\frac{\operatorname{Cov}_p(z,f)}{\mathbb E_p f}
\ge m[1+A(1-m)^2],\qquad A=\frac{40128}{2\cdot41943040}.$$

The two contacts with recipients give $m_{\rm next}=\rho m_s$ with $\rho=(1+\sin(h)/h)/2$. For $M\ge2048$, $\sin h\ge h-h^3/6$ and $\pi<22/7$ give $\rho\ge1-(44/(7\cdot2048))^2/12$. With that lower factor the displayed cubic gives

* For $0<m\le19/20$, $m_{\rm next}\ge(1+1/3000000)m$.
* For $m\ge19/20$, $m_{\rm next}\ge19/20$.

Consequently every stated positive bias crosses the threshold in finite generations and stays above it. The lower bound can be slow. For independent draws $\mathbb E\cos(x-y)=m^2$, so the expected net return eventually exceeds $F+1/15000$ per encounter. Exact uniformity stays uniform. The argument gives neither finite-population escape from symmetry nor convergence to a point.

At $M=1$ instead $\rho=1/2$. The upper slope bound, $\operatorname{Var}(z)\le1$ and the return floor imply $m_{\rm next}\le0.503m$. Even perfect fidelity in one recipient cannot prevent decay of this collective bias.

## Verification and limits

[RayPass.lean](RayPass.lean) verifies 19 algebraic steps including the elastic update, exchange obstruction, error and moment inequalities, and conditional growth and decay constants. The contact design, phase-plane law, arc mixture, population dynamics and integration of the [earlier Fourier estimate](CLOCK_RAY_DOCK.md) are written arguments. The model copies a single three-way relation while preserving many independent motions. It does not copy a full high-dimensional attractor or explain the origin of time.

Run from this directory with Lean 4.36.0 and Mathlib, and Python 3.10 or newer with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayPass.lean
python3 -B check_ray_pass.py
~~~

The [checks](check_ray_pass.py) use [check_ray_dock.py](check_ray_dock.py) and [check_ray_filter.py](check_ray_filter.py). They replay finite spectral bounds, reverse 5,250 rational three-contact histories with raw rates, and compare 192 numerical first-moment updates using six speed ratios. They do not simulate a finite evolving ecosystem.
