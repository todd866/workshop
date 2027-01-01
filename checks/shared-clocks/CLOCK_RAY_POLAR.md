# Can a recipient learn which phase relationships to restore?

[Shared timing](CLOCK_RAY_LINK.md) · [Restoring dynamics](CLOCK_RAY_GERM.md) · [Local return](CLOCK_RAY_CHIME.md) · [Lean](RayPolar.lean) · [Reproduction](check_ray_polar.py) · [Index](README.md)

Previously every successor already had its parent's collective coupling. Here **the moving signal determines which connections the successor installs**. The recipient has a bank of possible connections. Each connection must collect enough energy to operate a latch. Its only input is the motion of the transmitting group. No wiring label, numerical frequency or shared start phase is sent.

The same instantaneous phases can support every candidate wiring. Watching the differences evolve resolves the ambiguity when the rates are sufficiently separated. In a fixed frequency band, evenly spaced rates allow a learning time proportional to group size. Independent uniform rates require time proportional to its square for the same fixed reliability under bounded worst-case errors. The distinction concerns a particular channel and operating conditions, including the cost of a wrongly installed connection.

## Which part of the interaction can change?

Use $k=16$ blocks of four oscillators. For the scaling argument take powers of two $k\ge2$. Let $x=p-q$, $y=u-v$ and $h=Hx$, where $H$ is the Walsh matrix, $HH^T=kI$. A wiring is a permutation $\rho$ of the features and an independent sign $s_i$ at each output. Write $(Dx)_i=s_i h_{\rho(i)}$, $z=y-Dx$, $m=p+q-u-v$. Angles are in radians. With $A=(-D,D,I,-I)$ and $C=(I,I,-I,-I)$ use the supplied dynamics

$$\dot\theta=\omega-\frac{\kappa}{2(k+1)}A^T\sin(2z)-\frac{\lambda}{4}C^T\sin(4m).$$

The contacts select $D$ as well as the branch labels of $z$ and $m$. There are $2^{16}16!=1{,}371{,}195{,}958{,}099{,}968{,}000$ possible couplings on labelled ports. They are genuinely different vector fields. At zero the cross derivative from $x$ to $\dot y$ is $2\kappa D/(k+1)$. A change of sign or row changes that response. On the other hand $AA^T=2(k+1)I$ and $AC^T=0$ for all of them. The stability and contact argument of [RayGerm](CLOCK_RAY_GERM.md) therefore applies unchanged for $k=16$ once the correct law is installed.

Fixing $z,m$ and the block sums still allows an arbitrary change $w$ in the rate of $y$ with accompanying change $D^Tw/k$ in the rate of $x$. These $k$ directions preserve the phase relationships. Small changes within strict rate margins preserve successful signalling. The receiver need not inherit the particular frequencies of the source.

## How motion pays for a connection

For each output $i$, offer both signs of each feature $h_j$. Split a finite energy supply equally among these $2k^2$ candidate routes. A route interferes equal amplitude waves with phases $2y_i$ and $2s h_j$. In units of the route's input power, the two outputs have powers

$$\cos^2(y_i-s h_j),\qquad \sin^2(y_i-s h_j).$$

Only the first output feeds its store. For each row, the first store to pay the installation price latches that connection and blocks further writes. The stores start empty at local contact with the signal. Unused power and surplus are unavailable. The device supplies phase multiplication, sensing, route labels, inhibition and the same general restoring hardware at each site. It has no comparison against the true wiring and no access to a clock. Assume errors at the final comparison are continuous and bounded by $\varepsilon=0.01$ radians. A bound on individual input phases alone would need to account for the Walsh sums.

Let $T$ be the guaranteed interval available to learn, with price $173T/200$ in units of one route's power. This is an energy threshold chosen at design time. Each true residual satisfies $z_i=\pi b_i+e_i$ with $|e_i|\le1/4$ throughout that interval. Natural rates stay constant in the differences. The shaft drive and spring act equally within a block.

Set $d_i=(D\omega_x)_i$, with $\omega_x=\omega_p-\omega_q$ and $\omega_y=\omega_u-\omega_v$. From the two difference equations,

$$\dot y_i=\omega_{y,i}-\frac{\kappa}{k+1}\sin(2z_i),\qquad
\dot z_i=\omega_{y,i}-d_i-\kappa\sin(2z_i).$$

Consequently $Y_i=y_i-z_i/(k+1)$ advances **exactly** at the constant rate $r_i=(k\omega_{y,i}+d_i)/(k+1)$, even during phase restoration. A candidate compares $y_i$ with $\sigma(Dx)_l$ for some $l$ and $\sigma=\pm1$. Its argument before readout error is

$$Y_i-\sigma Y_l+\frac{z_i+\sigma k z_l}{k+1}.$$

The constant branch offsets join the initial phase. The remaining perturbation, including readout, has magnitude at most $0.26$. This reduces the race to two integral bounds proved in [Lean](RayPolar.lean).

* The correct route sees a multiple of $\pi$ plus an error of at most $0.26$. Its credit at $0.95T$ is at least $0.95T(1-0.26^2)=0.88578T$, above the price $0.865T$.
* A wrong route has the form $a+vt+e(t)$, $v=r_i-\sigma r_l$. Since $\cos^2$ is 1-Lipschitz, its credit by $T$ is at most $T/2+1/(2|v|)+0.26T$. For $|v|T\ge8$ this is at most $0.8225T$, below price. This includes the opposite sign on the correct feature, where $v=2r_i$.

Nonnegative powers make these endpoint bounds sufficient for the first crossing. Thus if all signed rates $\{+r_i,-r_i\}$ have pairwise separation at least $8/T$ counting multiplicity, each row chooses correctly without checking the other rows. No global matching algorithm is needed. Any price strictly between $0.8225T$ and $0.88578T$ works under these bounds.

## A budget in the existing relay

Use [RayLink](CLOCK_RAY_LINK.md) with four physical time units per packet. The local store needs three units at full power. Before its own packet begins, the other senders can have supplied at most one unit to that port, by the mean-square bound on the entire input. Subsequent power is at most one. Thus no local phase transfer can occur less than $T=2$ after that port starts. The winning latches are ready by 1.9. Routing and latch actuation must fit in the remaining margin. The final phase contact uses the current source angles.

Take a third disjoint spring pair in addition to RayLink's two. At the same shaft inertia $4B$ and minimum gap one, it can capture $B$ by the same quarter period. Wait for all three. This covers a four-unit pilot with input power $B/2048$ per route for 512 routes, each requiring $173B/204800$ to latch. The pilot runs beside the pooled energy packet. Its power is separate. This conditional example assumes ideal conversion, nonloading phase modulation, isolated layers, compatible ports and no unpriced delays. No cost for synthesising the bank has been derived.

An open operating region exists. Take $\omega_x=0$ and assign the natural $y$ rates $5,10,\ldots,80$ in any order with $\kappa=1000$, $\omega_m=0$ and $\lambda\ge1$. Then $|\dot z_i+\kappa\sin(2z_i)|\le80$ for any wiring and the signed gaps exceed four. The strict inequalities allow perturbations. Recovery before each launch uses the earlier [return and error margins](CLOCK_RAY_CHIME.md), with the additional capture wait bounded as before. The receiver can choose a different order of rates independently of the incoming wiring. This example deliberately supplies favourable spacing. The next calculation asks what that buys.

## The price of crowding

Consider only these pilot comparisons before the phase transfer. Assume positive rates in $[a,a+W]$ with $a,W>0$. Require recovery of the entire signed wiring with bounded comparison errors, allowing arbitrary starting phases. Take the wiring uniform and independent of the rates for the probability statements. Success probability is over the wiring, any randomised decoder and, where specified, the draw of rates. The error may depend on the true system. This is a worst-case noise guarantee.

**A pair that cannot be separated.** Fix the rates and use $\omega_x=0$, $\omega_{y,i}=(k+1)r_i/k$, and sufficiently strong restoration. Start with $h=0$ and $y_i$ at its own settled $z_i$ for these natural rates. The same initial angles work for every wiring. Each $y_i$ advances at $r_i$, while feature $\rho(i)$ advances at $s_i r_i$. This is an exact solution with constant $z$. The setting phases and block sums can be held common across the alternatives.

Exchange two assigned features, keeping each sign attached to its feature. The two $y$ histories remain identical. Each affected comparison changes by at most $|r_i-r_l|t$. If $|r_i-r_l|T\le2\varepsilon$, the midpoint of the two lifted histories is an allowed observation in both worlds at every time. This is true simultaneously for all comparisons. Even a decoder given the entire noisy comparison trajectory and the rates cannot always tell them apart. For a fixed close pair, the swap pairs all signed wirings without fixed points. Averaged over this uniform prior, any decoder succeeds at most half the time against this choice of errors. At exact equality there is ambiguity even at infinite precision. With all rates equal, even if the feature signs are revealed, the $k!$ assignments give identical comparisons in this family.

**Designed rates.** Some pair is at distance at most $W/(k-1)$. Thus $WT>2\varepsilon(k-1)$ is necessary to guarantee more than half success in the worst initial configuration. Equal spacing suffices once $WT\ge8(k-1)$ and $aT\ge4$. These are order bounds with different constants.

**Independent uniform rates.** For a gap $g\ge0$, the probability of no pair closer than $g$ is

$$P(g)=\left(1-\frac{(k-1)g}{W}\right)_+^k.$$

Indeed, sort the rates and subtract $(i-1)g$ from the $i$th. The ordered region becomes a simplex of width $W-(k-1)g$ with unchanged volume element. If the width is negative, the event is impossible. For $aT\ge4$ the latch rule guarantees at least $P(8/T)$ success. No decoder can guarantee more than $(1+P(2\varepsilon/T))/2$. For the latter, choose the first close pair by sorted rates alone so that the same swap is used in both worlds. Exact ties at the boundary have zero probability.

For $0\le x\le1$, $1-kx\le(1-x)^k\le1/(1+kx)$. Consequently

| Rate design | Necessary for 90% success | Sufficient for 90% success, also requiring $aT\ge4$ |
|---|---:|---:|
| Optimally placed in a band | $WT>2\varepsilon(k-1)$ | $WT\ge8(k-1)$ |
| Independent uniform draws | $WT>2\varepsilon k(k-1)$ | $WT\ge80k(k-1)$ |

In the second row, failing the necessary inequality caps success at $3/4$, including the zero-volume case. For fixed positive error and bandwidth, learning time thus grows linearly versus quadratically. This is a bound on the pilot channel with scalable energy thresholds. Increasing $k$ changes the number of routes, and increasing $T$ at fixed input power costs more energy. The four-unit relay and its 48-bit contact estimate were only claimed at $k=16$. Unrestricted coding of the wiring in initial phases, additional probes or a different error model can evade the lower bound.

## What was checked?

[Lean](RayPolar.lean) proves the two continuous integral estimates, the signed-rate reduction for the integral, scalar identities and error budgets for the 16-block model, the midpoint inequality, the spacing sum and the probability inequalities. The dynamics, circuit composition, indistinguishability pairing, simplex volume and resulting time orders are written arguments. There is no claim that the candidate connections self-assemble, that rate spacing evolves, or that the entire copying process is reversible. The splitter can conserve power, while storage, inhibition, fresh latches and phase restoration supply directionality.

[Python](check_ray_polar.py) checks the Walsh identity, 120 swap controls, 49,465 grid cases and 9,999 rational inequalities. It also follows the phase differences through 32 seeded chains of 16 contacts each, testing all 512 candidate routes at each handoff. It evaluates scalar restoration in floating point, treats the recovered offset as settled for analytic integration of the pilot, and varies the recipient rates and phase errors. The contact times are supplied within the allowed window. It does not simulate the springs, population competition or a full 64-port device. Identical-rate and frozen controls have multiple qualifying routes.

Run here with Python 3.10+ and Workshop's Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_polar.py
file="$PWD/RayPolar.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
