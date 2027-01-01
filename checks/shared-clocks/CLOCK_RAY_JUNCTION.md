# Can equal inputs decide which pair keeps a clock?

[Capture mechanism](CLOCK_RAY_CATCH.md) · [Lean steps](RayJunction.lean) · [Reproduction](clock_ray_junction.py) · [Index](README.md)

Give four incoming waves the same energy. Each alone is too small to start a lasting vibration. Let them pass through a fixed reversible junction on their way to four identical pairs of unequal oscillators.

* With simultaneous arrivals, one negative pulse and three positive pulses start a clock at the address of the negative pulse.
* Moving the negative sign moves the clock. Reversing all four signs leaves no clock, because each local contact responds only to positive displacement.
* With independent fair signs the success probability is **one quarter**. No fixed real orthogonal mixer on these four pulse channels does better under the assumptions below. With no mixing it is zero.

This supplies an allocation mechanism for [the previous energy calculation](CLOCK_RAY_CATCH.md). Nothing chooses a destination, compares signals or copies a site. The junction and pulse family are supplied. The new limitation is timing. In the same units, at amplitude excess $10^{-4}$ and independent uniform arrival times on $[0,1]$, the four-port probability lies between $6.79$ and $6.94$ in a million.

## A physical junction with no switches

Use $N=4$ or $16$ copies of the two-chain system in the [capture note](CLOCK_RAY_CATCH.md), each with $g=3/20$. Every pair has two endpoints A and B with different grounding, a one-sided spring at displacement 1 on each, and two semi-infinite chains. A single protected vibration exists in each pair. It starts empty. Write

$$S=\tfrac12\mathbf{1}\mathbf{1}^T-I_4,\qquad U=S\ \text{or}\ S\otimes S.$$

Here $\mathbf{1}$ is a column of four ones. Each port returns half the sum of the four inputs minus its own input. The map commutes with permutations of the four ports. It is orthogonal and its own inverse.

At one depth cut, replace an ordinary layer of connecting springs with energy $\|x-Sy\|^2/2$, where $x$ and $y$ are neighbouring groups of four coordinates on the near and far side. Apply this separately to both rails. With sixteen addresses arranged in a square, use a layer on rows and one on columns at consecutive depths. Each junction involves just four addresses. These are positive quadratic interactions with signed cross terms. They require the specified mechanical couplings and need not be implementable by ordinary pairwise tension springs alone.

Rotate the coordinates and velocities beyond each cut by its matrix, accumulating the products as depth increases. Kinetic energy, grounding and ordinary springs inside each region are unchanged. The modified springs become ordinary ones. This exact change of variables leaves all endpoint stops untouched and separates the dynamics into $N$ copies of the earlier problem. A far-side pulse vector enters the separated description multiplied by $U$. Reversal acts through the transpose. There is no gated connection, absorption at a splitter or time-dependent routing law.

## Input and energy budget

In the free problem the lower-channel pulse $P(t)$ is the solution from displacement $(1,1/3)$ at the mouths only, with zero velocity at its nominal peak. Its A trace is $\phi(t)$, the cosine transform in the [capture calculation](CLOCK_RAY_CATCH.md), and its energy is 2. Use translated incident packets with signs $\sigma_j\in\{-1,1\}$, times $t_j$ and common amplitude $(1+\delta)/\sqrt N$, where $0<\delta\le10^{-4}$. In the separated coordinates take the free solutions

$$q_i^0(t)=\frac{1+\delta}{\sqrt N}\sum_j U_{ij}\sigma_j P(t-t_j).$$

Start the full equations on this solution before any contact. In the remote past the energy in any fixed number of near layers tends to zero by local dispersion. Undoing the rotations in the far region gives the individual translated packets, each of energy $2(1+\delta)^2/N$. Orthogonality also gives the exact total $2(1+\delta)^2$ at any free time, even for overlapping packets. These input energies refer to incoming channels. The finite-window calculation starts with the wave already partly through the junction.

The lower and upper channels of each pair are orthogonal. Until a stop is touched, no energy can reach the upper channel. A time translation of all packets changes no capture decision.

## Why starting the clock is equivalent to crossing a threshold

Write $H=\sqrt N U$, with entries $\pm1$. The free A trace at address $i$ is

$$X_i(t)=\frac{1+\delta}{N}\sum_j H_{ij}\sigma_j\phi(t-t_j),$$

and B sees one third of it. The earlier bounds give $\phi(t)\le1-t^2$ for $|t|\le1/2$ and $\phi(t)\le1-3/200$ otherwise. We also need $\phi(t)\ge-1+3/1000$. For $|t|\le1$ this follows from the band limit $\sqrt5$. Otherwise use the density floor $1/5$ on $[5/4,2]$. The absolute value of the average cosine there is at most $|\sin z|/z$ for $z=3|t|/8\ge3/8$. This is at most $49/50$ by the fourth-order upper Taylor polynomial up to $10/9$, then by $1/z$. Integrate $1+\cos$ to obtain the bound.

One wrong sign in the sum costs at least $3/(1000N)$ in its unscaled average. Even after multiplication by $1+\delta$ the peak is below 1. Thus **only the address whose row equals the sign vector can respond**. At most one exists. For that row the trace is the unsigned pulse average. To exceed 1, every lag must have magnitude below $1/2$ and in fact $(t-t_j)^2<N\delta$ for every $j$.

Suppose the free trace strictly exceeds 1. Let $t_0$ be the start of its first excursion above 1. Up to $t_0$ the force is zero. During the next unit of time the retarded kernel has norm at most elapsed time. As in the capture note, the largest A force obeys $M\le\delta+M/2$, and B stays below $(1+\delta)/3+\delta$. After that unit every free lag exceeds $1-\sqrt{N\delta}>1/2$. The entire earlier force then changes position by at most $2\delta$, too little to permit any return to contact. These estimates apply up to a putative first violation.

The nonnegative force $f=(x_A-1)_+$ is nonzero on an interval by uniqueness, and is confined to a window of length one. Project onto the bound mode, with $\Omega^2=551/110$ and A weight $W=21/1210$. Since $\cos(\Omega(t-t_0-1/2))>0$ throughout that window,

$$E_{\rm trap}=\tfrac W2\left|\int f(t)e^{-\mathrm i\Omega t}\,dt\right|^2>0.$$

The remaining motion disperses locally. The surviving endpoints oscillate in opposite directions at the same frequency. Conversely, if the free peak never strictly exceeds 1 the free solution remains exact, including at tangency.

## Optimality and higher-order information

For simultaneous arrivals consider any fixed real orthogonal $N$-port mixer acting identically on both rails. Let $s=\sigma/\sqrt N$ and $u$ be one unit row. A negative dot product cannot cause contact because of the lower bound on $\phi$. A hit thus requires $(1+\delta)u\cdot s>1$, equivalently

$$(1+\delta)\|u-s\|^2<2\delta.$$

Since $2\delta/(1+\delta)\le1/N$, every coordinate of $u$ must have the sign of the corresponding coordinate of $s$. Each row can accept at most one word. The $N$ rows of $U$ attain this bound, one distinct word per row. This is an optimum for this input law, mixer class and endpoint threshold. It gives no reason on its own for the particular couplings to evolve.

| Number of ports | Independent signs | Uniform signs of winning parity | Opposite parity |
|---:|---:|---:|---:|
| 4 | 1/4 | 1/2 (odd) | 0 |
| 16 | 1/4096 | 1/2048 (even) | 0 |

Each four-port row has one minus sign. Each sixteen-port row has six. With a fixed parity, every proper subset of signs is uniform because the last unobserved sign can always enforce the required product. Thus **two sources can agree on every proper subset of their inputs and differ in whether a physical clock ever starts**. The table uses simultaneous arrivals. With the same independent random times in both ensembles the parity contrast persists, multiplied by the timing probability below.

## How close in time do the waves need to be?

Condition on a matching sign word. Write $\bar t$ for the average arrival, $R^2=\sum_j(t_j-\bar t)^2$ and $a=9/5$. The second spectral moment is $2a$. Define

$$R_-^2=\frac{N\delta}{(1+\delta)a},\qquad
R_+^2=\frac{N\delta}{(1+\delta)(a-25N\delta/24)}.$$

* $R<R_-$ guarantees capture. Evaluate at $\bar t$ using $\phi(z)\ge1-az^2$.
* Capture requires $R<R_+$. At a strict crossing use $\phi(z)\le1-az^2+25z^4/24$, since the fourth moment is at most 25. Every lag there satisfies $z^2<N\delta$. The sum of squared lags at any time is at least $R^2$.

For independent uniform arrivals on $[0,1]$ put $d=N-1$ and let $V_d$ denote the unit ball volume in dimension $d$. In orthonormal coordinates along and perpendicular to the common-time diagonal, a perpendicular vector $y$ of norm $R$ leaves length $\sqrt N(1-\max y+\min y)_+$ inside the cube. Its range is at most $\sqrt2 R$. Therefore the conditional probability lies between

$$\sqrt N V_d R_-^d(1-\sqrt2 R_-)\quad\text{and}\quad\sqrt N V_d R_+^d.$$

For independent fair signs and these independent arrival times,

$$\Pr(\text{clock})\sim\frac{N}{2^N}\sqrt N V_{N-1}
\left(\frac{5N}{9}\right)^{(N-1)/2}\delta^{(N-1)/2}.$$

The sixteen-port bounds at excess $10^{-4}$ are approximately $4.66\times10^{-27}$ and $4.90\times10^{-27}$. The large penalty reflects independent timings at fixed total packet energy close to threshold. Adding inputs by itself is costly in this regime.

## Timing also sets the energy retained

Put $t_j=\bar t+\sqrt\delta\,d_j$ with bounded centred offsets and $\sigma_t^2=\sum d_j^2/N$. Uniformly for such offsets,

$$\frac{E_{\rm trap}}{\delta^3}\ \longrightarrow\
\frac{28}{3267}\left(1-\frac95\sigma_t^2\right)_+^3.$$

Indeed, wherever the actual force is positive, the free displacement exceeds $1-\delta$ by the unit-window bound. The same lag argument now confines the force to lags of order $\sqrt\delta$ for small enough $\delta$. The retarded correction within this shorter interval is $O(\delta^2)$. At time $\bar t+\sqrt\delta\,u$ the force divided by $\delta$ is thus
$(1-a\sigma_t^2-au^2)_++O(\delta)$ on a common bounded interval containing its support. The positive cap has area proportional to $(1-a\sigma_t^2)_+^{3/2}$. Squaring its Fourier response yields the stated coefficient, including the zero limit at the boundary.

For example, with equal numbers arriving early and late by $\sqrt\delta/2$, the limit is $0.55^3$ of the simultaneous value. The normalized perpendicular offset conditioned on capture, scaled by $\sqrt{N\delta/a}$, becomes uniform on the unit $d$-ball by the two probability bounds and the diagonal length formula. Integrating $(1-r^2)^3$ against $d r^{d-1}\,dr$ gives a mean fraction $48/\big((N+1)(N+3)(N+5)\big)$ of the simultaneous leading energy. This is $16/105$ for four ports. Mean retained energy **including misses** consequently scales as $\delta^{(N+5)/2}$.

## Scope and checks

The resource allocation follows from reversible interference at a fixed junction. The clock frequency is an existing unexcited vibration of the paired network. The incident family, sign and delay laws, stops, junctions and infinite surroundings are assumptions. The model neither trains the junction nor uses successful capture to reorganise later inputs. It uses physical time. It establishes no biological or cosmological mechanism.

[Lean](RayJunction.lean) checks 28 algebraic and finite-count steps, including an injection from successful simultaneous sign words to mixer rows, the matching-row converse, centring, timing inequalities and cap and moment algebra. The wave dynamics, spectral bounds, volume integration and limits are written arguments.

[Python](clock_ray_junction.py) enumerates all 65,552 sign words across the two sizes. It integrates four physical pairs across the modified spring layer in 17 finite-window runs, with linear controls for non-triggering signs, all four addresses, unequal arrivals and step refinement. Long-time persistence uses the infinite-chain proof. Use Python 3.10 or later and Lean 4.36.0 with Mathlib.

~~~sh
python3 -B clock_ray_junction.py
lake env lean -j1 -DwarningAsError=true /path/to/RayJunction.lean
~~~
