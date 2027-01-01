# Can a shared clock invade a million occupied sites?

[Previous infinite population](CLOCK_RAY_SPARK.md) · [Contact transfer](CLOCK_RAY_STAMP.md) · [Lean](RayClan.lean) · [Reproduce](check_ray_clan.py) · [Index](README.md)

A rare family pays more than the residents for the same resource. Its first exchange is at a disadvantage. After a successful division, the two descendants can use each other's timing. How often does that suffice?

Start with one carrier among a million sites. In the replacement model below, the chance of taking every site while maintaining mean pair coherence at least 0.8 whenever two or more carriers exist is **greater than 1/67**. This is a lower bound. If partners instead come uniformly from all other sites, even reaching 100,000 carriers has probability **below $10^{-250}$**. The difference is access to another carrier when rare. Neither rule picks partners by phase.

The bound holds for any finite number $m\ge1$ of separately funded blocks per family. A block contains 40 oscillators. At successful takeover two random distinct families share at least **$0.64m$ nats** of information about their collective settings when the founder settings are uniform and independent. Their individual oscillator speeds can be freshly drawn. This concerns information between descendants, with no guarantee of retaining the founder's absolute phase.

## What gets copied?

For a balanced assignment $g$ of twenty plus and twenty minus signs, a block carries

$$x=g\cdot\theta\pmod{2\pi},\qquad g\cdot v=0.$$

The two unsigned group sums run together with offset $x$. Prepare angles uniformly conditional on that offset. Any 39 angles have the independent uniform law for **every** $x$. Draw those angles first and solve uniquely for the omitted angle since its coefficient is $\pm1$. Yet the product of the 40 signed phase factors is exactly $e^{ix}$. This is a fortieth-order relationship with **one** adjustable phase. It can live on a 39-dimensional invariant torus.

Use $m$ blocks with fresh transverse phases and fresh speeds in each. The inherited phase vector lies on an $m$-torus. The assignment in each block is copied correctly as in [RayStamp](CLOCK_RAY_STAMP.md). Speeds are independent continuous raw draws on $[1,2]$, scaled to the same kinetic energy per block and projected onto the indicated plane. Within a block only multiples of the prescribed linear relation survive almost surely, since every other integer relation cuts out a null hyperplane before scaling. Identical speeds would freeze every relative angle. The present construction allows internal motion with 39 independent frequencies per block. It does not establish that this diversity is necessary or selected.

A division retires the parent and installs two children. In each block their settings are $x+U$ and $x+U+V$, with independent uniform errors on $[-a_0,a_0]$ and $[-b_0,b_0]$ respectively for $U,V$, where $a_0=4\pi/(3\cdot2048)$ and $b_0=2\pi/512$. Draw afresh across blocks and divisions. The common displacement matters. For $\operatorname{sinc}(t)=\sin(t)/t$ the sibling and mean parent-child cosine factors are

$$\sigma=\operatorname{sinc}(b_0)\ge1-2/65536,\qquad
\rho=\operatorname{sinc}(a_0)(1+\sigma)/2\ge1-1/65536.$$

Average $\cos t\ge1-t^2/2$ to obtain both bounds. The impacts that motivate this rule use prepared ports, blanks and switching. The selection and replacement process below is stochastic and ordered. We supply no external phase reference or common update period. We do supply succession, access and a means to reproduce the constraints. Free motion preserves a prepared torus. It has no restoring force toward it.

## Resource and event rules

Take $N=10^6$ sites with $k$ carriers C and $N-k$ independent pickups A. Per block use the [finite store](CLOCK_RAY_BUFFER.md) with one randomly chosen pilot and a different receiver, 2,048 local crossings and mean stored amount $X-X^2/2$ for delivery $X$. Average over fresh rates and mounting. The resulting $L_A,L_C$ lie in $[39/128-1/2048,39/128]$. Use the same rates of return across settings. The joint route has probability $\lambda=0.27$. Each participant spends its own packet. Two serial gates $J^2,J$ with $J(u)=(1+\cos u)/2$ give the [mixed gate average](CLOCK_RAY_SPARK.md) $F+\cos(d)/8$ at offset difference $d$ and uniform relative mounting, with $F=3/16$. An independent pickup makes the cosine term average to zero. For C against C take 80 independent identically distributed symmetric addition errors bounded by 0.05 radians. The cosine term is multiplied by $t=(\mathbb E\cos e)^{80}\in[0.9,1]$ since $(799/800)^{80}>0.9$.

Charge C a fixed 0.00545 per block and trial. Average net returns over blocks, equivalently sum and cancel the common factor $m$ in the competition. More blocks require proportionally more resources. Write

$$a=(1-\lambda)L_A+\lambda F,\qquad c=(1-\lambda)L_C+\lambda F-0.00545.$$

For $k\ge2$ define $d_{ij}=m^{-1}\sum_\ell\cos(x_{i\ell}-x_{j\ell})$, $h_i=\sum_{j\ne i}d_{ij}/(k-1)$ and $H=k^{-1}\sum_i h_i$. A carrier uses a uniform other carrier with probability $q$, otherwise a uniform other site. Thus

$$Q_k=q+(1-q)(k-1)/(N-1),\quad b=\lambda tQ_k/8,\quad
f_i=c+b h_i,\quad \bar f=c+bH.$$

At $k=1$ the only partner type is A, so $b=0$. Set $H=1$ at zero or one for bookkeeping. No self-pairing. The contest uses expected returns. Finding a rare partner and estimating returns have no extra charge.

At each **mixed replacement** select a C and an A with two possible outcomes. Each mixed pair involving carrier $i$ has weight $f_i$ for a C win and $a$ for an A win. Thus a gain has probability $\bar f/(a+\bar f)$ and chooses parent $i$ proportional to $f_i$. The two children occupy the parent and victim sites. A loss removes a uniform carrier. No other replacements occur. Stop at extinction or fixation. In particular the assay partner and the replacement opponent have different roles. This is an imposed sampling law.

## Drift from one parent making two descendants

On a gain, the mean alignment of the chosen parent is $w=H+b\operatorname{Var}(h_i)/\bar f\ge H$, using population variance. Removing that parent subtracts $2(k-1)h_i$ from the ordered pair sum. Adding its children returns $4(k-1)\rho h_i$ in expectation plus $2\sigma$ between siblings. Hence

$$\mathbb E[H'\mid\mathrm{gain},\mathrm{state}]
=\frac{k(k-1)H+2(k-1)(2\rho-1)w+2\sigma}{k(k+1)}.$$

For $k=1$ only the sibling term contributes. At $H=0$ the gain drift is strictly positive. Replacing both settings by independent uniform vectors instead gives numerator $k(k-1)H-2(k-1)w$, nonpositive there. A uniform loss preserves expected $H$ for $k\ge3$ and cannot decrease it in expectation at smaller sizes.

The conditional expected increase of the defect $1-H$ per gain is at most $4/[65536(k+1)]$. Indeed $(2\rho-1)w\ge H-2/65536$ and $\sigma\ge1-2/65536$. This estimate needs only a bound on the mean over blocks. It permits poor coordination in individual blocks.

## Crossing counts give a finite guarantee

Take $q=1/2$. Stop also at the first $H<4/5$, including a failure on the last gain. All expected counts are finite since loss probabilities are bounded away from zero and $N$ successive losses would suffice from any interior state. Write $p$ for the probability of stopping away from zero and $z$ for the probability of a coherence failure. Success has probability $p-z$.

Let $U_k,D_k$ count in expectation the gains and losses **from** $k$ up to stopping. Then $D_1=1-p$, $U_N=0$. The singleton odds give $D_1\le1.03 U_1$. For $k\ge2$ before stopping, $a\le0.273046875$, $c\ge0.2672404296875$ and $bH\ge0.01215$, so $D_k\le0.98 U_k$. Counting crossings of the same edge in both directions from one founder gives

$$U_k-D_{k+1}=\Pr(k_{\rm stop}>k)\le p\qquad(1\le k<N).$$

Backward induction yields $U_k\le50p$. Hence $p\ge2/105$. Summing the conditional defect increments from the initial zero defect,

$$z/5\le\mathbb E(1-H_{\rm stop})\le
\sum_{k=1}^{N-1}\frac{4U_k}{65536(k+1)}
\le\frac{50p\cdot4\log N}{65536}.$$

As $\log N<14$, success probability is at least $3221/215040>1/67$. The bound is independent of the starting angle. Even from two unrelated carriers of arbitrary settings, there is probability greater than $1/150$ of fixation with sustained coherence **after first dropping to one**. The first event is a loss with probability above 0.45. This route uses a bottleneck and does not show unrelated founders merging their codes.

For $q=0$ stop instead at zero or 100,000 without testing coherence. Until then $Q_k\le0.1$ and $\bar f/a\le0.994$ even at perfect alignment. Thus $U_k\le0.994D_k$, $D_1\le1$ and $D_{k+1}\le U_k$. The chance of reaching 100,000 is $U_{99999}\le0.994^{99999}<10^{-250}$. Access to a rare relative carries much of the explanatory burden.

## How much of the relationship is shared?

Give the founder independent uniform settings and condition on successful takeover. Choose two distinct final carriers uniformly, with phase vectors $X,Y$. The whole process and success event are equivariant under arbitrary common shifts in each block. Both marginals are therefore uniform on the full torus even after conditioning. With $S=\sum_\ell\cos(X_\ell-Y_\ell)$, we have $\mathbb E S\ge0.8m$ by the stopping rule.

Under the product $Q$ of the two marginal laws, for real $s$,

$$\mathbb E_Q e^{sS}=\left(\sum_{j\ge0}\frac{(s^2/4)^j}{(j!)^2}\right)^m\le e^{ms^2/4}.$$

For one block integrate the exponential series using zero odd moments and $\binom{2j}{j}/4^j$ for the even cosine moments. Nonnegativity of relative entropy to the tilted law $e^{sS}Q/\mathbb E_Q e^{sS}$ gives

$$I(X;Y)\ge s\,\mathbb E S-\log\mathbb E_Q e^{sS}\ge0.64m\ \text{nats}\quad(s=1.6).$$

This is roughly 0.923 bits per block as a lower bound, conditional on success across repetitions. It counts shared information in the full settings. A sample of 39 or fewer angles per block per family, freshly prepared as above, is independent of those settings. This claim excludes the transfer apparatus and any joint gate readings. The proof assumes independently addressable blocks and uniform founder phases. It establishes neither a dynamically attracting set nor the evolution of its dimension.

## Reproduction and limits

Run `python3 -B check_ray_clan.py` with the standard library. The arithmetic checks cover margins, pair updates and a control with zero copying error. A smaller test uses 64 sites, four blocks, 4,000 runs per row, the extreme returns $a_{\max},c_{\min}$ and $t=\cos(0.05)^{80}$. It continues through coherence failures.

| Partner rule | Transmission | Fixations | Coherent throughout |
|---|---|---:|---:|
| Half within type | Noisy | 210 | 210 |
| Uniform | Noisy | 89 | 89 |
| Half within type | Fresh independent settings | 27 | 0 |
| Half within type | Exact | 180 | 180 |

The exact-copy birth-death formula gives 0.0450014 fixation probability at 64 sites. Small runs illustrate the rules. The million-site inequalities use the crossing proof above.

Run `lake env lean -j1 -DwarningAsError=true RayClan.lean` with Lean 4.36 and Mathlib. The twelve Lean results check the covariance identity, conditional drift algebra, odds, crossing recursions, harmonic budget, final scalar probability and information inequalities. The population reduction, stopping argument, symmetry and relative entropy derivation are written mathematics. The construction leaves the origin of partner access, physically autonomous copying, long-term maintenance after fixation and selection for the number of relationships open.
