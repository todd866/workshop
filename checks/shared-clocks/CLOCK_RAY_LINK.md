# Can the order of arrival decide who joins a shared clock?

[Local trigger](CLOCK_RAY_CHIME.md) · [Phase memory](CLOCK_RAY_GERM.md) · [Lean](RayLink.lean) · [Independent timing calculation](check_ray_link.py) · [Index](README.md)

**A population can join a common rhythm while keeping its own internal motion.** In this model each group has 64 oscillators. Even after fixing all its stored relationships and all 16 timing readings, 16 independent internal velocity changes remain available. They can differ at every handoff.

Fifteen groups send energy together. A sixteenth sends the same amount either 0.45 packet durations early or 0.45 late. Every group in both trials collects enough to relay once. Each group receives exactly the same total energy in the two trials. Yet the early newcomer stays in the chain and the late one drops out on the next attempt. The difference survives bounded variation in the time taken by each relay.

## What survives a copy?

Use the phase relations of [RayGerm](CLOCK_RAY_GERM.md). Write $p,q,u,v$ for four arrays of 16 angles, $H$ for the Walsh matrix with entries $\pm1$ and $HH^T=16I$. With $x=p-q$ and $y=u-v$, the collective angles, settings and timing readings are

$$z=y-Hx,\qquad m=p+q-u-v,\qquad \Phi=p+q+u+v.$$

At fixed labels, the supplied restoring forces pull $z$ and $m$ toward their stable branches. A contact pulse places the successor inside the same decoding regions under the [previous error bounds](CLOCK_RAY_CHIME.md). Its own detunings can shift the exact equilibria. The recipient already has the interaction law. Transmission selects a branch of that law.

For example, take centred states with $z_j=\pi b_j$ and independent uniform $x_i$ modulo a turn, conditional on any allowed label. Then

$$\exp\!\left(i y_j-i\sum_i H_{ji}x_i\right)=(-1)^{b_j}.$$

In this set of 17 difference readings, every proper subset has a distribution independent of the bit. Without $y_j$ this is immediate. If $x_i$ is missing, shifting that angle by $\pi$ exactly compensates a bit flip modulo a turn while preserving its uniform distribution. This comparison holds when both labels are available. It concerns a specified ensemble and channel. Extra readings, including other rows, or selection constraints can disclose more. It does not assert that 17 raw oscillators are necessary.

Now choose any real 16-vector $w$, set $a=H^Tw/16$ and change the natural rates by

$$\delta(\dot p,\dot q,\dot u,\dot v)=(a,-a,w,-w)/2.$$

This adds $w-Ha=0$ to the rate of $z$ and zero to the rates of $m$ and $\Phi$. Thus during free motion the same restoring forces and timing readings persist, even as $y$ changes at a new rate. Equal shaft displacements within each block preserve the calculation. These are exactly 16 directions in the kernel for the fixed readings on real lifts. Fixing $m,\Phi$ fixes both pair sums, and fixing $z$ ties the two differences by an invertible map. Small variations suffice inside any open admissible speed band. Across 16 groups this gives 256 independent directions before imposing any further physical constraints.

A common added rotation alone gives no variation in relative rates. If all block readings advance identically, the [return latch](CLOCK_RAY_CHIME.md) never arms. Diverse internal rates are compatible with the shared timing. The trigger specifically needs differences in the block rates. Neither observation proves selection for maximal diversity. The 16 directions describe freedom in the dynamics, not 16 additional copied numbers or a lower bound on the dimension of a single orbit.

## Energy exchange supplies a timing rule

Give each group one energy input in a passive network with $N$ ports. A rectangular packet of duration one starts at $a_i$, with real amplitude $X_i(t)=1$ on $[a_i,a_i+1)$ and zero elsewhere. An empty channel has zero input. With $M$ the instantaneous mean across all $N$ ports, use

$$Y_i=(X_i+M)/2,\qquad
\sum_iY_i^2+\tfrac34\sum_i(X_i-M)^2=\sum_iX_i^2.$$

The common component passes unchanged. The difference component has amplitude gain $1/2$ and its remaining power can go to unused ports by an orthogonal rotation with initially empty auxiliary inputs. No power is created. Take common polarity, equal propagation delays and no reuse of the other outputs. An independent local store collects $Y_i^2$ and fires once, on first reaching $3/4$ in incident packet energy units. The full packets continue after firing. Late surplus is unavailable. A permanently empty input receives at most $1/4$ since $\int M^2\le1$ by convexity.

This network pools **energy only**. A successful threshold crossing pays for a separate local phase pulse to a fresh successor of that group. Its pattern stays on its own 64 ports. Distinct successors start their own return cycles at those contacts. Each successive layer has fresh stores and separate paths, so even overlapping rounds need no common reset. Layer number counts transfers. Physical time, the network, path correspondence, the common packet shape and the capture rule are supplied.

For a concrete budget use [RayTariff](CLOCK_RAY_TARIFF.md) winners and [RaySpectrum](CLOCK_RAY_SPECTRUM.md) springs. After the return, engage two disjoint pairs with $I=4B$, $B=67584$, $\Omega=40$. Each can supply $2B/3$ by first crossing within $\pi/80$ because its maximum is at least $B$. Hold the first capture until both are ready. With ideal conversion the rectangular energy packet carries $4B/3$, so crossing $3/4$ funds one $B$ transfer. Use a packet duration of four in the spring time units. The local latency spread in packet units is then bounded by

$$j=(2.39345+\pi/80-2.31708)/4<0.03.$$

The earlier angular recovery bounds continue to hold while waiting under the same protected motion and without writes. Assume fresh drive at each site, storage without leakage, negligible extra costs of timing, routing and pulse shaping, and no other energy source for the phase transfer. The construction gives no complete thermodynamic account of a self-replicating device.

## When the group contracts

For all ports active once, write $O_{ij}=(1-|a_i-a_j|)_+$. Integrating the square gives the complete receipt

$$Q_i=\tfrac14+\tfrac{1}{2N}\sum_j O_{ij}+\tfrac{1}{4N^2}\sum_{j,k}O_{jk}.$$

Thus total available work is $N-\frac{3}{2N}\sum_{i<j}\min(|a_i-a_j|,1)$. This gives a resource advantage to overlap without assigning a fitness score to synchrony.

Translate the first launch to zero. If the span $d$ is at most $1/4$, nobody fires before the last arrival and everyone fires by time one. Between those events everyone has unit power. Before the last arrival the difference between any two powers vanishes except between their launches, where its magnitude is $1/4+M/2\le3/4$. Their firing times therefore differ by at most three quarters of their launch gap. Allowing the local delay spread, the next span satisfies

$$d_{n+1}\le\tfrac34 d_n+0.03,\qquad
d_n\le0.12+(3/4)^n(d_0-0.12).$$

The interval up to $1/4$ is invariant. Equal delays give convergence to simultaneous launches. Bounded unequal delays guarantee a window, with no guarantee of exact coincidence or a fixed period.

For two groups the full feasible interval is invariant. Their equal receipts are $1-3\min(d,1)/8$, so both fire exactly for $d\le2/3$. The early and late powers are $(9,1)/16$ before overlap, $(1,1)$ during overlap and $(1,9)/16$ afterwards. Solving the first crossings gives the firing gap

$$f(d)=\begin{cases}
d/2 & d\le4/15,\\
59d/48-7/36 & 4/15<d\le4/7,\\
32/9-16d/3 & 4/7<d\le2/3.
\end{cases}$$

It is bounded by both $8d/9$ and $32/63$, leaving room for the stated jitter.

## Why one late newcomer can be lost

With two synchronous cohorts separated by $0\le d\le1$, a member of the cohort of fraction $b$ receives

$$Q_b=d((1+b)/2)^2+(1-d)+d((1-b)/2)^2=1-(1-b^2)d/2.$$

Changing arrival order exchanges the two outside intervals. Total receipts cannot reveal who led. For a late minority $0<b\le1/2$, at its last feasible gap $D=1/[2(1-b^2)]$ it fires at $1+D$. The majority fires strictly before one exactly if $D((2-b)/2)^2+1-D>3/4$, or $b<\sqrt6-2$. In that case the firing gap exceeds the launch gap at the edge.

For 15 plus one the newcomer's limit is $D=128/255$. Measure from the first launch. In the following table the firing time is $3/4+cd/1024$ if $cd\le256$, and $1+(cd-256)/r$ otherwise. Indeed, the accumulated credit by time one is $1-cd/1024$, and the subsequent power is $r/1024$.

| Launch order | Store | $c$ | $r$ |
|---|---|---:|---:|
| Majority first | Majority | 63 | 1 |
| Majority first | Newcomer | 799 | 289 |
| Newcomer first | Majority | 1023 | 961 |
| Newcomer first | Newcomer | 735 | 225 |

For a late newcomer, subtracting the majority time gives $F(d)=23d/32$ up to $256/799$. Above it,

$$F(d)-d=\frac{29649}{17408}\left(d-\frac{62720}{168011}\right).$$

With identical subsequent delays, the fixed gap $d_*=62720/168011\approx0.37331$ is unstable. Below it, positive gaps shrink to zero by continuity and the fixed point formula. Above it, excess over $d_*$ more than doubles per successful relay until the limit is exceeded. For an early newcomer the absolute gap after firing is at most $d/2$ over the feasible interval, even if the order reverses.

At $d=9/20$ each majority member gets $9961/10240$ and the newcomer gets $1589/2048$ in either order. The difference in the next launch is decisive.

| Newcomer | Firing lag behind majority | Next launch with delay spread up to 0.03 |
|---|---:|---|
| Early | $25856/216225$ | Within 0.150 of every peer |
| Late | $3436521/5918720$ | More than 0.550 behind every peer |

In the first case all ports enter the invariant window. In the second, each overlap with the outsider is less than $1-0.550$. Even setting every within-majority overlap to one gives newcomer credit below $3/4$ by the formula for $Q_i$. It cannot fund another copy.

The remaining 15 persist. If their span is at most $1/5$, the outsider alone can contribute at most $1/1024$ to each core port before the core begins. No core store fires before its last launch. During full core overlap each gets power at least $961/1024$, enough for all to fire before its first packet ends. The difference in credit through the last launch is at most $3d/4$ as before. The next core span is at most $768d/961+0.03\le1/5$. This also covers an absent outsider.

## Controls and scope

* With direct independent routes $Y_i=X_i$, even an isolated input succeeds. With the specified network and $N\ge2$ a lone sender gets at most $9/16$. The advantage depends on the available routes.
* Two equal simultaneous packets with opposite signs each receive only $1/4$. The network assumes a compatible polarity. Sharing a time alone is insufficient.
* The timing advantage concerns continued occupation along supplied paths. No newcomer is created from an empty port. No global phase, common period, self-assembled interaction law, origin of life or universal clock follows. The power splitter admits a reversible completion. Storage, capture and restoration impose additional directional rules.

[Lean](RayLink.lean) checks the passive identity, power and crossing inequalities, delay bounds, iteration, piecewise lag comparisons, threshold margins, internal velocity identities and the missing-angle shift. Derivation of the piecewise times from the network, the ensemble argument, physical implementation and composition across fresh sites are written arguments. [Python](check_ray_link.py) integrates power between packet endpoints using rational arithmetic, independently of the closed forms. It tests 1,448 offsets, eight minority sizes at their limits, 4,845 multisets of 16 arrival times on five grid points, ten successive handoffs for each example and 16 basis changes. These finite checks do not exhaust continuous schedules.

Run in this directory with Python 3.10+ and the Workshop Lean 4.36.0 environment.

~~~sh
python3 -B check_ray_link.py
file="$PWD/RayLink.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~
