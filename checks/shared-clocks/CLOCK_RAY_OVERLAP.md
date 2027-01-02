# Does selection survive overlapping local observations?

[Finite readout](CLOCK_RAY_DWELL.md) · [Local ancestry](CLOCK_RAY_KIN.md) · [Lean](RayOverlap.lean) · [Checks](check_ray_overlap.py) · [Index](README.md)

Sites can listen concurrently, reset their own readings after interruptions and commit at independent local opportunities. In the sparse regime below, the selection signs survive in **elapsed-time occupancy almost surely**. Neither a global queue of completed contacts nor a common start phase is needed.

There is a trap. If only a sender needs to be ready, readiness alone can make a strategy spread. Requiring both ends to be ready for ordinary copying cancels this effect exactly. The cancellation is valid even for state-dependent waiting times.

## Local events

Use the alternating even ring of at least ten sites from RayDwell, with the same speed ranges, feedback, half-circle preparation and phase channels. Each site has independent Poisson opportunities at rates $\lambda m$ for fresh arrivals, $\lambda a$ for incoming ordinary copies and $\lambda s$ for outgoing resource attempts. Use $a=1-m$, $s=1/200000$ and $\lambda=10^{-9}$ per model time unit. These slow opportunities are an assumption. Continuous dynamics run between instantaneous writes.

Each site follows a chosen unregulated row until its next write. Its rolling history spans 444 turns of that row. The first four turns allow settling. The last 440 give the triangular measurement of RayDwell. A site is ready once it has a full history since its last write. Start with no histories. Every write, even of the same label, resets the corresponding history. The local span is bounded by

$$444(2\pi)/3 < L=940.$$

* A fresh arrival always writes, drawing a free site with probability half and one of six paying labels uniformly otherwise.
* An incoming copy samples a uniform neighbour. Both endpoints must be ready. The target decodes the sender's history, adopts the result and applies the preparation rule.
* A resource attempt samples a target and a service partner independently from the sender's two neighbours. Require the sender to be ready and the partner to have gone without a write throughout the sender's window. Otherwise skip the attempt. Apply the finite mixer probability of RayDwell using the two histories on this common interval. On success the target takes the decoded sender label. No target history is used for this write.

The history condition can be tracked by invalidating a pair reading on either write. The sender and partner need no agreement on turn speed. For every valid reading, the earlier proof gives correct decoding and absolute probability error at most $\eta=10^{-4}$ against the settled RayKin rule. Different reads can overlap in time. The mixer is used as a signal for opportunities. Reusing a reading does not supply extra harvested energy. This model does not finance all proposals with a finite energy store.

## A cancellation and its failure

For adjacent payer indicators $x,y$ and readiness indicators $r,q$, the ordinary copy arrows have equal rates. Their conditional contributions sum to

$$rq(x-y)+qr(y-x)=0.$$

Checking only the sender gives $(r-q)(x-y)$ instead. A ready payer between two unready free neighbours has a positive outward drift with no energy selection. This counterexample concerns instantaneous drift.

## Elapsed-time proof

Use the same arrivals and ordinary arrows on a stationary neutral comparison ring which always copies and ignores resource attempts. Its stationary law is that of RayKin since scaling all rates preserves the law. Let $p(t)$ be the actual fraction paying, $b(t)$ the fraction of sites disagreeing with the neutral ring on the full label and $z(t)$ the fraction within $L$ of setup or a write. Bars below denote averages over $[0,T]$. All limiting statements are for fixed finite ring size.

The total recent-site time is at most $L$ times the initial site count plus $L$ per opportunity, since each opportunity writes at most once. The Poisson count law gives almost surely

$$\limsup\bar z\le L\lambda(1+s)<10^{-6}.$$

For each fraction the integrated conditional jump drift divided by $T$ differs from the actual change divided by $T$ by a term tending almost surely to zero. Indeed the compensated jump sum is a martingale with bounded jumps and second moment at most a constant times $T$ by the bounded total rate. The squared maximal inequality on intervals $[0,2^k]$ at threshold $\epsilon 2^k$ gives summable probabilities. Taking countably many positive thresholds tending to zero gives the claim between dyadic times as well. This argument uses the pre-event histories and independent proposal marks.

If all ordinary proposals copied in both rings, their total disagreement drift would be zero by symmetry. A missed copy changes this comparison by at most one site and occurs on at most a $2z$ fraction of directed edges. Fresh draws clear disagreements. Resource events can change one site. Integrating the resulting drift inequality and dividing by $\lambda$ gives

$$m\bar b\le 2a\bar z+s+o(1),\qquad \limsup\bar b\le91\cdot10^{-6}$$

for both $m=1/13$ and $m=8/13$.

Let $D(t)$ denote the conditional expected change in payer **count** for a uniformly located resource attempt, including skips. Compare with the ideal resource drift evaluated on the current neutral ring. The ideal integrand has magnitude at most one. A disagreement in any of three marginally uniform locations costs at most $6b$ in expectation. A skip costs at most $2z$ since only the sender and service histories are required. The remaining error is at most $\eta$. The finite neutral ring is irreducible, so the time average of its ideal drift tends almost surely to the stationary value $D_0$ derived in RayKin. Consequently

$$\limsup|\bar D-D_0|\le 648\cdot10^{-6}.$$

Ordinary copies cancel by the two-sided gate even conditional on the histories. Thus

$$m(\bar p-1/2)=s\bar D+o(1).$$

The previous neutral bounds now give

| Newcomer weight | Neutral drift bound | Almost sure elapsed-time result |
|---|---|---|
| $1/13$ | $D_0\ge1/960$ | $\liminf\bar p>1/2+25\cdot10^{-9}$ |
| $8/13$ | $D_0\le-1/256$ | $\limsup\bar p<1/2-25\cdot10^{-9}$ |

The two margins are conservative and tiny. No convergence time is supplied. The proof allows arbitrary initial labels with the specified phase preparation. The neutral comparison only is started in stationarity.

## What is still supplied?

Independent local opportunities remove the serial waiting rule. The Poisson laws already assume elapsed time and a rate scale. The model still uses local memory, instantaneous commits, powered correction and the opportunity rule. It provides no derivation of time itself. The sparse hypothesis permits overlap but gives no guarantee under frequent collisions.

~~~sh
python3 -B check_ray_overlap.py
file="$PWD/RayOverlap.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Eight Lean lemmas check timing, gate identities, scalar budgets and selection margins. The stochastic and time-average arguments are written. Python enumerates 87,360 rings of payment and readiness indicators, checks the margins with rational arithmetic and stresses the recent-write bound on four synthetic 10,000-event paths at elevated rates. The paths test bookkeeping only. They do not resolve the small occupancy effect.
