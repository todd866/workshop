# How many spatial patterns does one collapsing fluid need?

[Lean proof of the rank inequality](CollapseRank.lean) · [Exact controls](collapse_rank.py) · [Shared sampling in a smooth flow](SHEAR_OCTAVE.md) · [Both results](README.md)

**Conditional finding.** Take a single flow with the terminal behaviour stated in OpenAI's Paper IV. Measure changes between successively closer times, all strictly before the singularity. One fixed linear space of spatial patterns that approximates each of the first $n$ changes to sufficiently small relative error must have dimension at least $c n$, for a constant $c>0$ independent of $n$.

The total change on each interval tends to zero in the energy norm. The part that matters for the rank bound moves into a different shell each time. Full velocity changes can overlap and be strongly correlated.

This addresses a specific question left by the [smooth shear](SHEAR_OCTAVE.md). Can a single trajectory demand an increasing number of spatial directions without varying its initial phases across preparations? Yes, under the stated hypotheses, for a **fixed linear representation in physical coordinates**. Even one reusable pattern under dilation can pass this test. It does not imply new independent bits, or a minimum number of coordinates for a nonlinear program.

## Exactly what is imported

The source is [OpenAI, *Robust blowup in unforced 3D Navier–Stokes IV*, Theorems 1.1 and 22.1, pp. 1 and 254](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf), at commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. The PDF examined has SHA-256 `c4a0e926208d902786e9a8921af10e146ac96784ddef764d4f38e95095eea664`. See also the [authors' Lean scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/388.md) and [five-paper series](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md#family-388). I have not independently validated their blowup proof or compiled that project. The result below is an implication from explicit bounds. It makes no claim about acceptance of the preprint.

Use the whole-space, finite-energy $H^3_\sigma$ setting at one fixed $\nu>0$. The source describes a bounded family with finite maximal lifespans and common bounds (1.2). A singleton suffices. Write $T$ for the first singular time, take its site as the origin and put $U_r=u(T-r^2,\cdot)$. For all sufficiently small positive $r,R$ we use only

$$
 |U_r(x)|\le C(1+(r+|x|)^{-1}),\qquad
 \|U_r-u_T\|_2\le A\sqrt r,\qquad
 mR\le\int_{|x|<R}|u_T|^2\,dx\le MR,
$$

where $u_T\in L^2$, $A,C>0$ and $0<m\le M$. The velocity cap is from (1.2). The trace estimates are from (22.1). We do not need its lower bound on $\|U_r-u_T\|_2$. These are stronger premises than a divergent peak speed alone. The calculation does not automatically cover the torus, arbitrary infinite-energy data, a post-singularity evolution or a physical fluid with a microscopic cutoff.

## A sequence of changes entirely before the endpoint

Set $b=m/(2M)$. Choose $0<a<1$ small enough that $(16\pi/3)C^2 a^3\le ma/8$ and put $s=\sqrt{ma/2}$. On the shell $D_r=\{b\,a\,r<|x|<ar\}$,

$$
 \|u_T\|_{L^2(D_r)}^2\ge m a r-M b a r=s^2 r.
$$

For $r\le1$ the earlier velocity is at most $2C/r$ on the ball of radius $ar$, hence $\|U_r\|_{L^2(D_r)}\le s\sqrt r/2$. Fix $0<\rho<b$ so small that $A\sqrt\rho\le s/4$. At the later instant $T-\rho^2r^2$ the global distance to the trace is at most $s\sqrt r/4$.

For $\Delta_r=U_{\rho r}-U_r$, two triangle inequalities give

$$
 \frac{s}{4}\sqrt r \le \|\Delta_r\|_{L^2(D_r)}
 \le \|\Delta_r\|_2\le 2A\sqrt r.
$$

Now use $r_j=r_0\rho^j$ with $r_0$ small enough. The time intervals touch at endpoints. The shells are disjoint because $a\rho r<b\,a\,r$. Every normalised change $x_j=\Delta_{r_j}/\|\Delta_{r_j}\|_2$ has at least the same fraction $\beta=s/(8A)>0$ of its **norm** in its own shell. The trace entered the proof, but no reading at $T$ is required. The times are specified using $T$ and the shells using the site. The next construction removes the need to know $T$.

## Can the changes themselves tell two readers when to count?

Yes, with a prearranged sequence of shells and a known site. Use the speed bound (1.2) also at all earlier times. At shell $D_r$ read just

$J_r(t)=r^{-1/2}\|u(t)\|_{L^2(D_r)}.$

For $t\le T-r^2$ the same early bound gives $J_r(t)\le s/2$ because $\sqrt{T-t}\ge r$. At $T-\rho^2 r^2$ the trace comparison gives $J_r\ge 3s/4$. Smoothness before $T$ gives continuity. Arm the reader when $J_r$ first reaches $9s/16$. Count once when it reaches $11s/16$, then retire this shell. Both crossings are strictly inside the allotted interval and in that order, even if the reading oscillates.

Assign even shells to one reader and odd shells to another. Start monitoring both before the first interval. After each tick, a reader multiplies its own radius by $\rho^2$. The time windows are disjoint except at their endpoints. Induction therefore gives strict alternation, with counts differing by at most one at every instant. The same argument interleaves any fixed number $p$ of readers by assigning residues modulo $p$ and shrinking by $\rho^p$. No instrument consults a timestamp, $T$ or another instrument.

This construction uses no returning profile. It supplies no spontaneous formation of the interface. It assumes a centre, initial scales sufficiently small, thresholds, continuous monitoring, a memory of the current shell and access to arbitrarily fine spatial detail. Tracking a fixed normalised threshold requires resolving raw changes of order $\sqrt r$. The latch discards repeat crossings by design. No irreversibility of the fluid follows.

One can also take the change between the two crossings in each shell, instead of the predetermined endpoints. The reverse triangle inequality gives local norm at least $s\sqrt r/8$. The trace estimate at each crossing bounds the total norm by $2A\sqrt r$. The rank proof below then holds with $\beta=s/(16A)$. These particular changes can be specified without knowing $T$. Reconstructing their spatial fields requires more than the two scalar threshold reports.

## Why a fixed set of patterns runs out

Let $V$ be any $d$-dimensional linear subspace of the real Hilbert space $L^2(\mathbb R^3;\mathbb R^3)$, with orthogonal projection $P$. Choose $V$ even after seeing all $n$ changes. Suppose $\|x_j-Px_j\|_2\le\varepsilon<\beta$ for each. Put

$$w_j=\frac{\mathbf 1_{D_{r_j}} x_j}{\|\mathbf 1_{D_{r_j}} x_j\|_2}.$$

These unit **witnesses** are orthogonal and $\langle w_j,x_j\rangle\ge\beta$. They need not be solenoidal or implementable sensors. The changes $x_j$ themselves need no orthogonality. In fact,

$$
 \beta-\varepsilon\le \langle w_j,Px_j\rangle
 =\langle Pw_j,x_j\rangle\le\|Pw_j\|_2.
$$

For an orthonormal basis $e_1,\ldots,e_d$ of $V$, Bessel's inequality applied to each $e_i$ gives

$$
 \boxed{n(\beta-\varepsilon)^2\le
 \sum_j\|Pw_j\|_2^2=\sum_{i=1}^d\sum_j|\langle w_j,e_i\rangle|^2\le d.}
$$

Using the changes themselves as a dictionary gives the upper bound $d\le n$ for the minimum. Thus for fixed $\rho$ and sufficiently small relative error the required dimension grows linearly in the number of selected scales, or logarithmically in $r_0/r_n$. The estimate does not count unrelated turbulent modes throughout the flow. It gives no Reynolds-number exponent or matrix multiplication lower bound.

## Which instruments still see a change?

For any probe $\phi$ a fixed absolute signal $|\langle\phi,\Delta_r\rangle|\ge\eta>0$ requires $\|\phi\|_2\ge\eta/(2A\sqrt r)$. If the probe may be chosen after seeing the change, a multiple of $\Delta_r$ achieves this order. It is an oracle benchmark.

There is a stronger limitation on a fixed probe. Assume also the smooth unforced equation up to $T$ and the usual energy identity. For a fixed compact smooth divergence-free test field, weak testing and integration by parts give

$$
 \left|\frac{d}{dt}\langle\phi,u(t)\rangle\right|
 \le 2E(0)\|\nabla\phi\|_\infty+
 \nu\sqrt{2E(0)}\|\Delta\phi\|_2,
 \qquad E(t)=\|u(t)\|_2^2/2.
$$

Here the gradient norm can use the pointwise Frobenius norm. The interval length is $(1-\rho^2)r^2$, so the pairing with the **normalised change** is $O(r^{3/2})$ for each such test. By density in the solenoidal subspace, unit norm of the changes and orthogonality to gradients, $x_j\rightharpoonup0$ against every fixed $L^2$ probe. Thus a fixed finite linear space eventually misses nearly the whole normalised change. The velocity itself converges to $u_T$, which need not give a zero reading.

Even if each interval gets a different compact smooth solenoidal probe, held fixed within that comparison, uniform bounds $\|\phi\|_\infty\le B$ and $\|\nabla\phi\|_2\le D$ imply

$$
 |\langle\phi,\Delta_r\rangle|^2\le
 (1-\rho^2)r^2\left(2 B^2 E(0)/\nu+\nu D^2\right)
 \left[E(T-r^2)-E(T-\rho^2r^2)\right].
$$

To check the factor, test against $\phi$ and write the derivative as $-\langle\nabla u,\phi\otimes u+\nu\nabla\phi\rangle$. The cross term in the squared tensor norm integrates to zero by incompressibility. Apply Cauchy–Schwarz in space and time and use $-E'=\nu\|\nabla u\|_2^2$. Since the energy difference is at most $\sqrt{2E(0)}\|\Delta_r\|_2=O(\sqrt r)$, the raw reading is $O(r^{5/4})$. Shrinking probes can violate both uniform bounds.

## A control with a one-parameter generator

Take the scalar radial functions $F_r(R)=1/\max(R,r)$ for $0<R<1$, zero outside, with $F_0(R)=1/R$ on the ball. In the radial measure $R^2\,dR$,

$$
 \|F_r-F_0\|^2=r/3,\qquad
 \|F_{\rho r}-F_r\|^2=r(1-\rho)^2/3.
$$

The shell $\rho r<R<r$ holds a fraction $1-\rho$ of the squared change. Consecutive changes have positive inner product because both are positive near zero. Yet $r[F_{\rho r}(ry)-F_r(ry)]$ is the same function of $y$ at every scale. One dilation rule generates all of them. This is a control for the rank argument, not a Navier–Stokes solution.

The distinction matters for the proposed clock. Shrinking structures can require an increasing linear dictionary at fixed spatial coordinates while a change of scale makes their description short. Establishing independent hidden choices in the actual cascade would require a different argument, such as a family of separately controllable histories. No irreversible record, universal clock or extra spatial coordinate follows here.

## Reproduction

See [environment setup](README.md#reproduce-both-results). With Python 3.10+ and Lean 4.36.0, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path, run here

```sh
python3 -B collapse_rank.py
lean -j1 -DwarningAsError=true CollapseRank.lean
```

The twelve Lean results include the Hilbert-space bound `CollapseRank.rank_floor`, using explicit finite orthonormal families, and supporting inequalities about shell norms, two ordered crossings of a continuous reading, scale separation and probe cost. Applying these to continuum shells, the energy estimates, density and the upstream trace bounds remain analytical steps. Python checks 6,144 exact rescalings over 128 radial examples and 576 rational projection cases, including strongly correlated unit changes. On the radial control it also checks 540 interleaved ticks with two, three and five readers across three sampling grids. The continuous crossing proof does not assume those grids. No singular flow is numerically simulated.
