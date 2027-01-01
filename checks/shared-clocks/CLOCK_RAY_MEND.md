# Can local energy losses repair a broken collective clock?

[Finite invasion](CLOCK_RAY_CLAN.md) · [Restoring a relation](CLOCK_RAY_BRAID.md) · [Lean](RayMend.lean) · [Reproduce](check_ray_mend.py) · [Index](README.md)

A ring starts with a wiring fault in the following precise sense. Its only collective rate compatible with every link is zero. Each link occasionally changes its own polarity when it loses energy. No link can see the ring.

* In one running ring of any size $n\ge4$, the chance of reaching a **nonzero common rate up to local signs** is at least $1/48$ under the initial energy law below. One change suffices on the event used for this bound. A link that never changes cannot repair an incompatible ring if all others are also frozen.
* Across repeatedly driven rings, private losses can select a correlation of **all** link polarities while every proper subset remains independent and fair. With four links the compatible fraction rises from 50% to about 50.71% in the stationary law. The effect weakens exponentially with loop length for this schedule.

The first experiment keeps the same velocities between contacts. The second reloads the moving inputs between trials to measure selection on wiring. These are distinct results. Neither requires a successful family to install its setting in a descendant. Both require a mechanism that makes a local setting less secure when energy escapes.

## One contact

Each site carries a signed velocity $x$ with kinetic energy $x^2$ in the chosen units. For a neighbouring pair $x,y$, let $s=\pm1$ be their link polarity. Set

$$a=(x+sy)/2,\qquad d=(x-sy)/2.$$

Include an incoming wave channel $r$ of energy $2r^2$. The contact maps

$$(x,y,r)\longmapsto (a+r,\ s(a-r),\ d).$$

It swaps the difference mode with the wave, preserving total energy. Applying the map twice is the identity. Use initially quiet channels, $r=0$, with no returning waves. The sites then lose $2d^2$ and both magnitudes stay within their previous maximum.

After contact the link draws an independent uniform tolerance on $[0,2]$. If the outgoing energy exceeds it, a fresh fair sign displaces the incumbent. This gives a probability $p=d^2/2$ of **changing** sign for inputs of magnitude at most one. We assume a vulnerability to energy loss, for instance a finite reserve against leakage. The energy of assembling the link, supplying the tolerances and changing its state is unpriced. The sign rule and the boundary condition on incoming waves are additional physical assumptions. Only the three-port scattering has been shown reversible.

## What a working clock means here

Write $P=\prod_e s_e$. A persistent rate vector must satisfy $x_i=s_e x_j$ on every edge. Following the ring gives $x_1=P x_1$. For $P=-1$ only zero works. For $P=+1$ choose $g_i=\pm1$ with $s_{ij}=g_i g_j$. The transformed velocities $g_i x_i$ then undergo ordinary pair averaging. Their mean is conserved. No single site chooses the rate.

Fix any schedule, independent of inputs and randomness, in which every link occurs in every sufficiently long window of some bounded length. Non-overlapping edges commute. With fixed wiring, every contact is an orthogonal projection. On the orthogonal complement of the common fixed space, each complete window has operator norm strictly below one. Otherwise a unit maximiser would preserve length at every contact and already lie in every fixed plane. There are only finitely many windows of that length. Thus disagreement decays geometrically in contact count. The same holds after the last wiring change.

For a physical interpretation take forty freely rotating wheels at each site and a balanced sign vector $b_i$ with twenty of each sign. Send only $x_i=b_i\cdot v_i/\sqrt{40}$ into the contact and leave the orthogonal velocity components unchanged. In units with kinetic energy $\|v_i\|^2$, the split is exact. The signed phase sum $b_i\cdot\theta_i$ then runs at $\sqrt{40}\,x_i$. With bounded flight durations and unbounded elapsed time, the deviations from the limiting signed rates are integrable. At nonzero common speed, repeated crossings give a common asymptotic period with generally different phase offsets. Distinct internal velocities can persist in **39 free directions per site**. A kick transverse to the common rate space decays for fixed compatible wiring. A kick along it changes the limiting rate. The offsets are neutral.

This construction supplies the differential ports and the contacts. It derives a possible recurring rate from the initial motion. It does not derive elapsed time or the occurrence of contacts. The probability argument only uses their order.

## A live repair with no reload

Start with any incompatible wiring and independent $x_i$ uniform on $[-\sqrt{2/n},\sqrt{2/n}]$. This keeps initial collective energy $E_0=\sum_i x_i^2\le2$ and $\mathbb E x_i^2=2/(3n)$. Follow the same velocities throughout. Along every path, even a prescribed history of changes,

$$\sum_{j<T} p_j=(E_0-E_T)/4\le1/2.$$

The expected number of actual flips is therefore at most $1/2$, so almost surely the wiring eventually freezes. On a compatible start with nonzero signed mean, no change at all has probability at least $1/2$. An incompatible start usually stays incompatible. Finite energy does not guarantee successful repair.

To lower-bound repair, mark the contacts that touch a previously untouched site, excluding the contact that touches the last new site. Let $r_j$ count newly touched ends at marked contact $j$. At most two ends are excluded, so $\sum_j r_j\ge n-2$.

For each such $j$ consider the path with a flip only at $j$. Before that flip everything follows the frozen dynamics. Its flip probability at $j$ is $(x-sy)^2/8$ evaluated on the frozen path. Each untouched end contributes its variance independently, and the other end's second moment is nonnegative. Hence $\mathbb E p_j\ge r_j/(12n)$. This expectation is over initial draws **without conditioning on surviving earlier contacts**.

Conditional on the inputs, the probability of that prescribed path is $p_j\prod_{i\ne j}(1-p_i)$, evaluated along that path. The product is at least $1-\sum_i p_i\ge1/2$, first for finite prefixes and then in the limit. There is still a fresh site just after $j$. Its continuous velocity enters the new compatible signed mean with nonzero coefficient. A zero mean therefore occurs on a null set, also after weighting by the path probability.

The single-flip events are disjoint. Summing gives

$$\Pr(\text{nonzero shared rate})\ \ge\ \frac{n-2}{24n}\ \ge\ \frac1{48}.$$

A schedule picked independently at random can be conditioned on if it meets the coverage assumption. Scheduling in response to velocities would require a new argument. The bound controls existence of a rate. It gives no size-independent minimum speed.

## How a population selects a relationship

Now take $n=2k$ with $k\ge2$. Each trial supplies fresh independent uniform velocities on $[-1,1]$. Keep the inherited signs. First contact the disjoint pairs, then the disjoint bridges between pairs. Only the two adjacent first contacts must precede each bridge. A link uses its old sign on its one contact and retains or redraws locally for the next trial. The two matchings and the fresh inputs are supplied. No controller tests compatibility.

Changing a site's velocity sign and both incident link signs leaves the losses unchanged. Such transformations connect all wirings with the same $P$. Starting with independent fair signs, this symmetry persists. Conditional on either parity the law is uniform over that class. Thus any proper subset of signs stays independent and fair, even if the two classes have very different weights.

Choose coordinates making the first matching positive. Pair $j$ leaves equal outputs $a_j=(x_j+y_j)/2$ and local retention factor $h_j=1-((x_j-y_j)/2)^2$. Here a retention factor means expected new sign divided by old sign, allowing a redraw to return the same sign. A bridge of sign $t_j$ has factor

$$1-(a_j^2+a_{j+1}^2)/4 + t_j a_j a_{j+1}/2,\qquad \prod_j t_j=P.$$

Given all losses, the independent redraws multiply these factors for the expected parity relative to the old parity. In the expansion, flipping the inputs of one pair together changes the sign of its $a_j$ and leaves $h_j$ unchanged. Any term using an odd number of incident cross terms thus integrates to zero. Only choosing no cross terms or choosing them all survives, including the two parallel bridges at $k=2$. Write $A$ for the no-cross contribution. The all-cross term is $PD$, where

$$D=\left(\mathbb E[h_j a_j^2]/2\right)^k
=\left(\frac7{90}\right)^k.$$

Indeed $\mathbb E[h_j a_j^2]=1/6-(1/5-1/9)/8=7/45$. If $m$ denotes mean wiring parity, then

$$m'=A m+D,\qquad m_\infty=D/(1-A).$$

Here $0\le A\le(5/6)^k<1$ since each bridge constant factor is between zero and one and the first pairs are independent. Hence $m_\infty>0$, and the excess compatible fraction $m_\infty/2$ is exponentially small for long loops. At $k=2$, exact integration gives $A=521219/907200$ and $D=49/8100$. The compatible fraction is 50.3025% after one trial and 50.7109% in the limit.

**Which data reveal the effect?** Every individual loss has the same distribution for both parities. Even all first losses plus any proper subset of bridge losses have the same law, because the observed bridges form a forest whose signs can be removed by flipping whole pairs. But at four sites the two bridge losses together suffice. The expectation of the product of their half-energies $d^2$ differs by $1/72$ between classes. Distinguish this from the four wiring signs, where every proper subset remains blind. If the losses used for updating are sampled independently from their individual marginals, $D$ vanishes and a fair population stays fair.

The advantage comes from joint survival of local settings. The model supplies the ability to retain or replace a sign, and no cost distinguishes two signs before a contact. It does not prove that a ring outcompetes every alternative architecture or that order grows indefinitely.

## Reproduction

Run `python3 -B check_ray_mend.py` with the standard library. Seven-point quadrature integrates the four-site polynomials exactly over rational nodes. It checks the transition of the whole wiring distribution, including the two-bridge counterexample. The script also checks reversibility and energy on 1,458 inputs.

The following are simulations of the **live** rule, with one initial negative edge. Each cell counts nonzero shared rates in 2,000 runs. Shuffled schedules use independent random permutations on successive sweeps.

| Sites | Shuffled | Around the ring | Two matchings |
|---:|---:|---:|---:|
| 4 | 271 | 278 | 268 |
| 8 | 285 | 310 | 260 |
| 12 | 281 | 307 | 300 |

Of 2,560 successes, 2,550 had one polarity change. The simulations stop when the frozen residual energy divided by four is below $10^{-10}$, bounding the chance of any later change by the same amount in exact arithmetic. They use floating point and classify absolute signed means at most $10^{-10}$ as zero. They illustrate the model independently of the lower bound.

With Lean 4.36 and Mathlib, run `lake env lean -j1 -DwarningAsError=true RayMend.lean`. Seventeen Lean results check the contact identities, two-bridge algebra, scalar parity and moment steps, energy telescope, product and finite repair inequalities. The full stochastic path argument, symmetry, ring convergence and the rotor interpretation are written reasoning.
