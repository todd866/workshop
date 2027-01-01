# Can a repeating clock compete with 39 independent frequencies?

[Finite storage](CLOCK_RAY_BUFFER.md) · [Two running clocks](CLOCK_RAY_TREE.md) · [Lean](RayLoop.lean) · [Reproduce](check_ray_loop.py) · [Index](README.md)

**The answer depends on which quantity is fixed first.** Keep one rate vector for arbitrarily long trials and the best limiting return in this model requires all 39 independent frequencies compatible with the shared clock. Fix the trial length first and one fundamental frequency can approach the best return arbitrarily closely. Its period can grow with the trial length.

The difference comes from a small change to the local resource route. Most deliveries still pass one receiver. The rest pass through a random series of receivers before reaching the store. That exposes extra relations among rates that no single receiver need reveal. Nothing in the payoff counts frequencies.

## One modified rule

Use the forty rotors and contact in [RayBuffer](CLOCK_RAY_BUFFER.md). Write $g=(1,-1,\ldots,1,-1)$ and $w=v-g(g\cdot v)/40$ for positive projected rates, up to a common energy normalisation. The two readout shafts still run together. Frequency rank means the dimension over the rationals of the span of the forty rates. The shared constraint $g\cdot w=0$ caps it at 39.

Choose one sampling rotor $i$ uniformly and use $N$ successive turns. Choose a route once for the whole trial. Its length $R$ is one with probability $7/8$. Otherwise start with two gates and keep extending with probability $1/2$ at each step. Thus $\Pr(R=l)=2^{-l-2}$ for $l\ge2$ and $\mathbb E R=5/4$. Choose each receiver independently and uniformly from the other 39, allowing repeats. A repeated receiver uses the same angular offset. Each distinct receiver has an independent uniform field direction held throughout the trial. The turns supply order locally. The chosen number of turns and the stop rule are inputs.

Each of $N$ equal packets passes through those gates in series. For $H(u)=((1+\cos u)/2)^2$ and a route $J$, its transmission function is $K_J(u)=\prod_{j\in J}H(u_j)$ with multiplicities. Storage of total delivery $X$ has mean $U(X)=X-X^2/2$ under an independent uniform capacity. Compare equal incident energy and equal route laws. We retain the previous accounting per trial and assign no extra rate-dependent charge to recirculation. The ideal route has finite mean length and no hard length cap.

## The exact penalty

For each pilot use the remaining 39 coordinates in turns per pilot turn, $r_j=w_j/w_i$. Initial angles relative to the fields are joint uniform, even conditional on the collective phase. Write $c_k$ for the Fourier coefficients of $K_J$ on this torus and $D_N(t)=N^{-1}\sum_{s=0}^{N-1}e^{2\pi ist}$. Translation by $2\pi r$ at each turn and orthogonality give

$$\mathbb E[U(X)\mid i,J]=U(c_0)-\tfrac12\sum_{k\ne0}|c_k|^2 |D_N(k\cdot r)|^2.$$

Put $\mu=\mathbb E U(c_0)$. All rate vectors pay the same penalty from **mandatory** indices, the nonzero integer multiples of $g$ with the pilot coordinate deleted. These have integer $k\cdot r$ by the shared relation. Call that mean penalty $B$. A mandatory coefficient needs all 39 receivers, so $0\le B\le\Pr(R\ge39)=2^{-40}$. All other nonzero indices will be called extra indices.

Averaging over routes and pilots gives the local return

$$L_N(w)=\mu-B-\sum_{i,k\ \mathrm{extra}} W_{ik}|D_N(k\cdot r)|^2,\qquad W_{ik}=\mathbb E_J |c_k|^2/80.$$

Every such weight is strictly positive. Repeat each receiver $|k_j|$ times and use the Fourier mode of sign $k_j$ on each occurrence. Its gate coefficient is $1/4$, every coefficient is nonnegative and this finite route has positive probability. All weights together sum to at most $1/8$ by Parseval and $\operatorname{Var}(K_J)\le1/4$.

If $k\cdot r$ is an integer, append its negative at the pilot to get an integer relation among rates. Conversely, deleting the pilot from any integer relation gives a resonant index. A relation outside the line of $g$ always gives an extra index, since the pilot coefficient is uniquely determined. As $g$ is primitive, its rational multiples that are integral are integer multiples.

The squared window tends to zero off the integers and is exactly one on them. Dominated convergence therefore gives

$$\lim_{N\to\infty}L_N(w)=\mu-B
\quad\Longleftrightarrow\quad
\operatorname{rank}_{\mathbb Q}(w)=39.$$

Any fixed lower-rank vector has at least one extra positive weight that it loses at every horizon. Every fixed rank-39 vector eventually beats that rival at all sufficiently long horizons. The threshold depends on the rival. If trial rates are drawn from a fixed law, averaging the nonnegative limiting penalty gives the same optimality criterion with rank 39 required almost surely. This compares expected returns, without assuming the population can learn or inherit a precise real vector.

## Why a finite contest cannot enforce this rank

For raw $v_j\in[1,2]$, round down on a grid of spacing $1/b$ for any positive integer $b$, then project as before. The new raw rates remain in the box. Projected rates change by at most $2/b$ and both sets lie in $[1/2,5/2]$. Every new rate is an integer multiple of $1/(40b)$ before common rescaling, so one fundamental suffices. Restoring equal kinetic input rescales all rates together and leaves the ratios unchanged.

Each ratio changes by at most $24/b$. Couple the initial relative angles and routes. Both $H$ and $U$ have Lipschitz constant at most one, and a product of factors in $[0,1]$ changes by at most the sum of their changes. Averaging the angular errors $2\pi s(24/b)$ over turns and using the mean route length gives

$$|L_N(w)-L_N(w_{\rm rounded})|\le30\pi(N-1)/b.$$

In particular the supremum at each finite horizon equals the supremum over rank-one inputs in this projected box. One sufficiently fine grid works for all shorter horizons too. It need not preserve exact equality or keep the same physical period. At the level of a population with varying rates, rounding each draw gives rank one **per family**. A fixed vector doing at least as well as the population mean exists by continuity on the compact raw box, and it too can be approximated.

## A finite separation from the previous example

For the specific [100 through 139 construction](CLOCK_RAY_BUFFER.md), count ordered triples of distinct rates with $w_j+w_k=2w_i$. There are 760 among $40\cdot39^2=60,840$ ordered two-gate choices including repeats. At length two the coefficients at $(1,1)$ and $(-1,-1)$ both equal $1/16$. Together they lose $1/256$ whenever the relation holds. Consequently this particular rival has an extra loss of at least

$$\frac{760}{16\cdot40\cdot39^2\cdot256}.$$

For comparison take independent uniform raw rates on $[1,2]$ before projection. The expected extra loss is at most $7/(8N)$. Here is the uniform estimate behind that claim.

Append a zero at the pilot to $k$ and write $a_j=g_jk_j$, $\bar a=\sum a_j/40$. On the nonpilot coordinates the integers $a_j$ are not all equal for an extra index. Fix all raw coordinates except the pilot and a receiver $j$ to be chosen. Change variables from $(v_i,v_j)$ to $(X,v_j)$ with $X=w_i$. The inverse Jacobian is $40/39$. The possible $X$ interval has length at most one. At fixed $X$, the numerator $k\cdot w$ is affine in $v_j$ with slope

$$g_j(a_j-40\bar a/39).$$

The mean here is the mean of the 39 nonpilot integers. Choose a receiver at distance $d\ge1/2$ from it. As $v_j$ ranges over its allowed interval of length at most one, $k\cdot r$ thus has absolute slope $d/X$. A nonnegative periodic function with unit-interval integral $1/N$ has integral at most $(1+\ell)/N$ over an interval of length $\ell$. Apply this to $|D_N|^2$ and change variables back. The conditional expectation is at most $(40/39)(1+X_{\max}/d)/N<7/N$, since $X_{\max}\le5/2$. Sum against the weights. A common rescaling drops out of all these ratios.

At $N=4,194,304$ this gives the projected ensemble **more than $10^{-6}$ additional local return per unit input** over that particular repeating rival. The exact lower margin using just the 760 cases is about $2.84\times10^{-6}$. The minimum sufficient horizon remains open. The advantage is small and measured per trial.

## Does the three-way competition survive?

Keep the joint route, copying, half assortment and costs of RayBuffer. Only the local route changes. Use $N=4,194,304$ and a joint-route probability $\lambda$ between $1/4$ and $0.27$. Every family has local return at most $\mu\le39/128$ by concavity and $K_J\le H$ at its first gate. Type C with fresh uniform raw inputs earns at least $\mu-1/2048$ since $B+7/(8N)<1/2048$. Identical B loses at least $(7/8)(17/256)$ from $\mu$ on the single-gate routes alone.

These local returns are independent of the inherited setting. The seed, slope and first-moment recurrence in RayBuffer therefore still apply. After the C cosine moment reaches $0.9$, its advantage over A and B respectively is bounded below by

$$\lambda(9/64)(9/50)-1/200-1/2048,\qquad
(1-\lambda)(7/8)(17/256)-\lambda(17/128)-1/200-1/2048.$$

Both exceed $1/1300$. The same ratio contraction proves eventual takeover in that three-type model. The four-million-turn trial does not imply rapid growth in physical time. This result does not show takeover against every possible repeating rival, account for manufacture of the routing apparatus, or derive the clock constraint itself.

## Verification

[RayLoop.lean](RayLoop.lean) proves convergence of the abstract countable weighted sum, its zero-limit criterion, the loss from a resonant term, and scalar rounding, density and contest bounds. The mapping from oscillators to positive weights, integer-relation argument, integration and combination with RayBuffer are written mathematics. [The script](check_ray_loop.py) enumerates the 60,840 routes, checks 36 angular averages directly and tests 112,320 rounded ratios. Run here with Lean 4.36.0 and Mathlib and Python 3.10 or newer with assertions enabled.

~~~sh
lake env lean -j1 -DwarningAsError=true RayLoop.lean
python3 -B check_ray_loop.py
~~~
