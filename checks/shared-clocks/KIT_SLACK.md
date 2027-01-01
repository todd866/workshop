# When does a shared clock make one more independent rhythm worth paying for?

[Lean](KitSlack.lean) · [Exact checks](kit_slack.py) · [Peer assembly](KIT_PEERS.md) · [Work and phase rules](KIT_FRONT.md)

A population can agree on every public tick yet lose work because its private motions obey one extra relationship. Even the complete histories of any proper subset of the working links have identical joint distributions in the two populations. The difference appears when the whole group gets **two chances to fill one cell**. One member can break the relationship for everybody. A second intervention costs just as much and adds nothing.

For two working links, the success probabilities for two opportunities picked uniformly without replacement from a long local window tend to the following values.

| Private motion | Stored credit per trial |
|---|---:|
| Identical loads and identical initial charges | 73.0000% |
| Same marginal loads, one hidden frequency relation, independent initial charges | 92.0615% |
| Independent loads and independent initial charges | 92.7100% |

The last two cases have exactly the same success probability of 75% on one opportunity. The difference is about 0.65 percentage points with two. It vanishes if the two payments are additive. The long-window comparison counts output per trial with the same packet access in both groups. It says nothing about output per second.

## The physical comparison

Use a star of $D=2k\ge2$ spokes from the [paid contact model](KIT_FRONT.md). Each endpoint is a three-site loop. They can assemble by [two-sided local adjustment](KIT_PEERS.md) from arbitrary independent starting markers. The centre is a physical collection site, with no priority in the marker rule. The comparison below starts after admission. All groups have the same geometry and access to prepared packets.

Only the first port on each spoke is used for this storage task. Condition on the same private internal orders and second-port service in both populations. At a new level cut prepare fresh, independent left charge fractions $x_i$ uniform on the circle, with the centre as left end. Draw fixed operating loads $q_i$ as below. These are new service jobs after assembly, outside the narrow intervals used to certify retries. Equal markers permit all such jobs on the tree. For a physical installation the centre can announce a future level at least three layers ahead, let each loop park on reaching it and replace the first rung at each parked pair. Heights are aligned by the existing contacts. Before all reach the target, a source among the lowest vertices can advance. At the common cut the base stores are empty. Five credits more than cover the 30 units for each replacement. Reserve these and the cost of notices from earlier service before the trial. Fresh loads, random initial charges and control logic are supplied. Neither the installation nor the test changes the steady marker.

At the centre's $n$th port-0 advance after this preparation, the centre receives the high of spoke $i$ precisely when

$$x_i(n)=\{x_i-nq_i\}\ge q_i.$$

This is an actual simultaneous local event. A single site advance processes all its incident edges, even if the remote ends catch up at different events. A high at the centre offers a twelve-unit credit that clears on the corresponding low. A high at the leaf pays there instead. On an eligible advance the centre can earmark one of its high claims if the cell is still empty. A pending claim reserves it until clearance. The tree guarantees eventual completion. All other surplus exits this task. No receipt is counted twice.

Give the cell two openings on distinct local advances chosen uniformly from $0,\ldots,T-1$, with $T\ge2$. This is a supplied local demand schedule. No globally simultaneous layer or external clock is required. One trial produces one credit if either opening works and zero otherwise. In particular, whether a link leads is physically consequential.

## Two populations invisible to all proper subgroups

Write $s_i=+1$ on $k$ spokes and $-1$ on the others. Sample independent uniform circular offsets $U_i$ on a ring of neighbouring suppliers and centre residues in $[-1/2,1/2)$. Put

$$t_i=s_i(U_i-U_{i+1})\pmod1.$$

The sole joint constraint is $\sum_i s_i t_i=0\bmod1$. Removing any one edge opens the ring into a path. Conditional on one starting offset, successive differences on a path are independent uniform by translation invariance. Thus every proper subset has the independent law. For two spokes there are two directed differences of the same two offsets.

One supplier may instead pay to replace its difference with a new independent uniform draw. The other $D-1$ differences are already independent. One replacement makes the full vector independent, as do any further independent replacements. The ring sets up the loads only. It adds no extra veto edges to the service tree.

With $h=1/5$, each supplier independently given its $t$ draws $Z\in\{-1,0,1\}$ and fixes

$$
p_{-}=(1/2+t^2+t)/2,\qquad p_0=1/2-t^2,\qquad
p_{+}=(1/2+t^2-t)/2,\qquad q=1/2+h(t+Z).
$$

The probabilities are positive and sum to one. Loads lie in $[1/5,4/5]$. This particular distribution is chosen to control two confounders. For every $t$ the conditional first and second moments of $q$ are $1/2$ and $1/4+h^2/2=27/100$. Neither a different mean demand nor a different product of conditional second moments can explain the result.

In the constrained population $5\sum_i s_i q_i$ is an integer. Every proper subvector has a density, hence almost surely no rational relation with one. There is exactly one independent integer relation, including integer constants. After a redraw the full vector has a density and almost surely none. By the torus rotation criterion the first-port charge orbit has closure of dimension $D-1$ before and $D$ after, allowing finitely many connected components in the former case. These dimensions refer to motion over the common count. All proper subsets have the same law of their loads, charges and entire sequences of leading roles in both cases. This claim excludes the suppliers' internal draws, intervention flags and the interleaving times of the rest of the population.

## Every finite window

At a single opening the conditional miss probability given the loads is $\prod q_i$. Its mean is $2^{-D}$ with or without the constraint. For two openings $\ell$ advances apart, the failure probability of one spoke conditional on its load is the circular overlap

$$b_\ell(q)=(q-\{\ell q\})_+ +(q+\{\ell q\}-1)_+.$$

Write $m_\ell(t)=\mathbb E[b_\ell(q)\mid t]$. With independent offsets, both openings fail for the whole group with probability $(\int m_\ell)^D$. Under the constraint, the two halves have the same circular sum. That sum is uniform, and the halves are conditionally independent given it. The density weighted by the product of the $k$ individual misses is $f=m_\ell^{*k}$, the $k$-fold circular convolution with unit total underlying measure. Consequently the gain from one redraw at this lag is

$$
g_\ell=\int f^2-\left(\int f\right)^2
=\sum_{j\ne0}|\widehat m_\ell(j)|^{2k}\ge0 .
$$

The first equality is the variance of the conditional failure probability. The second uses convolution and [Parseval on the torus](https://math.mit.edu/classes/18.117/lecture_notes1.pdf#page=43). The bounded piecewise continuous functions here are in $L^2$. At lag one,

$$m_1(t)=h(1/2+|t|/2-|t|^3).$$

It is nonconstant, so some nonzero Fourier coefficient survives every finite convolution power. Thus $g_1>0$. The gain

$$G_T=\frac{2}{T(T-1)}\sum_{\ell=1}^{T-1}(T-\ell)g_\ell>0$$

holds for every finite window. There is no claim of strict gain at every lag. For $D=2,T=2$, integration gives $G_2=191/2688000$. The range of this particular effect can be small.

## Why a gain remains over long windows

Let $M_T(x,q)$ be the fraction of the $T$ advances where every spoke misses. Conditional on the actual path the chance of failing twice is $(TM_T^2-M_T)/(T-1)$. For fixed $q$, take the Fourier series of the box indicator $I_q(x)=\prod_i\mathbf1_{[0,q_i)}(x_i)$. Translate it by $-nq$ and average. A frequency $v\in\mathbb Z^D$ is multiplied by a geometric average of unit complex numbers. This tends to one for $v\cdot q\in\mathbb Z$ and zero otherwise. Squared coefficients are summable. Parseval, dominated convergence and uniform initial charges give

$$
\lim_{T\to\infty}\mathbb E_x M_T^2=
\sum_{v\cdot q\in\mathbb Z}|\widehat I_q(v)|^2 .
$$

The zero frequency averages to $(27/100)^D$ in both populations. Independent loads have only that term almost surely. The constrained population always has $\pm5s$, whose squared coefficients each equal $\prod_i\sin^2(\pi t_i)/(5\pi)^{2D}$. Their expectation is strictly positive. Thus the advantage persists. The fully identical control draws one load and one initial charge for the whole star and its limiting success probability is $1-27/100$.

For $D=2$ the two constrained variables share $t$. If their $Z$ draws agree then $q_1=q_2=q$ and the extra squared Fourier mass is $B(\min(q,1-q))$, with $B(u)=2u^3/3-u^4$. Indeed the length-$u$ circular interval for $u\le1/2$ has triangular overlap with squared integral $2u^3/3$, of which $u^4$ is constant. Complementing an interval preserves its nonconstant squared coefficients. If the two draws differ, the resonance condition almost surely restricts the vectors to $(5j,-5j)$. The extra mass is then $B(1/2-|t|)/625$ from the fractional part of $5q$. This gives the exact excess probability of two misses,

$$G_\infty=\int_{-1/2}^{1/2}
\left[\sum_z p_z^2 B(\min(q_z,1-q_z))
+\left(1-\sum_z p_z^2\right)\frac{B(1/2-|t|)}{625}\right]dt
=\frac{217901}{33600000}.$$

The comparison does not rule out other frequency choices with even better yields. For example, two identical half-loads with perfectly opposed initial fractions guarantee at least one left leader on every layer. The uniform independent initial charges are material. Under that alternative preparation the rank argument alone does not predict the winner.

## Who pays for the extra freedom?

Fix the window and denote its gain by $G$. A member purchasing an independent draw pays $c>0$ in units of the expected stored credit. With $j>0$ such members, the group's extra net return is $G-jc$ relative to zero buyers. For $c<G$ the most productive group has **exactly one** buyer. The model does not single out which member.

Let the group split its gross gain equally. Pool a fraction $\alpha\in[0,1]$ of individual costs across the group, charging each payer the remainder. Use a common positive baseline large enough for every reproductive weight to stay positive. In any mixed group each payer earns $(1-\alpha)c$ less than a nonpayer. Under independent grouping with payer frequency $p$, a focal buyer adds gross value only when none of the other $D-1$ members buys. Its expected reproductive advantage over a nonpayer is

$$W_P-W_N=\frac{G(1-p)^{D-1}-c[D-(D-1)\alpha]}{D}.$$

For proportional copying the change in payer frequency has the sign of this expression at interior frequencies. For $G/D<c<G$, rare payers can invade precisely when

$$\alpha>\frac{Dc-G}{(D-1)c}.$$

Above this threshold the sign changes from positive to negative at $p_*=1-(c[D-(D-1)\alpha]/G)^{1/(D-1)}$. For two spokes and $c=0.005$ the limiting threshold is about 70.30%. With two adjacent chances even full pooling cannot pay that price. This is a comparison of expected copying returns in a supplied random grouping model. Reproduction, risk sharing, fresh draws, the special load distribution and the storage task are inputs. There is no objective term for dimensionality, synchronisation or agreement.

## Verification

[KitSlack.lean](KitSlack.lean) checks 13 steps covering the conditional probabilities and moments, the lag-one formula, finite variance and strict gain, within-group disadvantage, total return and the invasion threshold. The continuum, orbit, history and reproduction arguments above remain written. [kit_slack.py](kit_slack.py) integrates the piecewise polynomials by exact rational interpolation. It also checks 495 rational duty overlaps, 50,414 terms in constrained finite-grid comparisons and 32,088 individual comparisons. These are mathematical controls, not measured biological or cosmological effects.

Run `python3 -B kit_slack.py` and `lean -j1 -DwarningAsError=true KitSlack.lean` with Python 3.10+ and Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on the search path.
