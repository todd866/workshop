# Can local offspring placement select a shared clock?

[Paid feedback](CLOCK_RAY_TOLL.md) · [Resource contest](CLOCK_RAY_PATCH.md) · [Lean](RayBrood.lean) · [Reproduction script](clock_ray_brood.py) · [Index](README.md)

A paired founder H loses a direct contest against an independent founder B, averaging $4/3$ sites to B's $5/3$. Two H founders together fill all three sites. Two B founders sometimes leave one empty. Can the collective advantage prevail without choosing partners by strategy?

In the previous model we prescribed a probability of meeting one's own type. Here **the next generation of partners comes from the sites the parents actually won**. Even when the local pair is picked at random, H approaches 84.82% of the population in the H versus B contest. A small preference for retaining siblings can take H all the way to fixation.

| Fraction of three-child patches using the sibling rule | Limiting H share against B |
|---:|---:|
| 0 | 84.8174% |
| 1% | 87.1508% |
| 3% | 91.9248% |
| 6% | 99.3644% |
| 6.25% or more | 100% |

These are deterministic frequency limits from any initial patch distribution containing both types. Fixation means convergence of the share to one. No finite generation is required to eliminate the last competitor. A reliable enough external receiver changes the outcome.

## What is inherited and what is supplied

Retain the four strategies and the [mechanical payment windows](CLOCK_RAY_TOLL.md) of the earlier model. A founder contains two oscillator chains. B keeps them independent. H uses opposite catches and the resulting shared vibration. S and R respectively add a receiver to B and H. It redirects half of blocked attempts. The low and high receiver charges are 0.001 and 0.009 per attempt. The common clock is local to an H or R founder. No rule rewards synchrony.

Each patch has two founders and three fresh sites. Successful claims become children with the parent's strategy. Each patch produces two or three children.

1. Keep two children as the local founding pair for the next harvest. If only two sites filled, keep both.
2. If three sites filled, with probability $\alpha$ retain two children of the same parent. Otherwise choose a uniformly random pair. A triple always has siblings since it has only two parents. All three children may also have one parent.
3. Send the remaining child to a common pool. Pair pool members by independent random matching in the infinite-population limit. Every child enters the next generation exactly once.

A physical interpretation of the sibling branch would be a retained parental link. We supply this link probability and the local settlement rule. There is no query for a strategy, genotype or phase. When two siblings and one other child occupy the sites, the probability that the siblings stay together is

$$k=\alpha+(1-\alpha)/3=(1+2\alpha)/3.$$

So $k=3/8$ corresponds to $\alpha=1/16$. Even at $\alpha=0$ the patch retains two children locally. This distinction matters when comparing with complete mixing.

## Count the next generation

Take H against independent type I, which may be B or S. Let $i,m,h$ be the proportions of II, IH and HH patches, with $i+m+h=1$. I's individual share is $x=i+m/2$. Write $\ell$ for the chance that II produces only two children and $w$ for the chance I wins twice in IH. In these contests IH always produces a split triple and HH always fills.

| I | $\ell$ | $w$ |
|---|---:|---:|
| B | 1/3 | 2/3 |
| S, low fee | 3/32 | 5/6 |
| S, high fee | 3/32 | 1/2 |

The pool mass per old patch is $D=1-\ell i$ and the new patch mass is $T=1+D/2$. The I migrant mass is

$$z=(1-\ell)i+[w(1-k)+(1-w)k]m.$$

An IH patch that produces two I children sends an I migrant precisely when the local pair is mixed. If it produces only one I child, that child travels precisely when the H siblings stay together. Counting local pairs and then pooled pairs gives

$$
\begin{aligned}
T i' &= i+kwm+z^2/(2D),\\
T m' &= (1-k)m+z(D-z)/D,\\
T h' &= h+k(1-w)m+(D-z)^2/(2D).
\end{aligned}
$$

Adding the first row and half the second gives a useful check.

$$2T(x'-x)=(w-1/2)m-\ell i(1-x).$$

**The sibling rule cancels out of the immediate change in individual shares.** It changes who meets whom next. The first term is I's gain in mixed patches. The second is its loss through vacancies in pure patches.

## Why the threshold is sharp for B

For I = B the individual share stays level exactly when $m=f(i)=2i(1-i)/(1+i)$. Substitute that value into the first row.

$$T(i'-i)=\frac{i(1-i)G(k,i)}{6(1+i)^2(3-i)},$$

$$G(k,i)=[8k-(3-i)(1-i)] (3-i)+4ik^2(1-i).$$

For $k\ge3/8$, $G$ is positive throughout $0<i\le1$, including at the critical parameter. Below $3/8$ it increases strictly from a negative value to a positive one. In that case there is precisely one interior equilibrium. Its B share is $2i/(1+i)$ at the unique root. For random local pairs $0.08214921<i<0.08214922$. The factors of $i$ and $1-i$ in the drift also allow the two pure endpoints.

### Why trajectories converge

Here is the comparison argument behind the table. Order states by increasing $i$ and decreasing $h$, with $m=1-i-h$. The map preserves this order. At fixed $i$, increasing $h$ decreases $i'$ and increases $h'$ by the displayed rows. At fixed $h$, increasing $i$ increases $i'$ since $z$ increases and $D,T$ decrease. For the remaining derivative put $r=(D-z)/D$. In this contest $Dr=h+(1+k)m/3$. Then $h'\le r$ because $h+km/3\le Dr\le r$ and $Dr^2/2\le Dr/2$. Thus

$$T\,\partial_i h'=-k/3-(1+k)r/3+(r^2+h')/6<0.$$

Comparable points can be connected inside the triangle by first decreasing $h$ and then increasing $i$. This proves the order assertion.

* Near all B, fix $i<1$ close to one. At $m=0$ we have $i'<i$ since $z=(2/3)i$ and $z^2<iD^2$. At $m=f(i)$ we have $i'>i$ by the sign of $G$. Choose an intermediate $m$ with $i'=i$. Now $m<f(i)$ implies $x'<x$, hence $h'>h$. This upper bounding state moves down in the order. Its iterates decrease to a fixed point by bounded monotonicity and continuity. The positive initial $h$ excludes all B as its limit.
* For $k\ge3/8$ this leaves only all H. The upper bounding state can be chosen above any interior state, which proves convergence to all H.
* For $k<3/8$ take $i>0$ close to zero. At $m=f(i)$ we have $i'<i$, while at $m=1-i$ we have $i'>i$ for small $i$ by the positive term $kwm$. Choose an intermediate $m$ with $i'=i$. Then $x'>x$ and $h'<h$. These lower bounding states approach all H since $kwm\le i(T-1)$. Their iterates increase and cannot converge to all H. Choose the two bounds on opposite sides of both the starting state and the interior fixed point. By order preservation they converge to that same fixed point and squeeze the given trajectory.

If both types are present, one update suffices to give positive $i$ and $h$ even from boundary states. This follows from the local pure pairs or the positive $kwm$ and $k(1-w)m$ terms. The bounds work for these states as well.

## The other challengers

The two-type limits below assume both competitors are present and $1/3\le k\le1$.

* **H against S at the higher fee.** The direct contest is a tie in expectation. The change equation makes $x$ nonincreasing with limit below one. Its successive drops tend to zero, so $i$ tends to zero. The term $kwm$ in the first row then forces $m$ to zero. H wins.
* **H against S at the lower fee.** Define $L=h+17m/40=1-i-23m/40$. Substitution gives $T(L'-L)\le-(m+ih)/50$. For this bound use $Tm'\ge(29/32)ih$ from the migrant term. Since $L$ is nonnegative and decreasing, $m$ and $ih$ tend to zero. Also $h$ converges to the limit of $L$, which started below one. Hence $h$ tends to zero. S wins.
* **H against R.** All patches fill. In mixed patches H earns $83/48>3/2$ sites on average. Its share increases by $11m/144$ per generation, so the mixed fraction tends to zero. A limiting mixture of pure HH and RR patches would send both types into the pool and create a positive mixed fraction. Only all H is possible.

## Can all three challengers invade at once?

Consider the all-H state. For each rare type take coordinates for its pure patches and its mixed patches with H. Let $t$ be the expected number of sites it wins against H and $b$ the probability it wins two. Here the rare type cannot win three against H, though R can win zero. With $\ell$ the vacancy probability in the rare type's pure patch, the first-order update in these two coordinates is

$$\frac1{3/2}\begin{pmatrix}1&kb\\1-\ell&t-2kb\end{pmatrix}.$$

Each pure patch retains a pair and sends a migrant with probability $1-\ell$. Each mixed patch retains a rare pair with probability $kb$. The remaining rare children enter mixed pairs to first order, as pairing two rare migrants costs a second power of the rare mass. The derivative of the normalizer contributes zero to coordinates absent at the resident state.

For the unscaled matrix $M$ put $\delta=3/4-t/2+k\ell b$. On the positive vector $v=(2kb,1)$,

$$M^2v=(3/2)^2v-\delta\,(2kb,\ 3+2(t-2kb)).$$

Thus a positive margin gives strict contraction after two steps in the maximum norm weighted by $v$. A negative margin gives expansion on the corresponding face and a zero margin gives a neutral direction.

| Challenger | $t$ | $b$ | $\ell$ | Margin |
|---|---:|---:|---:|---:|
| B | 5/3 | 2/3 | 1/3 | $-1/12+2k/9$ |
| S, low fee | 11/6 | 5/6 | 3/32 | $-1/6+5k/64$ |
| S, high fee | 3/2 | 1/2 | 3/32 | $3k/64$ |
| R | 61/48 | 5/16 | 0 | $11/96$ |

Patches containing two different challengers also count. In the derivative they produce at most one local pair of their own combination, scaled by $2/3$. They can feed the three blocks above, which cannot feed them to first order. Thus the derivative is block triangular. When all three margins are positive, give these additional coordinates sufficiently large weights in the maximum norm for the squared derivative. Their contribution to the other rows then becomes small under the convention $\max_j w_j |x_j|$, with reciprocal vector entries as weights within each block. The squared map contracts near all H by continuity. The map is smooth there since the migrant pool has positive mass.

Consequently **the all-H population is locally exponentially stable against all three challengers together at the higher fee exactly when $\alpha>1/16$**. At equality the blind direction is neutral to first order. The two-type proof still gives convergence against B, without a claim of exponential convergence. At the lower fee S can always invade. This local calculation does not classify the global four-type dynamics.

### A numerical check beyond the proof

Start the four types at equal shares, with independent partners at generation zero. The ten patch frequencies then evolve by the placement rule. Selected shares after 3,000 generations are shown below. These are finite-time floating-point results.

| Fee | Sibling rule | B | H | S | R |
|---|---:|---:|---:|---:|---:|
| Low | 0 | 42.0501% | <0.001% | 57.9499% | <0.001% |
| Low | 1/16 | 4.2571% | <0.001% | 95.7429% | <0.001% |
| High | 0 | 15.1826% | 84.8174% | <0.001% | <0.001% |
| High | 1/16 | 0.7056% | 99.2944% | <0.001% | <0.001% |

## Reproduce and audit

Run `python3 -B clock_ray_brood.py` with Python 3.10+ and assertions on. Keep the neighbouring [Toll](clock_ray_toll.py), [Patch](clock_ray_patch.py), [Race](clock_ray_race.py) and [Write](clock_ray_write.py) scripts and [RayToll.lean](RayToll.lean) alongside it. The script enumerates parental assignments and local pairs, checks child conservation, compares 1,820 exact patch transitions with the reduced equations, checks the derivative blocks and brackets the equilibrium. Only the four-type iteration and decimal display use floating point.

Run `lake env lean -DwarningAsError=true /absolute/path/to/RayBrood.lean` in a Mathlib project using Lean 4.36.0. The 19 Lean theorems cover count and drift identities, root classification, comparison bounds, the weighted decay inequality and the linear block algebra including the simultaneous margin threshold. Deriving the patch equations, the derivative and the convergence arguments from those inequalities remains written mathematics.

This replaces an assigned frequency of meeting one's own type with a settlement mechanism. It still assumes grouping into patches, inherited traits, a local pair, a migrant pool, replenished sites and distinct harvests. No universal clock, spontaneous origin of the paired design or cost-free thermodynamic process follows.
