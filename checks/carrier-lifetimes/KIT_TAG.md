# Can selection keep a few specialists without making a shared clock more common?

[Port mechanism and waiting times](KIT_TRAP.md) · [Lean algebra](KitTag.lean) · [Exact checks](kit_tag.py)

A second tag on each stored packet helps a population fill its stores. A single producer can decline to pay for that capability and still benefit from its neighbours. In a model with a quarter-unit maintenance fee, the distinction between the two levels creates an interval of coexistence.

**At 37.5% clonal grouping, the stable population share of specialists approaches zero while the expected number in a randomly mixed group approaches 6.90560638.** The equilibrium probability of a spanning loop in those groups still approaches $1/e$, the same as in a population with no specialists. Making specialists common enough to change that probability takes stronger assortment.

These statements concern a population law using equilibrium returns. The [time to discover a loop](KIT_TRAP.md) can be very long. The law does not describe groups that reproduce during their initial search.

## Who earns what?

Set capacity $K=2$. In the port model an ordinary site stores each packet in one way, and a specialist can tag it in two ways. When both ports of its current site are free, the carrier may also diffuse to any other site with both ports free, with reciprocal weight $1/(2(n-1))$ per destination before division by $2n+2$. In reachable states this can only happen at the empty configuration. All preparations then communicate. Start at any site. Each enabled labelled packet move has the same reciprocal weight. Phase-dependent reciprocal weights from the companion model also work, provided private phase multiplicities are independent of type. The equal-energy tag alternatives affect the walk. The fee enters only in the reproduction step.

This small change to the base walk matters. With a fixed initial root and no diffusion, each root has a separate communicating component. In a mixed group those components can differ in size. Free motion between empty sites weights a component by its number of states. Uniform initial choice without that motion would instead average the separately normalized means. For one specialist among three sites its mean storage is $202/145$ with diffusion and $10394/7749$ with uniform choice of a fixed component. The two homogeneous groups are unchanged by symmetry.

A site's return is one plus its expected stationary packet count, less a fee of $1/4$ for a specialist. No payment depends on agreement, number of contacts, or graph shape. With probability $r$ the entire group is sampled from one parental type and otherwise the $n$ types are independent with specialist probability $p$. The clonal parental type has that same marginal $p$. Individuals transmit type in proportion to return and the groups are redrawn. This is a prescribed infinite-population selection rule with inheritance and comparable reproductive trials.

Let $G_n$ be mean storage per member of an all-specialist group minus the all-ordinary mean. Let $B_{n,d}$ be the change in a focal site's own mean storage from switching to specialist with exactly $d$ specialist neighbours among the other $n-1$ members. The focal return difference is exactly

$$
D_n(p)=rG_n+(1-r)\mathbb E[B_{n,d}]-1/4,\qquad d\sim\operatorname{Binomial}(n-1,p).
$$

In the interior the sign of the frequency change is the sign of $D_n(p)$. At a downward crossing selection pushes toward the crossing from both sides. We check local stability for the discrete update at the limiting scale below.

## How to compute the advantage without assigning a benefit to cooperation

Let $a,b,c$ be stationary weights for the ordinary focal site to hold zero, one, two packets, respectively. Changing this site alone multiplies those weights by $1,2,4$ respectively. Every allowed tag assignment can be reached and each tagged state has the same weight. Thus

$$
B_{n,d}=\frac{2b+8c}{a+2b+4c}-\frac{b+2c}{a+b+c}
=\frac{ab+6ac+2bc}{(a+2b+4c)(a+b+c)}.
$$

For a direct computation let $m$ sites be visited. There are $n!/(n-m)!$ words counting all starts. The numbers of sites at heights 0, 1 and 2 are $(n-m+1,m-1,0)$ for a path, and $(n-m,m-i,i)$ for a loop after $i$ extra moves, $0\le i\le m$. Mark each possible focal position. For counts $(u,v,w)$ among the remaining sites, the weight summed over specialist assignments is the coefficient of $z^d$ in

$$
(1+z)^u(1+2z)^v(1+4z)^w.
$$

All label permutations have identical totals by symmetry. The common factors from choosing the start, focal site and assignment cancel.

## Why the number of specialists matters

Under the ordinary law the number of omitted sites approaches Poisson with mean one. Paths have probability tending to zero. Conditional on a loop of length $m$, the extra count $i$ is uniform from zero to $m$. The fraction $x=i/m$ therefore tends to a uniform variable on $[0,1]$, independent in the limit of the omitted count. Given these two numbers the sites are exchangeable. For any fixed finite list their heights converge conditionally to independent draws of $1+\operatorname{Bernoulli}(x)$, by sampling without replacement.

With $d$ fixed specialists, reweight by the product of their tag multiplicities. The tilt is bounded by $4^d$. In the limit, after averaging their heights, it is proportional to $(1+x)^d$. It leaves the limiting omitted count unchanged. The ordinary focal probability of two packets tends to

$$
t_d=\frac{\int_0^1 x(1+x)^d\,dx}{\int_0^1(1+x)^d\,dx}.
$$

So $B_{n,d}\to B_d=t_d(1-t_d)/(1+t_d)$. The mean $t_d$ starts at $1/2$, increases strictly because each extra tilt raises it by the variance divided by $1+t_d$, and approaches one by concentration at the upper endpoint. Thus $B_d$ decreases strictly from $1/6$ to zero.

**Growing numbers of neighbours.** For any sequence $d\to\infty$ with $d<n$, $B_{n,d}\to0$. To see this, divide the tilt for $s$ specialists by $4^s$ to obtain $2^{-Z}$, where $Z$ is their total deficit from full stacks. The normalizer is at least a constant times $1/(s+1)$ uniformly for large $n$. Under the ordinary law, spanning loops have probability bounded away from zero. Conditional on one, all $s$ marked sites are full with probability

$$
\frac{\sum_{i=s}^n\binom{i}{s}}{(n+1)\binom ns}=\frac1{s+1}.
$$

The tilted probability of $Z\ge\epsilon s$ is consequently at most a constant times $(s+1)2^{-\epsilon s}$. By exchangeability and boundedness, the expected deficit of a specified specialist tends to zero. For $s=d+1$, removing the focal tag changes probabilities by a factor at most four, so its ordinary mean also tends to two. This proves the assertion for all growing $d$, including almost unanimous groups. In particular $G_n\to2-3/2=1/2$.

## Two different thresholds

For a rare mutant take the frequency limit first at fixed $n$, then let $n$ grow. The specialist can invade an ordinary population in the limiting sign test precisely for $r>1/4$, since its advantage tends to $r/2+(1-r)/6-1/4$. In an almost entirely specialist population its advantage tends to $r/2-1/4$. At either equality the corresponding limiting difference vanishes.

For $1/4<r<1/2$ both types invade from rarity for sufficiently large groups. At any fixed positive specialist frequency the specialist loses for large $n$. We can locate the transition. At $p=\lambda/n$,

$$
D_n(\lambda/n)\longrightarrow
H(\lambda)=r/2+(1-r)\mathbb E[B_P]-1/4,\qquad P\sim\operatorname{Poisson}(\lambda).
$$

This follows by binomial convergence and boundedness. The same holds for converging sequences of $\lambda$, giving uniform convergence on compact intervals. The derivative converges there as well. Differentiate the binomial polynomial in $\lambda$ to replace $B_{n,d}$ by $(n-1)(B_{n,d+1}-B_{n,d})/n$ with $n-2$ trials and keep the factor $1-r$. The limit is strictly negative because $B_{d+1}<B_d$.

Thus $H$ has exactly one zero $\lambda_*>0$. No sequence of zeros of $D_n$ can have $np\to\infty$, since then $d$ diverges in probability and the difference tends to $r/2-1/4<0$. Compact convergence and the derivative test now give exactly one interior zero $p_n$ for all sufficiently large $n$, and $np_n\to\lambda_*$. In random groups the count of specialists stays tight, so the fixed-$d$ argument gives limiting spanning probability $1/e$ by truncation. In clonal groups the fraction founded by specialists tends to zero as well. For $r>1/2$ the group term alone eventually dominates the fee uniformly in $p$, and selection takes any positive frequency to one.

For the discrete update the derivative at the interior zero is $1+p_n(1-p_n)D'_n(p_n)/\bar W_n$, with mean return $\bar W_n\ge3/4$. Its correction is strictly negative for large $n$. For $d\ge1$ the integral formula gives $1-t_{d-1}=(2-d/(2^d-1))/(d+1)$. Thus $d B_{d-1}\le d(1-t_{d-1})/2<1$. Using the Poisson identity,
$$
\lambda\mathbb E[B_P-B_{P+1}]=\mathbb E[P(B_{P-1}-B_P)]\le1,
$$
with the zero term interpreted as zero. The limiting upper bound on the magnitude of the correction is therefore $(1-r)/(3/4)<1$. Its magnitude is also bounded away from zero by strict negativity of $H'(\lambda_*)$, $\lambda_*>0$ and $\bar W_n\le3$. This gives local stability, without a global convergence claim for the interior equilibrium.

## Numerical check

At $r=3/8$ the target is $\mathbb E[B_P]=1/10$. Exact rational bounds give $6.90560637<\lambda_*<6.90560640$. The control removes the positive exponential factor from the Poisson series, sums through 60 and bounds the absolute remainder by the next unweighted power term divided by $1-\lambda/62$.

| Group size | Group gain before fee | Focal gain when alone | Focal gain when all others specialize | $n p_n$ |
|---:|---:|---:|---:|---:|
| 8 | 0.5432 | 0.2760 | 0.2226 | Specialist favoured throughout |
| 16 | 0.5257 | 0.2250 | 0.1316 | Specialist favoured throughout |
| 32 | 0.5142 | 0.1968 | 0.0716 | 17.7383 |
| 64 | 0.5075 | 0.1820 | 0.0374 | 10.7952 |
| 128 | 0.5038 | 0.1744 | 0.0191 | 8.6369 |

Run `python3 -B kit_tag.py` beside [kit_trap.py](kit_trap.py). The script checks 28 means against enumeration with tag multiplicities, separately walks six fully labelled three-site cases, and compares the two initial-root laws. Larger sizes use exact polynomial coefficients. One coefficient sign change gives a unique positive root in the odds $p/(1-p)$ by Descartes' rule together with the endpoint signs. Finite brackets use rational bisection.

Run `lake env lean -j1 -DwarningAsError=true /path/to/KitTag.lean` with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Eleven statements cover the tilt identity, monotonicity, limiting thresholds and frequency comparison. Counting, asymptotics, equilibrium arguments and model interpretation are written proofs. Neither inheritance nor a physical cost of the second tag is derived.
