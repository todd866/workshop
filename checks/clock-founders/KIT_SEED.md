# How many founders does a shared clock need?

[Pair formation](KIT_KIN.md) · [Overview](README.md) · [Lean](KitSeed.lean) · [Exact checks](kit_seed.py) · [Sample paths](kit_seed_paths.cpp)

Put two producers capable of shared counting among 79,998 private producers. Keep their numbers, output rules and resources fixed. Change only who is paired with whom.

| Starting arrangement | Probability of reaching 4,000 shared pairs |
|---|---:|
| Founders paired with one another | at least 14.11% |
| Each founder paired with a private producer | at most 0.000454% |

**Starting together improves the probability by a factor greater than 31,000.** These are conservative finite bounds with 90% retention of joint output. The advantage grows at least linearly with population size at fixed founder count. An exact small comparison with 21 pair slots gives 45.55% versus 0.115% for reaching three shared pairs.

The shared producers need both a partner and descendants that can maintain the relationship. The first problem favours mixing and the second favours staying together. In the large-population limit with initially isolated founders on the square-root scale, the best retention for establishing a shared count is about **73.67%**. If the founders already arrive as a pair, perfect retention is best in that limit.

## The finite model

There are $N$ pair slots. One event replaces a uniformly chosen slot by a new pair drawn independently from the current population's output. No simultaneous generation or common beat is required. We do assume sequential events, uniform turnover and access to a common mixing pool.

Assume the [net output table](KIT_KIN.md#how-output-chooses-partners). J delivers only through the joint outlet. P can deliver privately. In a JJ encounter the two signed delivery counts change together, and can retreat. The mixed and PP encounters allow slips. A shared pair is one JJ slot. No particular phase, frequency or alignment enters the selection rule.

Let $j,m$ count JJ and mixed slots, $x=j/N$, $s=m/N$, $z=1-x-s$. As in [the deterministic pairing calculation](KIT_KIN.md), $k$ is the probability that joint output keeps the two parental types together. Pool the rest. The mean output per end and unpaired masses, in the same units as that calculation, are

$$
Z=140+84x+27.5s,\quad u=(1-k)(224x+55s),\quad v=(112.5-55k)s+140z.
$$

The probabilities $a,b,d$ of new JJ, mixed and PP slots satisfy

$$
Z(a,b,d)=(224kx,110ks,0)+(u^2,2uv,v^2)/(u+v).
$$

Omit the last term if the pool is empty. This is sampling with replacement from expected fluxes. Even one isolated producer can supply both parents through its descendant mass. Sibling exclusion, local dispersal and noisy individual fluxes would give different models. Fresh stocks, a possible joint reaction and faithful inheritance are inputs. Only the underlying tagged packet moves have reciprocal weights. Copying and replacement already choose an arrow.

Define establishment as **ever** reaching $j\ge\lceil N/10\rceil$. This is a common macroscopic target across retention levels. It says nothing about permanent fixation, matching the phases of different pairs or the time to reach the threshold.

## Two bounds at finite population size

**Isolated founders.** Until the first JJ appears, $x=0$. Then $2a+b=110s/Z$ and

$$
a=\frac{(55(1-k)s)^2}{(140+27.5s)(140+(27.5-110k)s)}
\le R s^2,\qquad R=\frac{121}{322}(1-k)^2,\qquad b\le(11/14)s.
$$

The lower bound on the second denominator factor is $57.5$. Mixed slots gain one with probability $b(1-s)$ and lose one with probability $s(1-b)$. Writing $G(m)=m^2+25m/3$ gives

$$
\mathbb E[\Delta G\mid j=0,m]\le -(3/7)m^2/N.
$$

This calculation includes the first successful step. Setting the potential to zero after that hit can only lower it. Consequently the cumulative probability of a first hit plus the expected residual potential $(7R/3N)G$ never increases. Taking the increasing limit of the finite-horizon probabilities gives

$$
\Pr(\text{ever form JJ}\mid 0,m)\le \frac{7R}{3N}(m^2+25m/3).
$$

At $N=40000$, $k=9/10$, $m=2$ the bound is $3751/828000000$. This also bounds establishment, which requires a first pair.

**Intact pair.** At $k=9/10$ and $0<x<1/10$, $Z\le173.15$, so $a\ge201.6x/173.15$. The down probability $x(1-a)$ is at most $r=3463/4032$ times the up probability $a(1-x)$. Thus $r^j$ has nonpositive conditional drift. Stop when $j$ hits zero or the target. At each intermediate state there is a positive probability of repeated upward steps reaching the target. Finiteness gives absorption almost surely. From $j=1$ the probability of hitting zero first is at most $r$. Ignoring any subsequent rescue gives the lower bound $1-r=569/4032$ on establishment. Both comparisons include self-loops.

## A square-root law

Fix $k\in[0,1]$. Take $j_0=J$ fixed and $m_0/\sqrt N\to c\ge0$. Define

$$
\lambda=8k/5,\qquad p=\begin{cases}0&\lambda\le1,\\1-1/\lambda&\lambda>1,\end{cases}
\qquad L=\frac{121}{336}(1-k)^2c^2.
$$

The limiting probability of establishment is

$$
\boxed{1-(1-p)^J\exp(-pL)}.
$$

With no intact founders the limiting probability of *ever forming* a JJ pair is $1-\exp(-L)$. For instance, at $k=5/8$ and $c=10$ the latter is about 99.37%, while establishment tends to zero. The deterministic pairing result takes the infinite population limit with a positive starting fraction. Here the initial fraction vanishes.

### Derivation of the limit

**Early events.** Use $t$ only to index $\lfloor Nt\rfloor$ replacements. On fixed intervals the scaled mixed count $m/\sqrt N$ approaches $w(t)=ce^{-\beta t}$ with $\beta=3/14$. The integer number of JJ pairs approaches a process with upward and downward rates

$$
\lambda j+\alpha w(t)^2,\qquad j,\qquad
\alpha=(55/140)^2(1-k)^2.
$$

Here is a justification of the finite-window approximation. Stop first at $j\ge K$ or $m/\sqrt N\ge B$ with $B>c+1$. On that rectangle $Na=\lambda j+\alpha(m/\sqrt N)^2+O(N^{-1/2})$ and $Nb=(11/14)m+O(1)$ uniformly. Hence the mixed drift per unit of rescaled event count is $-\beta m/\sqrt N+O(N^{-1/2})$. Its centered increments have summed variance $O(N^{-1/2})$ on bounded windows because a change has probability $O(N^{-1/2})$ per event. The maximal martingale inequality and the discrete Gronwall bound give uniform convergence up to stopping, excluding the upper mixed exit with probability tending to one.

The JJ up and down probabilities are $a(1-x)$ and $x(1-a)$. Multiplying by $N$ gives the stated rates up to a uniformly vanishing error in probability before stopping. On the bounded rectangle one can couple the count to the chain with these deterministic time-dependent rates divided by $N$ at each step. The sum of conditional mismatch probabilities tends to zero in expectation by boundedness. The latter chain couples to the continuous birth and death process on this mesh with error $O(1/N)$ over a fixed interval, since rates are bounded and Lipschitz in time and two jumps in one mesh cell have probability $O(N^{-2})$. The limiting count is nonexplosive, being bounded above by a pure birth process with linear rate plus bounded immigration. Letting $K$ grow removes the count cutoff.

The limit starts with $J$ lineages and independently gains a Poisson number of immigrants of mean $\int_0^\infty\alpha w(t)^2\,dt=L$. Each lineage has per-pair birth rate $\lambda$ and death rate one. Its probability of surviving forever is $p$, by the two-boundary hitting probabilities of its embedded biased random walk as the upper boundary grows. Branching independence and the Poisson generating function give the displayed expression for survival. The finite number of arrivals implies extinction in finite time on failure and divergence on survival.

**Upper bound over all future events.** Up to any fixed $T$ the maximum count stays tight, so an early macroscopic hit has vanishing probability. At $T$ a surviving JJ count contributes at most the probability that the limiting count is positive. With zero JJ, use the isolated-founder bound capped at one. Since $m/\sqrt N\to w(T)$, the additional limiting probability is at most $(7R/3)w(T)^2$. Send $T$ to infinity. The same argument stopped at the very first pair proves the first-formation formula when $J=0$.

**Lower bound.** Only $\lambda>1$ requires work. Fix a small $\epsilon>0$ with $140+84\epsilon<224k$ and $\epsilon<0.1$. Below individual J share $x+s/2=\epsilon$ the down/up ratio is at most $r_\epsilon=(140+84\epsilon)/(224k)<1$. From $j\ge K$ the same stopped exponential as before bounds the chance of losing all pairs before that share is reached by $r_\epsilon^K$. This bound allows the mixed population to change freely. If the share is already at least $\epsilon$, skip this step.

From any state of individual J share at least $\epsilon$, the probability of hitting 10% JJ tends uniformly to one. The next paragraph proves this claim. Applying it at a fixed rescaled time $T$ when $j\ge K$, or at the subsequent share crossing, gives a lower limit of at least $(1-r_\epsilon^K)\Pr(j_{\rm limit}(T)\ge K)$. Send $T$ and then $K$ to infinity.

### Growth from positive share

The deterministic drift of the slot fractions is $\dot x=a-x$, $\dot s=b-s$, $\dot z=d-z$. For $k<1$ the denominator $u+v$ is bounded away from zero on the simplex. On any fixed time interval the random fractions follow this drift uniformly in initial state in probability. Indeed each centered jump is bounded by $2/N$ per coordinate, so total variance is $O(1/N)$ and the drift is Lipschitz. Apply the same maximal inequality and Gronwall estimate as before.

For $5/8<k<1$, every positive-share trajectory reaches **strictly above** 10% JJ. The pure J state already qualifies. Every mixture immediately enters the interior since $u,v>0$. Use the [pair ratios](KIT_KIN.md) $q=2x/s$, $h=2z/s$ and write

$$
X=224q+110,\quad V=225+140h,\quad U=(1-k)X,\quad D=V-110k,\quad Y=110k+UD/(U+D).
$$

Rescale the drift by the positive bounded factor $Z$. The equations become

$$
\dot q=X-(1+q)Y,\qquad \dot h=V-(1+h)Y.
$$

They preserve the order of increasing $q$ and decreasing $h$, since the off-diagonal derivatives are nonpositive. Equivalently change the sign of $h$ and apply coordinatewise comparison. The ratio vector field grows at most linearly on each trajectory from above in each nonnegative coordinate, and points inward on the axes.

Since $Y<110+224(1-k)q$, scalar logistic comparison pushes $q$ above any fixed positive $q_0<(224k-110)/(224(1-k))$. Choose $q_0$ with $110+224(1-k)q_0>140$. At $(q_0,H)$ for sufficiently large $H$, the first derivative is positive and the second negative. This gives an increasing lower trajectory in the indicated order, below the actual one after a finite time. An upper trajectory starts at sufficiently large $q$ and $h=0$ where $Y$ approaches 225 from below and both signs reverse. Order preservation applied to small time translations makes these comparisons monotone. Both limits are finite interior equilibria. The vector field points strictly inward at either finite axis, and the [unique root calculation](KIT_KIN.md) applies without change.

At $w=160$ the left side minus right side of the equilibrium equation is strictly negative for $k\ge5/8$, and it is positive at 224 for $k<1$. Thus $w>160$, $q>50/64$ and $h<65/20$. The limiting JJ share $q/(q+2+h)$ exceeds $25/193>1/10$. By continuous dependence, each starting state of individual share at least $\epsilon$ has an open neighbourhood that beats the target by a positive margin at some finite time. A finite subcover supplies a common time bound and a common margin, which completes the random-process argument.

At $k=1$ no pairing occurs from isolated founders. For intact founders the JJ birth probability is $224x/Z$. Below 10% the down/up ratio is uniformly below one. The same exponential bound takes the count from $K$ directly to the target with probability tending to one as $K$ grows.

### Which retention is best for founders?

For $J=0$ and $c>0$, maximize $(1-k)^2(1-5/(8k))$ above $5/8$. Its unique maximum occurs at

$$
k_*=(5+\sqrt{345})/32\simeq0.736693.
$$

The [Lean comparison](KitSeed.lean) factors the difference to every other positive $k\le1$ using $16k_*^2=5k_*+5$. For one intact pair and no mixed founders the objective is instead $p$, increasing up to $3/8$ at perfect retention. Neither calculation shows that heritable changes in $k$ invade. Retention is a property of the environment here.

## Verification

In this directory run `python3 -B kit_seed.py` alongside `kit_kin.py`. Exact rational solution of the finite hitting equations covers 200 isolated starts across four population sizes and five retention levels. The larger numerical recurrence computes only first formation. At $k=0.75,c=10$ the first-formation probabilities at 400, 10,000 and 250,000 slots were 0.85775, 0.88473 and 0.89257, approaching the prediction 0.89468.

For an independent sample of actual establishment, run `c++ -std=c++17 -O2 kit_seed_paths.cpp -o /tmp/kit_seed_paths && /tmp/kit_seed_paths`. This samples the six possible changes directly, omitting replacements that preserve both counts. At 40,000 slots, 1,000 paths per row gave the following results.

| Retention | Initial JJ | Initial mixed | Ever JJ | Reached 10% | Large-$N$ prediction for 10% |
|---|---:|---:|---:|---:|---:|
| 75% | 0 | 2,000 | 873 | 295 | 31.28% |
| 90% | 0 | 2,000 | 307 | 102 | 10.42% |
| 75% | 1 | 0 | 1,000 | 176 | 16.67% |
| 75% | 0 | 2 | 0 | 0 | tends to zero |

The Monte Carlo rows illustrate sampling variability. The finite bounds at the top are derived analytically at 90% retention and require no simulation.

With Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run `lake env lean -DwarningAsError=true /path/to/KitSeed.lean`. Lean checks the scalar drift inequalities, accumulation and absorption comparisons given their premises, the finite numerical gap, the cubic sign and retention optimum. The stochastic model, translation to expectations, absorption, branching and deterministic limits, and order comparison are written arguments. The limit formula and any physical application remain outside the formal proof.
