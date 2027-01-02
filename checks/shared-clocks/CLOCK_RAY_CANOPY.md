# Can a collective phase spread without a prepared carrier?

[Quartet](CLOCK_RAY_QUARTET.md) · [Lean](RayCanopy.lean) · [Exact checks](check_ray_canopy.py) · [Index](README.md)

**In this model a population can keep expanding while all information about its founding phase disappears from its frontier.** Three potential neighbours per parent suffice for positive survival probability. Nine are needed for persistent statistical information about the founder. Both thresholds follow from the same energy filter.

## Local resource rule

Use the quartet tag $S=a_1+a_2-a_3-a_4$ modulo four, in quarter turns. Speeds $(1,4,2,3)$ preserve it. The root and all candidate quartets start independently uniform. A retained parent has $b$ fresh neighbours, each with one equal incident energy budget $E>0$. Two paths through the parent and candidate phase shifts feed a balanced combiner. For tag difference $d$ the useful fraction is

$$w(d)=(1+\cos(\pi d/2))/2=(1,1/2,0,1/2)_d.$$

The other port carries the balance. Each candidate has an independent uniform start-up requirement in $(0,E)$ and establishes itself if the useful energy covers it. This supplies the probability $w(d)$ without scoring agreement separately. Trials need no common sampling instant while both tags persist. Depth counts links of descent. Fresh sites, a causal direction, independent thresholds, powered paths and a fixed branching geometry are assumptions.

Each attempt succeeds with probability $1/2$ regardless of the parent. Conditional on success the relative tag has law $(1/2,1/4,0,1/4)$. Conditional on any tag all 64 internal configurations are equiprobable. Even observing any three phases per fresh quartet throughout the frontier conveys no founder information, because each missing phase completes any specified tag uniquely. Full tags can do better.

A second equal pulse on a successful link delivers on average $E\,\mathbb E[w^2]/\mathbb E[w]=3E/4$. A phase shuffled independently after acceptance delivers $E/2$. Per original attempt that gives $E/8$ extra expected useful output. Retaining the relationship pays against this control for extra cost below $E/8$ per attempt. This assumes the start-up draw is paid once and the second pulse is available to both strategies. A fully matched population could receive more. No universal diversity optimum follows.

## The control that removes copying

The [reversible relay](CLOCK_RAY_QUARTET.md) with a uniform carrier phase $e$ sends a parent tag $s$ and an independent uniform candidate tag $t$ to child $s+e$ and spent phase $s+e-t$. This is a bijection for fixed $s$. Its two outputs are independent uniform values. Thus the spent carrier stays uniform even after conditioning on the child's success, provided the old candidate tag stays unobserved. Induction permits sequential reuse on fresh candidates without a reset.

**Removing the relay gives exactly the same tree law.** The useful relationship arises by retaining a subset of existing differences. Any positive extra relay cost loses against this passive alternative with the same load. This mechanism cannot establish selection for copying machinery. Failed attempts and the resource source are outside the retained population. No reversible implementation of their disposal is claimed.

## What survives to depth n?

Use a uniform root. Observe the occupied tree to depth $n$ and only the tags of the surviving frontier. Include extinct trials. Offspring counts are independent binomial $(b,1/2)$, so the extinction probability is the smallest fixed point of $((1+z)/2)^b$ by iteration from zero. Convexity gives positive survival exactly for $b>2$.

For information we use the tree reconstruction framework of [Mossel and Peres](https://arxiv.org/abs/math/0107033). The proof below includes the endpoint for this specific four-state channel. The successful edge carries either sign coordinate of the cyclic representation $(++,+-,--,-+)$ with conditional mean half the parent's sign. A single surviving path therefore loses its correlation as $2^{-n}$.

### Nine or more neighbours

Let $Z_n$ sum the first signs on the frontier divided by $(b/4)^n$. Its conditional mean is the root sign $X$. Its second moment $M_n$ is independent of root tag by symmetry of the square. Given the root, each branch contributes zero on failure and otherwise an independent subtree estimate with conditional second moment averaged over successful children equal to $M_n$. Each contribution before normalisation has mean $X/4$. Thus

$$M_0=1,\qquad M_{n+1}=\frac{b M_n/2+b(b-1)/16}{(b/4)^2}
=\frac{8M_n+b-1}{b}.$$

For $b>8$ induction gives $M_n\le (b-1)/(b-8)$. If $m$ is the posterior mean of $X$ from the frontier and tree, then $1=\mathbb E[mZ_n]$. Cauchy–Schwarz gives $\mathbb E[m^2]\ge(b-8)/(b-1)$. Since $|m|\ge m^2$, optimal sign guessing succeeds with probability at least $1/2+(b-8)/(2(b-1))$, including extinction. At nine this is 56.25%.

### Eight or fewer neighbours, including nonlinear decoders

Write $I_n$ for mutual information in nats between the full root tag and the observation. Let $x,y$ be posterior sign means at the child from its subtree given a successful link. The child prior is uniform. The reversed successful channel is symmetric and removes the product sign. The parent's posterior at signs $(i,j)$ from this one branch is

$$P(i,j)=(1+(ix+jy)/2)/4.$$

Put $f(t)=((1+t)\log(1+t)+(1-t)\log(1-t))/2$, continuously extended at the endpoints. The child's posterior divergence from uniform is at least $f(x)+f(y)$ by entropy subadditivity. The parent's divergence is

$$\tfrac12[f((x+y)/2)+f((x-y)/2)]\le [f(x)+f(y)]/4.$$

Indeed the expansion of $f$ has coefficients $1/[2k(2k-1)]$ on $t^{2k}$ for $k\ge1$, including endpoints by continuity and monotone convergence. For $u=(x+y)/2,v=(x-y)/2$,

$$u^{2k}+v^{2k}\le(u^2+v^2)^k=((x^2+y^2)/2)^k\le(x^{2k}+y^{2k})/2.$$

A failed branch conveys nothing. One branch therefore has information $J\le I_n/8$. Conditional independence given the parent yields $I_{n+1}\le bJ$, sufficient for $b<8$.

At eight the redundancy between branches matters. Let $Y_1,Y_2$ be two branch observations. The gap $bJ-I_{n+1}$ is the divergence of the joint branch law from the product of marginals, at least $I(Y_1;Y_2)$. The one-branch posterior has zero product sign, so its divergence is bounded by its chi-squared divergence, the sum of squared posterior sign means. Choose a parental sign $X$ for which $U_i=\mathbb E[X\mid Y_i]$ satisfies $\mathbb E U_i^2\ge J/2$. The branches are identically distributed. Their conditional independence gives

$$\mathbb E[U_1U_2]=\mathbb E[\mathbb E(U_1\mid S)^2]\ge(\mathbb E[XU_1])^2=(\mathbb E U_1^2)^2\ge J^2/4,$$

where $S$ is the parent tag. Under the product law this expectation is zero. As $|U_1U_2|\le1$, Pinsker's inequality yields $I(Y_1;Y_2)\ge J^4/32$. Consequently $I_{n+1}\le I_n-J^4/32$ at eight. A positive limiting information would force $J\ge I_{n+1}/8$ bounded away from zero, impossible. Hence information vanishes even at eight. Pinsker also implies vanishing advantage for any founder guess.

## Reproduction and scope

~~~sh
python3 -B check_ray_canopy.py
file="$PWD/RayCanopy.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Ten Lean lemmas check finite inverse identities, power inequalities, payoff algebra and the second-moment recursion's algebra and upper barrier. The probabilistic argument, entropy expansion, endpoint proof and physical interpretation are written. Python checks the relay permutation, reverse channel and powers through order 24 on 455 empirical laws, and groups ordered sibling outcomes by histogram through ten ports. It also checks the moment recursion through depth 64. These finite tests do not prove the infinite-depth limit.

The tag is stationary. The model propagates a phase relation and leaves internal phase freedom. It does not generate a ticking clock, create an attractor, or explain how to build the load.
