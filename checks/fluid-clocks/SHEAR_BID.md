# Can useful work select the feedback that corrects a clock?

[Lean bounds](ShearBid.lean) · [Transport and population checks](shear_bid.py) · [Terminal sensor](SHEAR_TRIM.md) · [Finite contest](SHEAR_SEED.md)

Two founders share a load. Each can pay to change the duration of the next circuit in response to a spatial signal in the remaining velocity. Both get the same improvement in work. The one with the stronger response pays more. Start with neither responding. Changes of either sign are equally likely.

**A weak response in the corrective direction can spread from zero.** Neither an integer target nor a reward for synchrony appears in the contest. The first stroke counts, and the second has to pay for the intervention. With equally likely early and late starts, even the best fixed correction made without the signal cannot improve the leading mean return.

A second result limits the first. At fixed selection strength, long-run concentration in a useful range requires founder count to grow faster than the **square of the period** in this model. Holding the population fixed eventually gives neutral drift. The threshold comes from the size of the work advantage compared with reproductive randomness.

| Nominal turns | 120 founders | 30 times the nominal turns in founders |
|---:|---:|---:|
| 16 | 95.43% | 100.00% rounded |
| 32 | 68.75% | 99.59% |
| 64 | 38.75% | 95.81% |
| 128 | 24.46% | 85.12% |

Entries are stationary probabilities of a resident gain strictly between 0.2 and 1.2, computed from numerical solutions of the transport equation. The neutral baseline is $4/21=19.05\%$. Neither population schedule keeps up asymptotically. The large selection coefficient and the other choices behind these particular numbers are given below.

## The resource contest

Use [the periodic transport load](SHEAR_TRIM.md) with fixed contrast $0<\gamma<1$. Every competitor receives two unit-energy profiles. Each stroke starts uniform, completes its circuit and earns the fraction $Y$ transferred to drag. All competitors pay the same preparation costs. The resource is work per two supplied profiles. A race on power per unit time would be a different contest.

For analysis let the first duration be $L=n+x$, where $n$ is a large integer, $|x|\le1/4$, and the offsets have a fixed symmetric law with $\mu=\mathbb E\sin^2(2\pi x)>0$. Take diffusivity $\delta\asymp n^{-4}$. The class of long circuits and the initial quarter-turn basin are supplied. The mechanism receives neither $n$ nor $x$.

Each founder carries a signed response coefficient $G_i$. The same terminal cosine projection $m$ of the first profile drives both. The two commands are averaged mechanically. Founder $i$ earns

$$L'=L\left(1+\tfrac{G_1+G_2}{2}m\right),\qquad
\pi_i=Y(L)+Y(L')-\beta(G_i m)^2.$$

Here $\beta>0$ converts squared fractional actuation to work units, as for a dissipative actuator driven by a signal over fixed duration. This is a specified constitutive cost. The model does not derive the actuator, its gain range or the provision of the measurement channel. A fixed cost for enabling it changes the conclusion.

Define $u=\gamma/(2\mathrm e)$, $g_i=uG_i$, $g=(g_1+g_2)/2$, $\theta=2\pi x$. In these units the terminal estimate gives

$$L'=L-g\frac{\sin\theta}{2\pi}+O(n^{-2})$$

uniformly over $|g_i|\le2$. This change of units expresses response in turns. No lineage is assigned the calibrated gain one.

### From velocity to a selection coefficient

Put $E=\exp(-2)$. For bounded $y$ the same [transport estimates](SHEAR_TRIM.md#how-close-is-the-corrected-work-to-ideal) give

$$Y(n+y)=1-E-\frac{E\gamma^2}{2\pi^2 n^2}(1-\cos(2\pi y))+O(n^{-3}).$$

Indeed the inviscid terminal profile is $\exp(-1-b)$ with $b$ a mean-zero harmonic of amplitude $\gamma|\sin(\pi y)|/(\pi(n+y))$. Expanding its mean square gives $E(1+2\langle b^2\rangle)+O(n^{-3})$. Positive diffusion changes the profile by $O(\delta)$ and the work lost to viscosity is $O(\delta/n)$. The bound is uniform, including at an integer.

Subtract the common no-response work $2\mathbb E Y(L)$. Divide by the positive scale

$$B_n=\frac{E\gamma^2\mu}{2\pi^2 n^2},\qquad c=\frac{\beta}{8u^2}.$$

In these units the exact expected surplus is $W_n(g)-c_n g_i^2$, where $W_n(g)=\mathbb E[Y(L')-Y(L)]/B_n$ and $c_n=\beta\mathbb E[m^2]/(u^2 B_n)$. Thus $c_n=c+O(1/n)$ and uniformly

$$W_n(g)=W(g)+O(1/n),\qquad
 W(g)=\frac{\mathbb E[\cos(\theta-g\sin\theta)-\cos\theta]}{\mu}.$$

The change of units is for comparison only. Reproduction uses the original physical surplus, including $B_n$. Dropping that factor would hide the population threshold.

For any nonzero offset distribution as above, $W'(0)=1$ and $|W''|\le1$ by differentiation of the bounded integrand. Therefore $W(g)\ge g-g^2/2$. The benefit starts linearly while the cost starts quadratically. A blind additive change $-b/(2\pi)$ in duration, independent of the offset, has leading return proportional to $\mathbb E[\cos\theta]\cdot(\cos b-1)\le0$ after averaging over signs. This control assumes no access to timing information correlated with $x$.

## Can response invade despite the private cost?

Use $M\ge12$ founders, $1/4\le c\le3/10$ and a fixed grid of gains from $-2$ to $2$ in steps $1/K$, with $K$ a positive multiple of five. Pair each founder with a uniformly random distinct partner and score by expected work. At birth choose a parent with weight $\exp(\lambda\mathbb E\pi_i)$, $\lambda>0$, and replace a uniform founder. As in [the finite contest](SHEAR_SEED.md), let one adjacent mutant fix or die out before the next proposal. Outward proposals at endpoints hold. Ordinary births copy exactly.

For neighbouring gains $a<b\le2/5$, set $p=(M-2)/(M-1)$. At the first and last mutant counts, the mutant advantage divided by $B_n(b-a)$ has the limiting form

$$p\,w-c(a+b),\qquad w\ge(1-\max(-a,b))/2.$$

Here $w$ is the change in shared return divided by $b-a$, over the first or second half of $[a,b]$. The mean value theorem and $|W'(z)-1|\le|z|$ give the bound. For $a+b\ge0$, $p w\ge(10/11)(3/10)$ and the cost increment is at most $0.24$. For $a+b\le0$, use $w\ge(1+a)/2$, $c\ge1/4$, $b-a\le1/5$ and either $p\ge10/11$ or $p\le1$ according to the sign of $1+a$. In both cases the margin is at least $3/100$.

The score difference is affine in mutant count, so both endpoints control every mixture. At fixed grid and sufficiently large $n$, the exact advantage is at least $B_n/(50K)$, uniformly in $M$. In particular a positive response beats zero across groups even though the nonresponding partner in the same pair always nets more.

Each uphill fixation probability is at least $1/M$ by the birth-death formula. The resident weights increase up to $2/5$. For completeness, let $w_j$ now denote the stationary weight at grid index $j$, and $\rho_j$ the uphill fixation probability. Summing the weighted first-step equations from the reflecting left endpoint through $j$ gives the mean time drop $2\sum_{i=-2K}^j w_i/(w_j\rho_j)$. Summing over $0\le j<2K/5$ bounds mean discovery from zero by $M(12K/5)(12K/5+1)$ proposals. This excludes the waiting time for fixation between proposals.

## When selection beats drift

Summing score differences over the $M-1$ mutant counts cancels the mixed pair score. The [fixation odds identity](SHEAR_SEED.md#a-finite-contest-with-no-preferred-sign) gives exact stationary weights

$$w(g)=\exp(s V(g)),\quad s=\lambda B_n,\quad
 V(g)=\frac{M-2}{2}W_n(g)-(M-1)c_n g^2.$$

For $F(g)=W(g)-A g^2/2$, $A=4c(M-1)/(M-2)\in[1,1.32]$, the potential is $(M-2)F(g)/2+O(M/n)$. We compare the interior point $2/5$ to the whole exterior of $(1/5,6/5)$.

* On the left, $F'(g)\ge 1-|g|-Ag\ge9/125$ up to $2/5$. Integrating $W'(g)\ge1-g$ between $1/5$ and $2/5$ gives an increase of at least $7/50$ before the cost.
* On the right, $W'(g)\le11/7-g$ on $[2/5,6/5]$. By symmetry take $0\le\theta\le\pi/2$ and use $\theta\le(\pi/2)\sin\theta$. If $\theta-g\sin\theta$ is negative its sine is nonpositive. Otherwise bound the sine by its argument. Multiply by $\sin\theta$ and average. Past $6/5$, the Lipschitz bound on $W'$ keeps $F'$ negative.

Integrating gives a gap in $F$ of at least $1/50$ on both sides. Hence for all sufficiently large $n$ the exact gap in $V$ is at least $M/200$. Write $R=sM$. The chance of a resident outside the open interval in stationarity is at most

$$\boxed{(4K+1)\exp(-R/200),\qquad R=\lambda M B_n.}$$

This sufficient bound is conservative. Since $V/M$ is uniformly bounded, bounded $R$ leaves a positive lower bound on the exterior probability at fixed $K$. For $R\to0$ all sites become equally likely. Thus concentration in this interval occurs exactly when $R\to\infty$. For fixed contrast, offset law and selection strength this means $M/n^2\to\infty$. If $n\asymp\mathrm{Re}^{1/4}$, the crossover population scale in this particular contest is $\mathrm{Re}^{1/2}$. No matrix complexity exponent enters the proof.

**Persistence after discovery.** For the first hit $L_{\rm exit}$ of either boundary starting at $2/5$, one can remove the waiting time associated with neutral fixation from the comparison. Each normalised score difference is bounded in absolute value by 10 for large $n$ since $|W'(g)|\le3$ and neighbouring gains differ by at most 0.2. Thus the fixation formula bounds any adjacent fixation probability by

$$\frac{1-e^{-10s}}{1-e^{-10Ms}}\le\frac{1+10R}{M}.$$

At a given step, the probability of crossing a particular boundary edge from inside is at most the boundary-to-start weight ratio times the reverse one-step probability. This follows by detailed balance first for the preceding path, then for the last edge. Each reverse proposal has probability one half before fixation. Summing both edges over $t$ attempts gives

$$\Pr(L_{\rm exit}\le t)\le t\,e^{-R/200}(1+10R)/M.$$

Summing survival probabilities yields mean residence at least $M e^{R/200}/[2(1+10R)]$. The ratio to the discovery upper bound diverges with $R$. Every finite chain can still lose its convention.

## What the selected response does

For a uniform resident in the closed interval $[1/5,6/5]$, the leading normalised surplus on the two strokes is at least $g-(1/2+c)g^2\ge6/125$. All proposed response gains between such partners also correct timing. Individual net profit in arbitrary mixed pairs does not follow from this homogeneous bound.

To reuse the same response, reset the profile and keep feeding back the terminal measurement. For $|x|\le1/4$, the ratio $\sin(2\pi x)/(2\pi x)$ is in $[3/5,1]$, taking value one at zero. Thus the ideal error contracts by a factor at most $22/25$ at each step throughout the selected interval. With any additional bounded error per step, its accumulated contribution is at most $25/3$ times the bound, as long as the band is retained. For total step error $O(n^{-3/2})$ it stays inside for large $n$ and reaches that accuracy in $O(\log n)$ strokes. A raw sensor error of order $n^{-5/2}$ suffices at fixed gain. The selected gains need not give the cubic correction of an exactly calibrated controller.

There is also a work check for repeated use by identical founders. Write $D(\theta)=1-\cos\theta$. Taylor's inequality gives
$D(\theta)-D(\theta-g\sin\theta)\ge(g-g^2/2)\sin^2\theta$.
Subtracting the leading actuation cost $cg^2\sin^2\theta$ leaves at least $(6/125)\sin^2\theta$ **relative to the preceding stroke**, in units $B_n/\mu$. Relative to repeatedly using the original setting, the first improvement is retained to leading order. Indeed $D\le\sin^2\theta$ within the band and $g-g^2/2\ge0.18$, so after the first step $D_j\le0.82D_0+O(n^{-3/2})$ uniformly for all $j\ge1$ by geometric summation. Thus the leading positive gain persists even charging for each actuation. This checks deployment of a homogeneous response. The population calculation uses two strokes per encounter.

**Where it fails.** A fixed positive fee for each enabled founder, independent of the signal, eventually exceeds the entire $O(n^{-2})$ benefit of the first step. Against zero, an activation fee above $B_n[pW_n(1/(2K))-c_n/K^2]$ reverses the initial advantage. Mutation can still produce an unfavourable step. If the two founders are the whole population, their shared benefit cancels from fixation odds. If the offsets are always zero, the normalising $\mu$ vanishes.

The analysis selects the sign and strength of an available feedback channel. It assumes that the channel and its wiring exist, the group can pool commands, and fresh profiles and symmetric disturbances are available. It does not explain construction of the channel, competition for time per stroke, reliable copying at high mutation rates, spontaneous formation of a common frequency, or the origin of physical time.

## Checks

Run `python3 -B shear_bid.py` and use the [pinned Lean environment](README.md#reproduce-the-results). The 21 Lean results check scalar identities and inequalities, including the blind control, slope, mixed invasion, potential margins, contraction and reverse flux bounds. The transport expansion, population limit and stochastic arguments are written proofs.

The script uses $K=5$, $\gamma=0.5$, $\beta=0.018$, $\lambda=50000$, $\delta=n^{-4}$ and four equally weighted offsets $\pm1/8,\pm1/4$. It computes 41 pair gains with a moving-frame Fourier solver, compares integrated load to the energy balance, and computes both fixation directions by summing over all mutant counts. The stationary mode at 120 founders was 0.6 at every tested size. At 32 turns, increasing the truncation from four modes per side to six and steps per turn from 32 to 64 changed normalised scores by less than $1.8\times10^{-6}$. The table gives numerical estimates, without certified discretisation errors. The code also tests zero selection and an activation charge of $0.12 B_n$.
