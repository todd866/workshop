# Can a failed claim change which clock spreads?

[Shared sites](CLOCK_RAY_RACE.md) · [Mechanical funding](CLOCK_RAY_WRITE.md) · [Lean](RayPatch.lean) · [Exact checks](clock_ray_patch.py) · [Index](README.md)

Two founders compete for three sites. One pays to establish a shared vibration. The other can spend sooner. If a site is taken, the attempt itself can tell the sender to turn elsewhere. No founder sends a separate message.

**The paired founder gains from improving its own response to a blocked claim. It loses ground when both founders improve equally.** Across a population, better feedback fills more sites and can reverse which strategy spreads. The explanation is that pairs already fill all three sites together. Better routing helps groups of independent founders catch up.

## One harvest

Use the arbitrary phases, localized initial modes, fresh energy supply and dimensionless drag $0<\epsilon\le10^{-18}$ of the [writing model](CLOCK_RAY_WRITE.md). Each founder controls two chains with one unit of initial mechanical energy each. An H founder has opposite catch directions. Each end funds its own 0.02 fee, joins at the first permitted unstrained contact, discards pre-contact surplus for accounting purposes and then funds half of each installation. Its children inherit a paired setting. An I founder keeps its ends independent, pays no joining fee, pools receipts from the beginning and installs I children.

Change the previous race to a patch of three fresh sites shared by two founders. Installing I costs 0.16. We assume an extra installation cost for H, giving a total price in $[0.235,0.245]$, for instance 0.24. This premium is a parameter. Each site accepts the first payment only. Children sit out this harvest. The successful counts below measure reproduction in one generation.

| Delay after activation in units of $0.001$ of slow time | First payment | Second | Third |
|---|---:|---:|---:|
| I | 406–407 | 1102–1103 | unavailable |
| H | 504–526 | 1130–1211 | 3167–5380 |

These outward bounds follow from the earlier payment estimates. For each endpoint of the price interval, the script bounds the exponential of minus the delay using alternating Taylor sums at one eighth the argument, raised to the eighth power. Receipts required for each payment increase with price. Three payments remain possible at the high endpoint and four are impossible at the low endpoint.

Start each founder independently anywhere in the first unit of this table. The mixed order is always **I H I H H**. In a pure patch both first payments precede either second payment and likewise for thirds. Ties use a fixed order independent of targets. Exchanging the two founders within a pure round leaves the probabilities below unchanged. There is no common tick. Physical time and the funding dynamics are supplied.

### What an occupied site tells a founder

* At each payment probe a uniformly chosen site this founder has yet to pay for. Choices use fresh independent randomness.
* If occupied, with probability $v$ a response arrives in time to redirect this payment uniformly to a vacant site, if any. Otherwise the payment is spent on the blocked site. Only the final destination counts as paid. The probe itself costs nothing.
* All vacant sites are unpaid by both founders. Stop when full or out of payments. There is no later use of the feedback. Receiving the same information too late to reroute has the blind outcome.

This gives a precise role to the signal. A rival's occupation changes the receiver's next expenditure. The channel, random routing and ability to find a free site on success are assumptions. We have not derived them from the springs.

## Who benefits?

Any patch containing H fills all three sites because its three destinations must be distinct. In a mixed patch I wins first. H's first payment hits that occupied site and stays there with probability $q=(1-v)/3$. In that case I's second payment must succeed. Otherwise there are two occupied sites and I's second payment fails with probability $m=(1-v)/2$. H therefore wins two sites with probability

$$y(v)=(1-q)m=\frac{(2+v)(1-v)}6,$$

and one otherwise. H averages $1+y$ against I's $2-y$. H loses **in expectation** in mixed patches for every common response rate.

Let H and I respond at different rates $h,i$. Then $y(h,i)=(2+h)(1-i)/6$. Raising H's own rate by $\delta$ gains it $\delta(1-i)/6$ expected sites. Raising I's own rate by the same amount gains I $\delta(2+h)/6$. The former gain vanishes when I responds perfectly. When both go from $u$ to $v>u$, H loses $(v-u)(1+u+v)/6$ expected sites. No information is awarded a value in the scoring rule.

In an II patch the first two payments coincide with probability $q$. Then both founders have the same two available choices and a vacancy remains with probability $m$. If the first payments differ, both second attempts must miss to leave a vacancy. Hence the probability of one vacancy is

$$\ell(v)=qm+(1-q)m^2=\frac{(1-v)^2(4+v)}{12}.$$

There can never be two vacancies. These arguments use only which destinations are paid, so the order of the second payments in a pure patch does not matter.

## A within-group loss and a population gain

Let $a,b,c$ count HH, mixed and II patches. Let $Y$ count mixed patches where H wins twice and $Z$ count II vacancies. The starting H share is $x=(2a+b)/(2(a+b+c))$ for a nonempty population. Child counts satisfy

$$H'=3a+b+Y,\qquad I'=3c-Z+2b-Y.$$

The following decomposition holds in **every realization**.

$$H'-x(H'+I')=\underbrace{Y-b/2}_{\text{within mixed patches}}+\underbrace{x Z}_{\text{between patches}}.$$

All patches start with two founders. Only pure I patches can fall short of three children. With $a=c$, H loses across the mixed patches but increases its overall share precisely when $2Y<b<2Y+Z$. In mean counts H wins iff $a\ell>b(1-2y)$. With blind routing this reduces to $a>b$. Random mixing in equal proportions gives patch probabilities $1:2:1$ and fails that test. Assortment matters.

Take $a=c=2b$, $b>0$. The mean H lead per mixed patch is $(v^3-9v+2)/6$. Its unique zero on $[0,1]$ lies between **0.223462 and 0.223463**. Meanwhile mean total output per mixed patch, counting the accompanying four pure patches, is $15-2\ell$ and strictly increases.

| Timely redirection | H share in mixed patches, mean | H fraction of mean population counts | Mean occupied sites per patch |
|---:|---:|---:|---:|
| 0 | 44.44% | 22/43 | 2.8667 |
| 1/2 | 40.28% | 346/711 | 2.9625 |
| 1 | 33.33% | 7/15 | 3 |

A ratio of means need not equal the mean of a random fraction. With independent patch draws, $Y$ and $Z$ are independent binomials with parameters $(b,y)$ and $(2b,\ell)$. Summing their integer masses gives the following probabilities for realized counts.

* With 30 founders ($b=3$) and blind routing, the joint reversal occurs about 31.8% of the time.
* With 3,000 founders ($b=300$) and blind routing, its probability exceeds 99.99998%.
* With the same 3,000 founders at $v=1/2$, the probability H loses overall exceeds $1-2\cdot10^{-12}$.

## Controls and scope

Remove the installation premium. At price 0.16 the H payments now come first in each round, giving H I H I H up to the third H payment. A possible fourth has no destination. With blind routing H now averages two sites against one. The local disadvantage depended on cost and timing. At full redirection in the premium model all patches fill and the between-patch advantage disappears.

The population composition, strategy types and ability to redirect are supplied. This is selection among founding units, each containing two oscillators. It does not explain how assortment originates, whether the strategy persists over many generations, how signalling first evolved, or whether early life required resource exchange. The result isolates how a resource conflict can inform action and change selection without an explicit reward for synchrony.

## Reproduce

From this directory, run `python3 -B clock_ray_patch.py` with Python 3.10 or later and assertions on. Keep [clock_ray_race.py](clock_ray_race.py) and [clock_ray_write.py](clock_ray_write.py) alongside it. The program enumerates routing histories with rational weights. Each attempt contributes at most one power of its response probability. A four-by-three grid determines the mixed polynomial of degrees at most three and two. Five and seven points suffice for the two pure laws. The finite probabilities use exact binomial sums, with decimals for display only.

Run `lake env lean -DwarningAsError=true /absolute/path/to/RayPatch.lean` from a Mathlib project using Lean 4.36.0. The 18 Lean theorems cover the ordering given delay bounds, event-tree algebra, private and common gains, realized count identity, selection conditions, monotonicity, crossing and arithmetic controls. The mechanical estimates, stochastic interpretation and independence argument are written arguments with separate executable checks. Lean does not formalize the oscillator dynamics or probability space here.
