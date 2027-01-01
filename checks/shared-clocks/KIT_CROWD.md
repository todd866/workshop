# Can a shared clock keep ticking when the whole population reverses?

[Lean](KitCrowd.lean) · [Exact checks](kit_crowd.py) · [Source of the two conventions](KIT_ECHO.md) · [Fixed layouts](KIT_CURRENT.md)

Start a ring with **any mixture** of two inherited timing conventions. Neighbours compete to fill vacancies with work earned from the local oscillators. Errors continue while the population sorts itself out. Both conventions power transport. They move one carrier in opposite directions.

Each edge counts a crossing one way as $+1$ and the other as $-1$. At either $+2$ or $-2$, record one tick and start again at zero. Immediate backtracking cancels. This three-state counter needs no knowledge of which convention has won, the number of sites or the error rate.

**The sign of circulation can reverse repeatedly while all the local clocks agree to leading order.** This concerns accumulated records on a long time scale. Sites need not tick simultaneously.

## Three quantitative statements

Let $n\ge6$ be the ring size and $\mu>0$ the rate of independent sign flips per site in units of the local copying rate. Write $P$ for the stationary probability of a mixed population.

1. **Size and fidelity.** With $x=\mu(n^2-1)$,
   $$
   \frac{x}{5+4x}\le P\le\min\{1,\tfrac9{10}\mu n(n-1)\}.
   $$
   Consensus occupies an asymptotically full fraction of time exactly when $\mu n^2\to0$. There is no asserted transition at a particular constant.
2. **Direction changes.** In that regime with $n\to\infty$, measure time in units of $1/\mu$. The most recent unanimous sign approaches a symmetric two-state Markov chain with flip rate $5/9$, conditional on its starting sign. A sign-symmetric start picks each side with equal probability. Unbiased neighbour copying instead gives rate one. Competition lengthens mean intervals between reversals by a factor tending to $9/5$.
3. **A common record.** If $R_i(s)$ counts ticks on edge $i$, for any fixed $T>0$,
   $$
   \boxed{\mathbb E\max_i\sup_{0\le t\le T}
     |2n\mu R_i(t/\mu)-t|\ \longrightarrow 0.}
   $$
   Turning off the extra powered attempts gives zero in place of $t$. The same register on a freely wandering carrier has long-run rate $1/[n(n+1)]$ per edge.

There is no requirement to wait until one invasion finishes before another error arrives. For instance $\mu=n^{-5/2}$ allows $\sqrt n$ errors in expectation in a window of length $n^2$. Observation for $1/\mu$ units includes $n$ errors on average.

## Local rules and assumptions

Use the two echo rules $+$ (81) and $-$ (145). The [two-contact rotations](KIT_ECHO.md#a-packet-whose-energy-returns) expose three usable units on a compatible link and none on an incompatible one. A site keeps four units at home and receives three for each of its $m_i$ like neighbours. Its doubled work is $B_i=8+6m_i$. At a vacancy at $i$, the left contender wins with probability

$$
 \frac12+\frac{B_{i-1}-B_{i+1}}{72}
 =\frac12+\frac{m_{i-1}-m_{i+1}}{12}.
$$

Otherwise the right contender wins. The vacancy copies the winner's sign. This is the earlier independent work-ticket lottery with fair ties. No term in it reads the carrier, tick times or global agreement. Use an effective local rate model with the types fixed for each work trial, fresh packet supplies and negligible trial duration. Copy attempts occur at unit rate per site, additional spontaneous flips at rate $\mu$ per site.

Give each bond a separate funded transport channel with the same port orientations. Use the [unloaded motor](KIT_CURRENT.md#where-the-common-count-comes-from) with one carrier. Passive attempts in either direction have rate one. A matching $++$ bond adds a right attempt at rate one and a matching $--$ bond adds a left attempt at rate one. Impossible attempts do nothing. Power for transport is additional to the competition budget. A jump leaves the signs alone. All opportunities are independent Poisson processes. Equivalently draw local copy, passive left, passive right and motor proposals with weight one each and flip proposals with weight $\mu$ at every site. Exponential spacings at total rate $n(4+\mu)$ give the analysis time. No device sees the proposal sequence as a common tick.

The population is equipped with a ring, two possible conventions, oriented ports, a carrier, counting hardware, copying, prepared fuel and a stochastic order of opportunities. Time is a parameter. Packet rotations and the powered swap have inverses with their full outputs retained. Copying, fuel renewal and tick storage have **not** been made thermodynamically reversible. The sign of each completed pair plus the signed input suffices to reconstruct the old balance from the new one. The three-state balance excludes the tick record. This test holds the echo frames fixed and does not prove selection of the oscillator equipment or selection for retaining diverse internal frequencies.

## Why the population sorts itself out

Write $w_i=1$ on a mismatch across bond $(i,i+1)$, zero otherwise. Let $W=\sum_i w_i$ be the number of walls, $A=\sum_i w_{i-1}w_i$ the number of isolated sites and $L_c,L$ the copying and full generators on signs. The generator sums each possible change times its rate.

Take four successive wall bits $a,b,c,d$ with $b,c$ incident to the site. Its copying flip rate $r$ obeys

| $bc$ | $12r$ |
|---|---:|
| 00 | 0 |
| 10 | $5-a+d$ |
| 01 | $5+a-d$ |
| 11 | 12 |

A flip changes $W$ by $2-2b-2c$ and $A$ by $1+a-b-c+d-2ab-2cd$. Hence $LW=-2A+2\mu(n-2W)$ and $LA=L_c A+\mu(n-4A)$.

Compare with neutral voter copying at flip rate $r^0=5(b+c)/12$. Put $U=\sum_i|r_i-r^0_i|$. The key local inequality is

$$
 6|12r-5(b+c)|\le 12r\,\Delta A +24bc+12(ab+cd).
$$

Summing gives $U\le L_c A/6+2A/3$. At stationarity $\mathbb E A=\mu(n-2\mathbb EW)$ and $\mathbb E L_c A=-\mu(n-4\mathbb E A)$. Using $A\le W$ gives **$\mathbb E U\le\mu n/2$**.

For $d=0,\ldots,n$ let $D_d$ count sites differing from the site $d$ places ahead. Thus $D_0=D_n=0$ and $D_1=D_{n-1}=W$. Put $F=\sum_{d=1}^{n-1}f_d D_d$ for nonnegative weights with $f_0=f_n=0$ and $G=\sum f_d$. The neutral moves of the two endpoints contribute $(5/6)(D_{d+1}-2D_d+D_{d-1})$ to the drift of $D_d$, including at separation one. Reindexing gives

$$
 LF=\tfrac56\sum_{d=1}^{n-1}(f_{d+1}-2f_d+f_{d-1})D_d
     +2\mu(nG-2F)+\epsilon,\qquad |\epsilon|\le2GU.
$$

A single flip affects at most two entries per separation.

* For unit interior weights write $D=\sum D_d$. The first term is $-5W/3$. At stationarity $0\le-(5/3)\mathbb E W+3\mu n(n-1)$. Use $2P\le\mathbb E W$ for the upper bound.
* For $f_d=d(n-d)$ the first term is $-5D/3$ and $G=n(n^2-1)/6$. Since $D$ counts ordered unlike pairs it is at most $n^2/2$. Both $D$ and $F$ vanish at consensus. Thus $0\ge-(5/6)n^2P+\mu nG-4\mu nGP$, giving the lower bound.

For a nonstationary start take

$$
 V=D-(n-1)A/3+2(n-1)W/3.
$$

Substitution of the pointwise bound on $U$ in the unit-weight drift gives
$LV\le -5W/3+3\mu n(n-1)$. Before the first consensus $W\ge2$, and $0\le V\le7n^2/6$. Stopping the drift identity at first consensus or a fixed deadline and then increasing the deadline yields

$$
 \mathbb E\tau_{\rm first}\le
 \frac{7n^2/6}{10/3-3\mu n(n-1)}
$$

when the denominator is positive. Thus $\mu\mathbb E\tau_{\rm first}\to0$ in the regime of interest. From a sign-symmetric mixed start the first winner is fair by reflection of all signs.

## How long a direction lasts

Mark each departure from unanimity by whether the next unanimous sign differs. For $\mu>0$ the finite sign chain is irreducible, so returns have finite mean. Every departure from a uniform sign begins with a single opposite site. Write $\tau$ for the ensuing mixed duration and $q$ for reversal probability. Rotation and sign symmetry make the pair of duration and mark identically distributed after every departure, independently of earlier excursions. A mark can depend on its own duration.

The uniform holding times are independent exponentials of rate $n\mu$. Renewal accounting gives
$b=n\mu\mathbb E\tau=P/(1-P)$, also the mean number of further spontaneous flips during an excursion. In particular $b\to0$. A bound of order $b$ on the probability of interrupting an invasion would be insufficient to find $q$, which is only of order $1/n$. A local cancellation supplies the extra factor.

Write $S=\sum_i s_i$ for the sum of signs, $S_1$ for their sum over isolated sites, and $Z=9S+3S_1$. The exact drift is

$$
 L_c Z=-11 S_1.
$$

To check the cancellation, on a five-sign window add $132$ times the centre's signed isolation indicator to $12r\Delta Z$. Call the result $d(a,b,c,d,e)$, now using letters for signs. It is a difference of translates $g(a,b,c,d)-g(b,c,d,e)$. Form $g$ by summing the four such local expressions while shifting the window and filling from the right with $+$ signs until the original four signs disappear. Lean checks the 32 windows and sums over any finite permutation of indices. Thus the differences cancel on a ring.

Correct $Z$ only at unanimity to $\pm(9n-11)$. At two walls the only possible copying step to consensus kills a singleton at rate one. The endpoint correction cancels the entire drift there, including the case without a singleton where both terms are zero. At four or more walls the absolute drift is at most $11A$. During an excursion the expected integrated $A$ over these latter states is at most $b$. Indeed, copying annihilates wall pairs at rate $A$. Every such loss above two walls must be financed by an earlier spontaneous flip adding a pair. This is the balance of $(W/2-1)_+$, which starts and finishes at zero.

One spontaneous flip changes uncorrected $Z$ by at most 27, or 38 including the endpoint correction. From a single minus in a plus population, $Z=9n-21$ initially. Stopping at return therefore gives

$$
 |2(9n-11)q-10|\le(11+38)b.
$$

With further errors disabled this recovers $q=5/(9n-11)$ exactly. With continuing errors it yields $nq\to5/9$ provided $\mu n^2\to0$, even when $\mu n^3$ grows. For neutral copying the analogue uses $S$ directly. Its copying drift is zero and a flip changes $S$ by two, so $|nq_{\rm neutral}-1|\le b_{\rm neutral}$. The same unit-weight estimate with $U=0$ gives $b_{\rm neutral}\to0$.

After deleting mixed intervals, departures form a Poisson process of rate $n\mu$ and successful ones have rate $n\mu q$. In physical time keep the old sign until the next consensus. On a horizon $H=T/\mu$, the expected number of changes is at most $n\mu Hq$, and the expected mixed time $B$ is at most $\mathbb E\tau_{\rm first}+Hb$. For these inequalities, count all excursions starting by $H$, including the last one even if unfinished. Each start precedes its fresh mark and duration. Thus the deleted time multiplied by $\mu$ vanishes in mean. Successive rescaled reversal times have the asserted Poisson limit since their shifts on bounded intervals vanish in probability. In ordinary time the mean interval from one reversal to the next is $(1+b)/(n\mu q)$ by renewal, without assuming independence between mark and duration.

## Why every local register works through reversals

Let $X$ count total signed carrier jumps from zero. A local counter sees $J_i$, the signed jumps at its own edge. On **any subinterval**, conservation of the single carrier gives $|\Delta X-n\Delta J_i|\le n$. Indeed any two edge counts differ in their increments by the change in the enclosed inventory, at most one.

Write $X=\int v\,ds+M$, with $v$ the carrier's instantaneous right minus left rate. Always $|v|\le1$, and at unanimity $v$ equals the chosen sign at every position. The compensated jump martingale $M$ has expected quadratic variation at most $4H$. Take the most recent unanimous sign $\sigma$ and extend it by $+$ until first consensus. Let $h$ count its constant-sign intervals, including the first. Then $\mathbb E h\le2+n\mu Hq$ and $E=\int_0^H |v-\sigma|\,ds\le2B$.

Approximate $M$ by a step function starting at zero and resetting to the actual $M$ each time their distance reaches or exceeds $\ell=\sqrt n$, keeping overshoots. Its error is at most $\ell$. Its total variation $V_M$ satisfies $\mathbb E V_M\le4H/\ell$. Each completed change costs at least $\ell$ in magnitude, so bound its absolute size by its square divided by $\ell$. Stopped martingale increments are orthogonal. Sum their second moments up to a finite number of exits or $H$, then take the limit.

Fix an edge and any prefix ending at $s\le H$. Call a tick wrong if its sign opposes $\sigma$ at completion. Disregard the first tick in each sign interval for this count. Each remaining wrong tick needs two net crossings in the wrong direction since the preceding tick. Thus $\sigma\Delta X\le-n$ there. The intervals are disjoint for this edge. If $w$ is their count, then

$$
 nw\le E+V_M+2\ell w,\qquad nw\le2(E+V_M)\quad(n\ge16).
$$

For each sign interval the difference between $\sigma\Delta X$ and $2n$ times the signed tick count in that direction is at most $3n$, from the inventory and the two endpoint balances. Summing, and restoring the wrong signs at a cost of $4n$ each, gives

$$
 |2nR_i(s)-s|\le9(E+V_M)+8nh.
$$

The right side is common to **all** edges and prefixes. Multiplying by $\mu$ and taking expectations proves the clock limit. It holds through the initial sorting period, any number of ongoing errors, and genuine reversals. At stationarity sign symmetry gives zero expected signed current. The tick record still advances.

### Passive control

With only passive attempts $X=M$. Every completed tick, including the first from zero, requires $|\Delta X|\ge n$ between resets. Thus $nR_i\le V_M+2\ell R_i$ and the scaled maximum tends to zero in mean.

For a second check, after a positive tick lift the walker to the integer line starting at zero, immediately after its crossing. The next tick occurs on first hitting $2n$ or $-(n+1)$. After a negative tick the barriers are reflected. With passive unit jump rates in each direction, the expected exit time at $x$ from $(-a,b)$ is $(x+a)(b-x)/2$ by its boundary values and second difference. At zero this gives $n(n+1)$ for either sign. The common conditional waiting law follows by reflection. A register that simply marked each crossing instead would produce $2/n$ marks per unit time under passive motion, failing to suppress backtracking at the relevant scale.

## Reproduction and limits

Run from this directory with Python 3.10+, Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path.

```sh
python3 -B kit_crowd.py
export LEAN_PATH=".:${LEAN_PATH}"
for m in KitLoad KitRouting KitFreight KitNeighbours KitEcho; do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -j1 -DwarningAsError=true KitCrowd.lean
```

Lean checks 23 results including the work probabilities, local generator inequalities, summed signed drift, scalar probability bounds, the conditional reversal limit, deterministic counting inequalities, the conditional limit of the error and the passive exit equation. The stochastic process, stationary and stopping arguments and their assembly are written mathematics.

The Python check uses actual packet work, all 8,128 sign words of lengths 6 through 12, 16,384 crossing histories on six sites and two return trips. It solves 20 finite hitting-time and reversal systems by exact fractions, reducing by rotations and reflections and testing the equations again on every unreduced mixed word. Sample mixed fractions, rounded from those systems, follow.

| Sites | $\mu=0.1/n^2$ | $\mu=1/n^2$ |
|---:|---:|---:|
| 6 | 0.032329 | 0.253769 |
| 8 | 0.032386 | 0.257356 |
| 10 | 0.032409 | 0.258832 |

Neither a finite check nor the two-sided inequalities identify a limiting probability at fixed nonzero $\mu n^2$. A shared record here depends on a selected convention and the transport it powers. The comparison leaves open whether populations would evolve the two-crossing reader, use its output to pay for reproduction or preserve an extensive private dynamics under selection for this clock.
