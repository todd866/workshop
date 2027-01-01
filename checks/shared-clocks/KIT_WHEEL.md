# Can competition select a clock that keeps its rate through reversals?

[Lean certificates](KitWheel.lean) · [Exact search](kit_wheel.py) · [Population and motor](KIT_CROWD.md) · Clock in a fluid

A local device can release one unit of stored energy now or risk waiting for a second kick. Two kicks in the same direction yield four units. Opposite kicks cancel. Every nonzero release costs something. The device sees only the signs of its own kicks.

**Maximising useful work forces a common rate of release in this model.** The payoff never compares times or counts across devices. A five-state device attains the optimum in either direction of circulation without being told the direction. Among 333,076 deterministic tables with at most three empty labels and two specified storage states, exactly 54 do so from every starting state. No smaller table in this class does.

The selection path matters. With two founding lineages per group, six successive edits can each spread, although four reduce private output. On the way, an edit makes the rate depend on direction. Further selection restores the same rate in both directions. With three founders the same endpoint still beats the starting rule, yet no single edit out of that start strictly improves its return.

The device produces pulses. Calling them ticks means that cumulative pulse counts agree after rescaling. The schedule of individual pulses can differ. Even the starting rule gives a common rate by releasing on every crossing. This example selects a useful way to count and shows how rate agreement can be lost and regained. It does not explain the first succession of events.

## A resource constraint independent of timing

Use the [ring and carrier](KIT_CROWD.md#local-rules-and-assumptions) with $n$ edges and two competing conventions. Each edge sees the sign $z=\pm1$ of its own carrier crossings. The devices cannot influence transport or read the current convention. Supply a separate three-unit packet per crossing. In units with rotor energy $r^2$, a kick changes momentum from $r$ to $r+z$, with $r\in\{-1,0,1\}$ beforehand. Its energy increment is $1+2rz$. The remainder $3-(1+2rz)$ goes to an unused output, also when cancellation returns energy. This explicitly pays for the kick and precludes harvesting the same work twice.

* From empty, unload the single kick or hold it for exactly one more crossing.
* From held, unload the pair if equal or return to empty without payment if opposite.
* Each nonzero unload produces one pulse and incurs fixed overhead $0<c<1$. Single and double net returns are $a=1-c$ and $d=4-c$. No extra reward attaches to a pulse.

The energy supply, ports, compulsory reset after two kicks, fixed charge and available label memory are assumptions. This is an open energy balance. The kicks are translations at known input. Neither the reset nor the reproduction and memory costs have a reversible microscopic implementation here. The motor has its own supply.

## What a crossing predicts

During a unanimous spell, call the favoured sign $F$ and the other $B$. The carrier jumps forward at rate two and backward at rate one. Fix an edge and freeze the direction. Write $m=2^n$. The next crossing of that edge obeys

$$
p=\Pr(F\mid F)=\frac{m}{2m-1},\qquad
q=\Pr(B\mid B)=\frac{1}{2m-1}.
$$

Indeed, unroll the ring from just behind the edge to the next crossing in either direction. The walk starts at distance 1 or $n$ from the backward exit, with exits at 0 and $n+1$. The forward exit probability from $j$ is $(1-2^{-j})/(1-2^{-(n+1)})$, by the two-step recurrence. The large-ring law has $p=1/2,q=0$. Its stationary proportions are $2/3,1/3$. For three crossings on average there are two forward and one backward. All tables below use that limit. The devices see physical signs 0 and 1, never the labels $F,B$.

For now value a double at $b$, either $d$ for total work or the effective value derived below. Consider any causal choices on the local stream. In a long record of $3\tau$ crossings write $h,l$ for holds placed on $F,B$ respectively, $U$ for single releases on $F$, and $S,D$ for all single and double releases. Dropping end effects and centred sampling errors, the balances are

$$
U=2\tau-\tfrac32 h-l,\qquad S=3\tau-2(h+l),\qquad D=h/2 .
$$

A hold on $F$ uses another $F$ half the time. A hold on $B$ always uses another $F$ in the limiting law. Each hold removes two opportunities for single releases. Consequently, with $R=S+D$,

$$
\begin{aligned}
3L&=(a+2b)\tau-3(aS+bD)=(b-4a)U+(b+2a)l,\\
R-\tau&=U-l .
\end{aligned}
$$

For $b>4a>0$, **the gain shortfall bounds the clock error**,

$$
 (b-4a)|R-\tau|\le 3L.
$$

The optimum requires holding $F$ and unloading $B$ whenever empty, apart from a vanishing fraction of decisions. It gives $(S,D)=(1/3,2/3)$ per three crossings and physical return $3-c$. If $b<4a$, even an informed device prefers immediate release, since the gain over all singles is $(b/2-2a)h-2al$. At equality there is no penalty for missing favourable holds. The work bound then ceases to force this rate.

For a fixed finite ring and a known direction, the long-run excess over $3a$ is $(bp-2a)h+(bq-2a)l$ per three crossings under $(1+p)h+(1-q)l\le 2$. For $b>4a$, let $u=(bp-2a)/(1+p)>0$. Subtracting $(1-q)u$ from the second coefficient gives a strictly negative answer. After multiplication by $1+p$ it is $b(q-p+2pq)-2a(p+q)$, negative for $n\ge6$. The informed optimum is $3a+2u$. This benchmark makes no claim that an uninformed finite reader attains it at fixed $n$.

## How much memory buys the optimum?

A table has $m_e$ empty labels and two held states, one for each sign. There is no other hidden state. Each empty label and input pair can choose a single release into any empty label or store the kick. Each held state and input pair returns to any empty label. Thus there are $(m_e+1)^{2m_e}m_e^4$ labelled tables.

After an $FF$ double the next sign can be either one. An optimal recurrent class must therefore include an empty label that stores exactly the favoured sign. Both directions together require two such labels. With only these two, after a backward single or a cancelled $FB$ pair the next sign must be $F$, forcing the same selective label again. After a double it is forced as well. These transitions trap the reader in that convention even under a new direction, so it fails from some starts. One further label that holds either sign lets the device change its mind.

The exact search forms the graph of pairs (reader state, incoming sign). A bad decision in any closed communicating class has positive limiting frequency from a start in that class. Transient bad decisions have zero limiting frequency. The search compares the complete winning set with the following family.

* Name the three empty labels $o,e_0,e_1$. Label $o$ holds either sign, while $e_j$ holds only $j$.
* An equal pair $jj$ enters $e_j$. A cancellation $j(1-j)$ and a single of sign $1-j$ at $e_j$ each enter $o$ or $e_j$. At least one of these two exits must lead to $o$ for each $j$.

The family has $6\cdot 3^2=54$ labelled tables. The equality of sets is checked by enumeration. There are no winners among 4 and 1,296 tables with one and two empty labels, and 54 among 331,776 with three. This minimum concerns the stated architecture and both directions from arbitrary starts.

Even a single empty label with fresh random choices cannot match the physical optimum in equal mixtures of the two long directions. Let $x,y$ be its hold probabilities on signs 0 and 1. With 0 favoured, $h=x(2-h/2-l)$ and $l=y(1-h/2)$ per three crossings. Thus $h=2x(2-y)/D_x$, $l=y(2-x)/D_x$, $D_x=2+x-xy$. Define $D_y$ by exchange. The excess over $3a$ is

$$
 f_c(x,y)=\frac{3cx(2-y)-2(1-c)y(2-x)}{D_x}.
$$

Average this with $f_c(y,x)$ to obtain $g_c$. Then $g_0\le0$ and

$$
 g_{2/5}=-\frac{6(x-y)^2}{5D_xD_y},\qquad
 \frac32-g_1=\frac{3(2-x)(2-y)(1-xy)}{2D_xD_y}.
$$

Linearity in $c$ on each side of $2/5$ bounds the best return by $\max(3-3c,2-c/2)$. Always releasing or always holding achieves it. Both fall strictly below $3-c$ for $0<c<1$.

## Why an individual can give up private work and spread

Draw $f$ founders independently per group from a large pool. Each supplies an equal fraction of the edge readers, independently of the carrier and inherited sign layout. Take $f$ dividing $n$. Single returns stay private. Divide all double returns equally within the group. Descendants are pooled in proportion to net returns, with faithful inheritance and no effect of reader genotype on transport. Work rates refer to a large ensemble with a sign-symmetric start, so each convention is favoured equally in expectation. A single group need not experience equal durations.

Let $p_0$ be the mutant frequency and $X$ its fraction in a group. For mutant minus resident differences $\Delta S,\Delta D$, the between-group and within-group terms of the Price identity give

$$
\begin{aligned}
\bar w\,\Delta p_0
 &=\operatorname{Var}(X)(a\Delta S+d\Delta D)
   +\mathbb E[X(1-X)]a\Delta S\\
 &=p_0(1-p_0)\big(a\Delta S+(d/f)\Delta D\big).
\end{aligned}
$$

Indeed, conditional on $X$, expected mean group return is affine in $X$ and shared work cancels in the within-group difference. The independent draws give $\operatorname{Var}(X)=p_0(1-p_0)/f$. The effective double price is $b=d/f$. This rescales the evolutionary comparison without changing physical work. The two levels are the group and its lineages. The pre-existing competition between signs proceeds separately.

For $c=4/5$, read a ten-digit table in pairs, one pair per state in order $0,1,2,$ held 0, held 1. Within each pair the incoming signs are 0 then 1. From empty, digit 3 means hold. Other digits give the new empty label. Each row differs from the previous one at exactly one entry. $S,D$ are averaged over the two directions. $R_0,R_1$ count releases separately with each direction favoured. $W_f=aS+(d/f)D$ is a comparison score, not mean group production.

| Table | $S$ | $D$ | $R_0$ | $R_1$ | $W_2$ | $W_3$ |
|---|---:|---:|---:|---:|---:|---:|
| 0000000000 | 3 | 0 | 3 | 3 | 3/5 | 3/5 |
| 3000000000 | 2/3 | 1/3 | 1 | 1 | 2/3 | 22/45 |
| 3300000000 | 0 | 1/2 | 1/2 | 1/2 | 4/5 | 8/15 |
| 3300001000 | 1/4 | 1/2 | 1 | 1/2 | 17/20 | 7/12 |
| 3330001000 | 1/6 | 7/12 | 1 | 1/2 | 29/30 | 59/90 |
| 3330001002 | 5/12 | 7/12 | 1 | 1 | 61/60 | 127/180 |
| 3330031002 | 1/3 | 2/3 | 1 | 1 | 17/15 | 7/9 |

For $b>7a$ all six edits increase the comparison score. Four lower private single output. In particular this holds with two founders at the displayed cost. Under rare successive replacements each can invade and then increase at every interior frequency in the limiting pooled model. Which mutation occurs is not specified.

For $4a<b<7a$, including three founders at the same cost, the endpoint is better than the start while the first edit loses. There are exactly 26 one-entry edits of the starting table. Only the two edits that hold from label 0 can change its long-run return, and they have the same score by symmetry. The remaining 24 are neutral. No strictly improving first edit is available. Drift, simultaneous changes, other cost models and larger architectures need not face this obstacle.

## Why the counts apply during noisy competition

Here are details of the analytical step from a frozen crossing chain to the [noisy ring](KIT_CROWD.md). Let $n\to\infty$, $\mu n^2\to0$, $H=T/\mu$ for fixed $T>0$. Count releases $R_i(s)$ on edge $i$ up to time $s$. For the optimal readers,

$$
\boxed{\displaystyle
\mathbb E\frac1n\sum_{i=1}^n \sup_{0\le t\le T}
  |n\mu R_i(t/\mu)-t|\longrightarrow0.}
$$

This is agreement for a typical edge, uniformly in the time window. It allows an exceptional fraction tending to zero. No bound on the worst edge is claimed. Over a window of order $1/\mu$ the sign can change repeatedly. There is no comparison to an external clock in any decision rule.

1. The [mixed-duration bound](KIT_CROWD.md) gives expected time $o(H)$ outside unanimity from any start. Jump rates are bounded by four, so the expected number of mixed jumps is $o(H)$. There are at most $1+n\mu H$ unanimous spells in expectation. Losing a bounded number of transitions per edge per spell costs $O(n^2)=o(H)$ summed over edges. Count initial held kicks, unfinished pairs and transitions through mixed periods in this error.
2. In each unanimous spell orient displacement by its favoured sign. Its global drift is one and the compensated displacement accumulated over all unanimous periods has variance at most $3H$. Net crossings of two edges within one spell differ by at most one by conservation of the carrier. After division by $n$, the global displacement therefore gives each edge's net count up to one per spell. The maximal inequality for the martingale gives total expected absolute prefix error $O(\sqrt H+n^2)+o(H)$ for $F_i-B_i=s/n$.
3. For an edge, at each unanimous crossing take the conditional law of the next crossing under the frozen sign. The law is $p,q$ above. If the spell ends first, finish that trial with a fresh continuation of the walk under the frozen direction. The joint motor and copying construction permits this coupling because the sign dynamics ignore the carrier and future jump randomness is fresh. Discard the artificial outcome in the counts, losing at most one per spell and edge. The same applies at a terminal prefix. The centred trial outcomes have conditional mean zero given the current crossing and the reader's causal choice. One can reveal the completion at interruption before starting another trial on that edge.
4. For any fixed bounded weights chosen then, the sum over edges of expected maximal centred errors is $O(\sqrt{n(H+n^2)})$ by the martingale maximal inequality and Cauchy–Schwarz, since the expected total number of trials is $O(H+n^2)$. No independence between edges is required. Replacing $p,q$ by $1/2,0$ costs $O(2^{-n}H)$ in expectation. All these errors are $o(H)$. The same argument works with an indicator of either physical direction.
5. Within a spell, $F-B=FF-BB$ up to an endpoint, where $FF,BB$ count consecutive crossings on that edge. Step 4 gives $FF=F/2$, $BB=0$ to the stated precision. Hence $F_i=2s/n$, $B_i=s/n$ to this precision. Weighting the trials by holds gives the three balances with $\tau=s/n$ simultaneously for prefixes, with the sum of expected maximum absolute errors $o(H)$.
6. For any readers with fixed $b>4a>0$ whose total expected score at $H$ is within $o(H)$ of $(a+2b)H/3$, the loss identity forces $\sum_i\mathbb E(U_i(H)+l_i(H))=o(H)$. Both counts are nondecreasing. The record identity gives the displayed convergence for the entire window. This argument uses an expected terminal work comparison to control earlier fluctuations.

For the seven tables, the certificates below give their listed rates times the number of crossings divided by three with the same $o(H)$ aggregate error. Apply the potential identity at each transition and telescope within each spell. Potential jumps at interruptions cost $O(n^2)$ in expectation and the centred successor terms obey step 4. This proves attainability by the final table. For other winning tables the finite chain has only transient bad states. From each such state a path of bounded length reaches a closed class with probability bounded below. Thus expected total bad visits are finite in the ideal chain. Equivalently use the bounded expected remaining bad visits as a potential with one-step drift minus the bad indicator and apply the same prefix argument.

The calculations also work with time measured by total carrier jumps divided by three at this scale. The jump count has drift three in unanimous periods, bounded drift otherwise and variance of its compensated part at most $4H$. This removes timestamps from the comparison. The model still supplies ordered encounters, power, grouping, sign conventions and reproduction.

## What was checked

[KitWheel.lean](KitWheel.lean) checks the kick, loss and count algebra, the implication for exact balances, the founder identity after substituting the two moments, the two strict comparisons, two polynomial bounds for random readers, and finite certificates for the paths and rates. For each direction and table it checks two potentials $V$ on all ten pre-kick states. For each indicator $I$ of a single or double and rate $r$ in units of $1/12$ per three crossings, the two equiprobable successors satisfy

$$
2V(i)-V(j_0)-V(j_1)=72I(i)-2r .
$$

A forced successor is counted twice. Taking expectations and telescoping gives rate $r/36$ per crossing up to a bounded total error. The graph enumeration, general stochastic argument and physical premises are outside Lean.

[kit_wheel.py](kit_wheel.py) uses exact fractions for recurrent-class rates, independently solves for the potentials and compares them with Lean, checks all first edits and finds a six-edit ascent by breadth-first search. It tests 3,920 binomial comparisons and 1,425 finite fixed-direction cases, then exhausts the three table sizes. Run alongside the Lean file with Python 3.10+ and assertions enabled. Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in an existing Lake environment.

```sh
python3 -B kit_wheel.py
lake env lean -j1 -DwarningAsError=true KitWheel.lean
```
