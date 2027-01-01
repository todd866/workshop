# Can competition select the phase table behind the two nine-fourths?

[Lean checks](ShearRace.lean) · [Reproduction code](shear_race.py) · [R1 shear and address calculation, fixed revision](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/PHASE_ROWS.md)

**Yes, in a competition among R1 receivers.** Charge each receiver for the number of coarse addresses it uses and the mean power it emits on random inputs. No competitor is shown a correct product or paid for phases. With a fixed unit observation window and a saturated sampling budget, every winner implements the same hierarchy of three phase rates, up to permutations and arithmetic variants. Even without that sampling cap or a prescribed spacing, the winning address count has exponent $9/4$ under the shear budget below.

There is a limit to the result. Competition chooses among devices already capable of the R1 cyclic encoding. We impose the target matrix side proportional to inverse viscosity and the cost per coarse address. We have not derived a matrix multiplication operation count, the evolution of the receiver itself, or a mechanism in unforced turbulence.

## A contest that can run without answers

Fix a side $N=m^4$ with integer $m\ge2$. A device chooses a divisor $d$ of $N$ and uses $b=N/d$ coarse positions per index. It has $b^3$ coarse triples and $D=d^3$ fine triples. The contest gives all devices the same independent fair signs in the entries of three real $N$ by $N$ matrices $A,B,C$. The reference quantity for the analysis is $Y=\mathrm{tr}(ABC)$.

At reading $t$, use three unit complex phases $u,v,w$. With coarse indices $I,J,K$ and fine digits $i,j,k$ from zero through $d-1$, form

$$A_t[I,J]=\sum_{i,j} A[Ii,Jj]u^i\overline{v^j}.$$

Use $(v,w)$ for $B_t$ and $(w,u)$ for $C_t$. Output $\widehat Y=\sum_t p_t\mathrm{tr}(A_tB_tC_t)$ with positive real weights of total one. Charge one unit for maintaining each coarse triple, irrespective of how many samples use it. Supply two units of headroom per job and charge the emitted power in units of $N^3$. The nonnegative return per address is

$$\frac{[2-P]_+}{b^3},\qquad P=\frac{\mathbb E|\widehat Y|^2}{N^3},\qquad [s]_+=\max(s,0).$$

This is a specified resource rule. It uses a long-run average before truncation. It prices neither all arithmetic nor the energy of the complete apparatus. For comparison only, multiply the return by $m^9$ so the reference scores one. A device never needs the factor $m^9$.

**Why this works.** Define $F_{t,ijk}=u_t^iv_t^jw_t^k$ and $G=F^*\mathrm{diag}(p)F$. For each coarse triple, expansion gives one monomial for every pair of fine triples, with coefficient the corresponding Gram entry (up to transpose). The row digits of $A,B,C$ give one triple and the column digits in cyclic order give the other. Distinct monomials are orthogonal in expectation because some independent sign occurs exactly once in their product. There are $b^3 D=N^3$ desired diagonal terms, all with coefficient one. Hence

$$P=\frac{\|G\|_F^2}{D}=1+L,\qquad L=\frac{\mathbb E|\widehat Y-Y|^2}{N^3}=\frac{\|G-I\|_F^2}{D}.$$

Zero loss gives the exact trace for every input. Varying $C$ tests every entry of $AB$. The rule never evaluates $Y$. **The unit diagonal is essential.** If a device could turn off its output and keep the same address budget, silence would score twice as well as perfect computation. Correlated input ensembles can also invalidate the orthogonality argument.

## The exponent without a sampling cap

Use the [single-shear source in R1](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/phase-rows.tex). For positive integer wave number $k$, a probe at $y\in[0,1]$ measures phase $kty$ turns, up to a common sign convention. The complete set of fine frequencies lies in $[0,3(d-1)k]$. Exact phase normalisation above a fixed amplitude floor is assumed. A run up to time $T$ must satisfy

$$k^2(T+T^3/3)\le B=(4/3)m^4.$$

Here $B=R\log(1/\delta)/(4\pi^2)$ with fixed amplitude floor $\delta$ and inverse nondimensional viscosity $R$. Thus $N\asymp R$ is supplied. The flow has unbounded background shear. Permit arbitrary positive weights, observation times in $[0,T]$ and any finite number of readings.

A feasible device has $d=m$, $k=m^2$, $T=1$, probes $(1/m^2,1/m,1)$ and $m^3$ equal-weight readings at $t=\ell/m^3$, $0\le\ell<m^3$. Its fine frequencies are the integers from zero through $m^3-1$ exactly once. Its loss is zero. To match its score a competitor needs $d\ge m$ and $L<1$.

Put $K=kT$. We have $K\le2m^2$ because $T^2\le T+T^3/3$. Group the frequencies into $s\le1+18dK$ bins of width $1/(6T)$, using a single bin for $T=0$. For two frequencies in one bin the relative phase differs from zero by at most one sixth of a turn at every reading. Their Gram entry has real part at least $1/2$. If bin sizes are $n_j$, then

$$1+L\ge\frac{\sum_j n_j^2}{4D}\ge\frac{D}{4s}.$$

Consequently $d^3\le4s(1+L)<8(1+18dK)$, so $d^2\le296m^2$. Every device matching or beating the feasible one therefore satisfies

$$m\le d\le18m,\qquad \frac{N^{9/4}}{18^3}\le b^3\le N^{9/4}.$$

This proof allows imperfect answers. It uses no matrix-rank exponent and no rate cap scaling as $m^3$. It leaves room for a different optimal phase arrangement. More generally a bounded return per job that is positive at zero loss and vanishes above a fixed finite loss gives the same orders, with different constants.

## Which phases win with a sampling limit?

Now reserve the full unit window, so $k\le m^2$. Use at most $M=m^3$ readings per window. Successive slots are spaced at least $1/M$ apart, including the wrap from the last slot to the first slot in the next window. The wrap is an acquisition constraint. The wave itself need not repeat. We count $H$ distinct slots and allow positive unequal weights.

Write $x=D/M$. The normalised return is $x[1-L]_+$. For $V=\mathrm{diag}(\sqrt p)F$, the Frobenius norms of $V^*V$ and $VV^*$ agree. Keeping just the diagonal of the latter yields

$$1+L=D\sum_t p_t^2+\frac1D\sum_{s\ne t}|(VV^*)_{st}|^2\ge D/H\ge x.$$

For $x<1$ the score is at most $x$. For $x>1$ it is at most $x[2-x]_+$, strictly below one. Thus **every winner has $d=m$, $H=M$, equal weights and zero loss**. The same winners follow for every score $x[1-\lambda L]_+$ with $\lambda\ge1$, since the score can only decrease for a positive loss. The slots must be equally spaced up to translation. A score of at least $1-\epsilon>0$ already implies $L^2\le\epsilon$ and $(x-1)^2\le\epsilon$.

Let $q_i=ky_i\in[0,m^2]$ be the three rates in turns per unit time. Set $z_i=\exp(2\pi\mathrm{i}q_i/M)$. Row orthogonality gives, for each lag $0<t<M$,

$$\prod_{i=1}^3\sum_{j=0}^{m-1}(z_i^t)^j=0.$$

A vanishing factor requires $z_i^{tm}=1$ and $z_i^t\ne1$. Apply this at lags $1,m,m^2$. The three witnesses must be distinct. The first rate is a positive multiple of $m^2$ and therefore equals $m^2$, forcing the largest carrier and one endpoint probe. The second is a multiple of $m$ but not $m^2$. The third is integral and not divisible by $m$.

**Complete classification.** Up to permutation, all and only the winning rates are

$$\boxed{(a,mc,m^2),\quad 1\le a\le m^2,\quad 1\le c\le m,\quad
\gcd(a,m)=\gcd(c,m)=1.}$$

For necessity the $m^3$ digit sums must cover all residues modulo $m^3$, since duplicate residues give proportional columns. Reducing modulo $m$ forces the first multiplier to be a unit. Only first digit zero then contributes to residues divisible by $m$. Divide those sums by $m$ and reduce again to get the second unit. Conversely, reduction in this order recovers all three digits uniquely. The proof includes composite $m$. There are $6m\varphi(m)^2$ ordered winners, where $\varphi$ counts units modulo $m$. Competition selects a class of observations. It cannot distinguish equivalent members.

## Can competition find it?

Keep the higher-scoring receiver after each challenge. An independent challenger on the compact design space can choose a divisor, a carrier, a slot count and positions without receiving the target phases. Give every discrete choice positive probability, and give neighbourhoods of feasible probe positions and weights positive probability, using the required equally spaced slots at capacity. Every neighbourhood of an exact winner then contains positive probability of score above $1-\epsilon$. After $n$ trials the probability of missing that score is at most $(1-p_\epsilon)^n$ if each conditional chance is at least $p_\epsilon>0$. Taking countably many tolerances gives convergence to score one almost surely. Any limiting optimal configuration has the hierarchy above by compactness and continuity, allowing zero weights in the closure since they cannot win. Continuous draws generally never hit the exact points in finite time. This search assumes variation, retention and reliable mean-power comparison.

On the finite grid with $d=m$, $k=m^2$ and all slots, draw each $q_i$ uniformly from $0,\ldots,m^2$. The exact chance of discovery per challenge is $6m\varphi(m)^2/(m^2+1)^3$. For an output-only comparison use the mean power identity. The finite search code evaluates the same expectation exactly by counting residue multiplicities $n_r$, with $P=\sum_r n_r^2/M$. It does not use a hierarchy test to choose a winner.

**A barrier for gradual evolution.** At $m=3$ the rates $(1,4,7)$ score $19/27$. Changing any one rate to any integer from zero to nine cannot improve the score. Changing the last two together to $(3,9)$ reaches one. Neutral moves are outside this strict-improvement test.

| $m$ | Ordered triples | Winners | Positive suboptimal triples with no better single change | Of these, no perfect two-probe move |
|---:|---:|---:|---:|---:|
| 2 | 125 | 12 | 0 | 0 |
| 3 | 1,000 | 72 | 30 | 0 |
| 4 | 4,913 | 96 | 66 | 0 |
| 5 | 17,576 | 480 | 108 | 0 |
| 6 | 50,653 | 144 | 258 | 36 |
| 7 | 125,000 | 1,512 | 354 | 0 |
| 8 | 274,625 | 768 | 552 | 0 |

Every one of the 1,368 productive traps has a strict improvement changing at most two probes. Thus on these grids, a process that proposes every pair replacement with probability bounded below and keeps strict improvements reaches a winner almost surely from any positive score. This follows from the finite number of scores. For every prime $m$, any nonzero grid rate can be retained in some winner since it is a unit, $m$ times a unit, or $m^2$. This directly covers all productive states at prime widths. The finite check gives no general composite-width guarantee.

## What would break the conclusion?

* **A different price for excess power.** Replacing the score by $x/P$ permits oversized tight frames to tie. For even $m$, take $d=2m$ with the reference probes. Each residue occurs eight times by successive reduction modulo $m$, so $P=x=8$. Under the original score this device earns zero. The ranking therefore depends on how excess power is charged.
* **Missing hardware constraints.** Removing the wrap condition need not force uniform slots. Additional independent waves, changed operand wiring or adaptive decoding require new proofs. The address count ignores work shared between readings and the cost of precision.
* **No source of selection.** A reversible flow alone does not provide a population of receivers, replacements or this energy budget. The contest supplies all three. The result is compatible with the [separate work-sharing obstruction](https://github.com/todd866/nine-fourths/blob/722da13ac6eb6cf0e12391ff0fb7a421cfb3c145/docs/papers/pulse-r1/PHASE_ROWS.md#how-much-must-the-readings-share). It leaves the physical identification of the two exponents open.

## Reproduce

`python3 -B shear_race.py` uses Python 3.11+ and the standard library. The direct trace check tries all 4,096 sign inputs at side two for each of four layouts with floating-point complex arithmetic. The other checks use integer and rational arithmetic. The script tests 1,275 width and wiring combinations at $m=2,3$, expands permutations by exact multiplicity on the seven grids and runs seeded blind searches.

Run `lake env lean -j1 -DwarningAsError=true /absolute/path/to/ShearRace.lean` with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Fourteen Lean statements cover the second moment given orthogonal channels, score and address inequalities, sampling bound, row-lag hierarchy given the row budget, the strict trap, two controls and the conditional discovery bound. The receiver expansion, identification of the matrix norms, frequency bin argument, shear dynamics, continuous convergence and classification by units are written arguments. No upstream matrix exponent theorem is needed.
