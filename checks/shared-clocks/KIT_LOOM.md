# Can competition build a timing relationship that no three contacts reveal?

[Lean checks](KitLoom.lean) · [Exact controls](kit_loom.py) · [Five-cell experiment](KIT_MOSAIC.md)

Start four local oscillators at independent uniform phases. In the model below, a line leaves more offspring when it carries a payload. No parent tests a parity, chooses a firing order or earns anything for matching frequencies.

**After a million links of descent, more than 99.2% of the expected population has an odd number of contacts due to fire in the second half of their first cycle.** The bound holds at every later depth. Initially the fraction is one half. The expected success rates of the two classes agree exactly in the equal-period limit at founding. The order of contacts within each half is also inherited and selected.

Randomising just one contact's half-turn at that late stage lowers the probability of making a shared circuit by more than 0.00048. Every three contacts retain their entire joint law of scheduled firings. In the mixed-population calculation below, costly adjustment first loses ground and then spreads. These are statements about an infinite population and its expected offspring weights. The small advantage accumulates over many replications.

## What the model supplies

Use the five-cell line in [KitMosaic](KIT_MOSAIC.md). Each of its four seams fires on a private rotor crossing. The five cell settings start afresh as independent fair bits. At a mismatch a fair choice decides which endpoint copies the other. A seam can pay for one mismatch from a signal stock of two. The second mismatch there breaks the route. Matching contacts cost nothing. Agreement with all seams live transmits a payload. A unique travelling crest then returns to each directional port after twice the sum of the transit times. A constant field has no detectable crest. The private rotors keep running.

Each seam inherits a waiting phase in turns, measured locally at founding. The four founders' phases are independent uniform draws on the circle. Allow arbitrary fixed periods in $[1,1+10^{-10}]$, including four rationally independent periods. Independently add a fresh uniform error in $[-1/128,1/128]$ turns to each waiting phase, wrapping modulo one. These errors affect this trial only. A realised phase $x_i$ gives firing times $(m+x_i)P_i$ with integer $m\ge0$. The family has no prescribed order or shared series of ticks. The birth event defines a common origin within a line, and the narrow band of periods is a substantial assumption.

Each descendant copies its parent's **inherited** phases. At each of the three internal cells an independent fair bit adds either zero or half a turn to both incident phases. Each of the four seams also independently redraws its whole inherited phase uniformly with probability $e$, where $0\le e\le10^{-6}$. These operations commute in law. The internal updates are reversible with their coins. A redraw can exchange a phase with a reservoir, retaining the displaced value. Supplying fresh coins, fresh settings and a reproduction mechanism is part of the model. We do not derive an arrow of time.

Let $p(x)$ be the probability of successful transmission given inherited phases $x$, averaging over the fresh errors, settings and copying choices. The expected number of copies is proportional to

$$F(x)=1/2-c+p(x),\qquad c=1415/4096.$$

The fee is the one in the earlier contest. For instance a finite patch with a fixed number of vacant sites can sample parents in proportion to this output in the large-population limit. A common multiplier cancels. The calculation below compares equal depths of descent. It assumes no advantage for producing offspring sooner and makes no assertion about growth per second or survival of a finite lineage.

## How four independent phases give a joint effect

Write each realised phase as $u_i+z_i/2$ with $0\le u_i<1/2$ and $z_i$ a bit. The three local coins generate exactly the eight even masks. They make the four bits uniform within the current parity class. Redraw and trial error preserve invariance under every even mask. Consequently at every depth, **conditional even on all four representatives $u_i$**, each subset of up to three bits is uniform. This holds for either parity or any mixture. The representatives themselves can become strongly correlated. Measurements of interaction outcomes are outside this invariance.

For equal periods, sort the representatives into an order $\pi$. First read the zero bits in that order, then the one bits in that order. This sequence repeats. For each order the following entries are success probabilities multiplied by 2,048, averaging eight masks, 32 settings and 16 tapes per class.

| Number of representative orders | Even | Odd |
|---:|---:|---:|
| 2 | 1,030 | 1,028 |
| 6 | 1,016 | 1,018 |
| 10 | 1,034 | 1,032 |
| 6 | 1,040 | 1,042 |

Both columns sum to 24,736 after weighting by multiplicity. The six orders in the last row favour odd by one part in 1,024. For every order, independently tossing one fair half-turn makes the mean at most $1041/2048$. A successful strategy therefore needs both a suitable order and a relationship between the bits.

**Drift allowance.** Four affordable mismatches and possibly one fatal mismatch decide the outcome. As long as a mismatch remains, one is attempted in each full scan. During the first five scans any scheduled crossing moves by at most $5\cdot10^{-10}$ from its unit-period time, always to the right. An inversion requires some pair of distinct phases within this distance on the circle, including across a scan boundary. Given inherited phases, one fresh error has density 64. A union bound over six pairs gives an exceptional probability below $10^{-6}$. The same bound applies after randomising one sign. We can therefore use the table with absolute error at most $10^{-6}$ for population averages. This uniform estimate handles even descendants concentrated near a timing tie.

## Where the winning population comes from

A favourable founder has odd parity, one of the six best representative orders, all representatives at least $1/64$ from either end of the half interval, and successive gaps at least $1/32$. The guard margins keep the order and signs unchanged under every allowed trial error, with enough clearance for drift. The internal coins preserve this class. In a half interval of length $1/2$, removing the two margins and three gaps leaves length $3/8$. Translating the sorted coordinates into that shorter interval gives initial mass

$$a=\tfrac12\,\tfrac6{24}\,(3/4)^4=81/2048.$$

The best mean in the table is $f_*=1042/2048$. At every depth, even after retaining just the descendants with no redraw in their ancestry, the favourable class is uniform over its eight signs for each representative tuple. This follows by applying the three fresh coins **after** weighting parents by their realised success probabilities. Individual signs need not have the same fitness. Its mean output is $F_*=1/2-c+f_*=2717/4096$. Write $T_n$ for total expected weight at depth $n$, starting with mass one. Ignoring all other descendants gives

$$T_n\ge a[(1-4\cdot10^{-6})F_*]^n.$$

A cumulative bound alone could conceal bad individual generations. The next step rules this out for the stated mutation rule.

## Why the current expected output cannot fall

Use the real $L^2$ space of the uniform four-torus and let $F$ also denote multiplication by the bounded positive output function. Let $H$ average over the eight even masks and $E_i$ replace coordinate $i$ by an independent uniform draw, integrating over it. These are commuting orthogonal projections. In particular, integrating coordinate $i$ commutes with any fixed translation including a half-turn. Write

$$K=H\prod_i[(1-e)I+eE_i],\qquad L=H\prod_i[\sqrt{1-e}\,I+(1-\sqrt{1-e})E_i].$$

Then $L$ is self-adjoint, $L^2=K$ and $L1=1$. The unnormalised densities evolve by $KF$. Put $S=LFL$. Moving the two outer factors through the inner product against the constant one gives

$$T_n=\langle 1,(KF)^n1\rangle=\langle 1,S^n1\rangle.$$

Here $S$ is symmetric and positive since $\langle y,Sy\rangle=\int F(Ly)^2$. Every power is positive by peeling off pairs of factors. Apply this fact to $a1+bS1$. For all real $a,b$,

$$0\le a^2T_n+2abT_{n+1}+b^2T_{n+2}.$$

Consequently $T_{n+1}^2\le T_nT_{n+2}$. The ratio $T_{n+1}/T_n$ is the current mean output, increases weakly, and is at least $T_n^{1/n}$ for $n\ge1$. The symmetric square root is important here. An arbitrary stochastic transmission law need not give increasing mean output.

For $n\ge10^6$ we have $(1-5\cdot10^{-6})^n\le1/32<a$. To see this, Bernoulli's inequality gives $(1+5\cdot10^{-6})^{200000}\ge2$, and the factors with opposite signs multiply to at most one. Hence the current mean success $p_n$ satisfies

$$1/2-c+p_n>(1-5\cdot10^{-6})(1-4\cdot10^{-6})F_*.$$

Let $o_n$ be the odd fraction of the realised waiting phases. Averaging the table gives $p_n\le(1040+2o_n)/2048+10^{-6}$. The two inequalities give $o_n>0.992$. Flipping one randomly chosen half-turn with a fair bit, or doing so at any one fixed seam, gives success at most $1041/2048+10^{-6}$. The lower bound on $p_n$ exceeds this by more than 0.00048. This intervention applies at the trial, before firing. It does not require knowing which class a line belongs to.

## Does the gain cover an individual cost?

Run the [KitMosaic contest](KIT_MOSAIC.md) at a chosen depth. Pair an all-adjustable line sampled at that depth with a line where only the first cell adjusts. In the mixed line an adjustable cell earns $c$ less than a rigid neighbour. Its route succeeds with probability $3/32$. Pool cell offspring with the same baseline, fee and unit benefit as above. Counting five adjustable cells on one line and one on the other, adjustment gains share precisely if

$$5(p_n-3/32)>6c.$$

At founding it loses since $p_0\le24736/(24\cdot2048)+10^{-6}$. At every depth from a million onwards it wins. This is a comparison at two stages of a lineage experiment. Neither the fine placement of the fee nor the local inheritance rule is explained by the contest.

## Can adjustment recover after losing ground?

We can also run both levels together. Here the assembly rule matters. Let $x$ count all-adjustable lines and $y$ count mixed lines with one adjustable endpoint and four rigid cells. Use continuous population weights. First provide each type its expected cell offspring. The rigid per-cell output is $\beta=1/2+3/32=19/32$. The adjustable endpoint on the same line earns $\beta-c$. Reserve one adjustable cell for each four rigid offspring. The mixed families fall short by $cy$ adjustable cells. Supply that shortfall uniformly from the offspring of pure lines, keeping the rest together in pure lines with their inherited timing. Uniform thinning leaves the normalised timing law in pure lines unchanged. No mixed family contributes to the pure lines. Normalise both populations by the same factor to fill a fixed substrate.

Thus $y'=\beta y$ and $x'=G_n x-cy/5$ before normalisation, where $G_n=T_{n+1}/T_n$. Stop this two-type experiment when the reserve cannot be filled. The ratio $z=x/y$ and the adjustable fraction obey

$z'=(G_n z-c/5)/\beta,\qquad \text{share}=(5z+1)/(5z+5).$

**Start at $z_0=1.078766$. The adjustable fraction falls on the first step and rises on every later step, tending to one.** With full phase redraw at every birth it falls until the reserve fails. The initial ratio is chosen near the threshold to expose a reversal, and the first decline is tiny. All inequalities below have slack, so nearby starting mixtures work too. This mechanism needs the imposed grouping and uniform transfer rule. It does not explain how either arose.

To check the numbers, put $m=633/4096+24736/(24\cdot2048)$. The sharper drift error above is less than $4\cdot10^{-7}$, so $|G_0-m|\le4\cdot10^{-7}$. We have $G_0=\int LF$ and $T_2=\|LF\|^2$. On the guarded founder class, $LF$ is at least $r=(1-4\cdot10^{-6})F_*$ since the redraw rate of $L$ is no greater than that of $K$. Hence

$G_0(G_1-G_0)=\int(LF-G_0)^2\ge (81/2048)(r-G_0)^2.$

The bounds give $1.07876<z_1<z_0$ and $G_1>0.6577976$. For $z\ge1.07876$ and $G\ge0.6577976$, a step adds more than $10^{-7}$ to $z$. Monotonicity of $G_n$ makes this permanent. With complete redraw, $G_n=G_0$, and every step at $0\le z\le z_0$ subtracts more than $5\cdot10^{-7}$. The contest stops once there are too few adjustable cells to fill the reserve. No claim about events after that point is needed.


## Limits and controls

* With a fair independent half-turn at every seam after every copy, no inherited parity preference survives to the next trial. With a uniform redraw of every whole phase the founding law repeats exactly.
* With no compulsory local coins and a deliberately chosen firing order, the best fixed schedule scores $131/256$, above the paired rule's ceiling even after its drift allowance. A separated choice of phases keeps that order despite the small jitter. Selection depends on what is inherited and disturbed. The rule is a real constraint.
* At a trial the common period is an outcome of joining a signal path. The model supplies the path geometry, the stores, the birth reference and a very narrow band of private rates. It does not derive the first reference event, synchrony from arbitrary frequencies, thermodynamic irreversibility or persistence of a finite population. A million descents is a conservative sufficient bound.
* The mass argument uses symmetric phase resets and a uniform ancestral population. It makes a positive prediction about population averages despite fresh local noise, without claiming that a particular oscillator settles permanently.

## Reproduce

Run `python3 -B kit_loom.py` with Python 3.11 or newer in this directory. The script independently enumerates the firing orders with the earlier tape experiment, checks the margins exactly, and tests the moment identity on a separate 256-state refresh example. The grid breaks ties by seam number and serves only as a control for operator arithmetic.

With Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, set `D` to an absolute directory containing both Lean files and run from the Mathlib project.

```sh
lake env lean -j1 -DwarningAsError=true -R "$D" -o "$D/KitMosaic.olean" "$D/KitMosaic.lean"
LEAN_PATH="$D" lake env lean -j1 -DwarningAsError=true "$D/KitLoom.lean"
```

Lean checks the discrete experiment and masks, the abstract positive operator calculation, the scalar growth and dilution inequalities and the numerical implications, including the mixed-population ratio bounds. The identification of the operators with phase densities, physical timing argument, guard volume, probability estimates, survival bound and application to the two-stage contest are written arguments.
