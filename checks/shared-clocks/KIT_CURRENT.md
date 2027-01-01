# Can identical local timing statistics hide radically different shared clocks?

[Lean](KitCurrent.lean) · [Exact checks](kit_current.py) · [The two conventions](KIT_ECHO.md)

Two populations each have 352 sites and one mobile carrier. They contain the same numbers of both timing conventions and the same counts of **every oriented word of length one through four**, including across the join of the ring. Their supplies of usable pulses agree. Yet one circulates the carrier **between 68,047,732 and 68,047,733 times as fast** as the other in the stationary model below.

The distinction survives at arbitrary carrier density. For each fixed observation width there are families with identical local word counts up to that width. One has current at least a constant divided by the ring size. The other has exponentially small current. The constants depend on the chosen observation width. This concerns the layout of the inherited rules. The local statistics of the moving carriers need not agree.

The direction is easier to predict. Without a load it follows the majority convention. All sites can count the same net progress up to bounded offsets, even if each sees only its own crossings. The common count can run backwards over a short interval. Irreversible marks would require a separate memory.

## What the earlier competition supplies

Use the two [echo rules](KIT_ECHO.md#how-a-population-starting-at-zero-discovers-the-convention), 81 and 145. Call them $+$ and $-$ respectively. Each sends at the first of a double move on each port. Both can spread from rare introductions against all 254 other types at the ring sizes specified there. They resist one another. Here we hold their spatial layout fixed while testing it. We do not assume the earlier competition generates any particular layout.

A packet arrives after a rotation at the sender and one at the receiver. Each rotation alone exposes half its energy. Together they expose three work units on like bonds and zero on unlike bonds. Lean `coupling` reads the same port function used in `KitEcho`. The distinction also survives the previous independently changing frames when $\cos\delta\ge49/50$ and the converter needs more than two units. A fixed fraction may be routed to this test if the threshold scales with it. We do not spend the full pulse simultaneously in the earlier game.

## A physical use for the pulses

Take $0<M<n$ identical mobile carriers and $n$ places on a ring, with at most one carrier per place. An accepted exchange changes 10 to 01 or the reverse. There is no supplied order in which the exchanges must occur. We add the following equipment and sampling assumptions.

* A passive reversible exchange across an edge is offered in either direction at unit rate. A synchronous sweep is unnecessary.
* A qualifying pulse funds an extra local exchange attempt. The transmitting port's handedness routes it right for 81 and left for 145. One possible gate exchanges the triples $(1,0,1)$ and $(0,1,0)$ of the two sites and a reservoir bit. All other triples are fixed. The gate is an involution. The supplied bit selects the enabled direction. Rewinding requires the outgoing bit. Resetting or discarding it changes the physical account.
* Take independent local Poisson opportunities of unit rate for the extra attempts, with fresh pulse supply at the required rate. This is an effective rate law. The motor proof establishes usable work per cycle and does not establish this waiting-time law. One can run independent link cycles on their own renewal schedules. Skipping failed pulses is essential. A local load optionally accepts a fraction $\lambda$ of right attempts. Use $\lambda=1$ unless specified.
* The resulting right and left rates are $(2\lambda,1)$ on $++$, $(\lambda,2)$ on $--$ and $(\lambda,1)$ on unlike bonds. Denote them by $(p_i,q_i)$. For no load, reflecting the conventions and reversing space preserves the rules. No rate depends on the population majority, common progress or a synchrony score.

This couples work to the transport of an actual carrier. It assumes the coupler, the circular substrate, a common spatial orientation for describing ports, fresh directed resources and a probabilistic dynamics in physical time. Rates in the table are model inputs. The extra direction comes from how the work is used. Supplying unbiased reservoir bits in both layouts removes the directional current at zero load.

## Where the common count comes from

Let $Q_i$ be cumulative right minus left crossings of edge $i$. Over any arc of $d$ sites between two counters, the difference of their increments is exactly the change in the number of carriers on the arc. Its magnitude is at most $\min(d,n-d,M,n-M)$. This is pathwise, even far from stationarity. It gives a local net count with a finite disagreement bound. The conservation identity uses no timing distribution. It gives no guarantee of progress. At $M=0$ or $M=n$ nothing moves.

At fixed intermediate filling the finite continuous-time chain is irreducible since adjacent interchanges in both directions are possible. It has a unique positive stationary law. All edges have the same mean net rate $J$ by conservation. From any start the empirical net crossing rates converge almost surely to $J$ by the finite-state ergodic law and the counting-process law of large numbers. Equivalently, successive return cycles to any fixed configuration have iid durations and rewards with finite means. The durable ordering is a statement about accumulated progress. No participant reads the time used in the rate calculation.

### A majority chooses direction

For a microscopic right jump $x\to y$ across bond $i$, set $a=\pi(x)p_i$, $b=\pi(y)q_i$ at stationarity. Count each such transition pair once. Then

$$
D=\sum (a-b)\log(a/b)=J\sum_i\log(p_i/q_i)
=J\big[(N_+-N_-)\log 2+n\log\lambda\big].
$$

Terms in $\log\pi$ cancel by stationarity at each configuration. Each adjacent sign pair contributes half its sign sum to the exponent of two. Every site appears twice. $D$ measures asymmetry of stationary probability fluxes. Identifying it with physical heat would require an explicit thermodynamic reservoir model.

Every summand is nonnegative. If $D=0$, every transition balances its reverse. Move a block of $M$ carriers one site to the right, moving the rightmost first. Repeat $n$ times. This returns to the start and crosses each edge $M$ times. Balance on that cycle requires $(\prod_i p_i/q_i)^M=1$. Thus nonzero total log ratio forces current of its sign. At zero total log ratio, detailed balance follows from the sum above and the current vanishes. A perfectly balanced population can have continual local exchanges without net advance.

## Two families with the same observations

Choose integers $w\ge1$, $k\ge2$. Use $k$ positive runs each of length $2w+1$, alternating with $k$ negative runs. The ring size is $n=kh$ with $h=3w+2$.

| Layout | Lengths of the negative runs |
|---|---|
| Periodic | All $w+1$ |
| Clustered | $k-1$ runs of length $w$ and one of length $w+k$ |

Every run has length at least $w$. A word of length at most $w+1$ can cross at most one boundary. For a word containing both signs, the direction of that boundary and its position fix the count at $k$. The constant words have counts determined by the sign totals and the numbers of runs. At length $w+2$ a short negative run between positives distinguishes the layouts. The total log ratio in **each** is $k\log(2^w\lambda^h)$, positive at both $\lambda=1$ and $19/20$.

| Sites | Matched through length | Periodic current | Clustered current | Ratio |
|---:|---:|---:|---:|---:|
| 88 | 4 | 0.001176 | 0.00007075 | 16.62 |
| 176 | 4 | 0.0005878 | 0.0000002830 | 2,077 |
| 352 | 4 | 0.0002939 | $4.319\times10^{-12}$ | 68,047,732 |
| 704 | 4 | 0.0001470 | $1.006\times10^{-21}$ | $1.461\times10^{17}$ |

These rows use $M=1$ and $\lambda=1$. Values are rounded. The first 352-site layout consists of 32 repetitions of seven plus and four minus. The second has 31 repetitions of seven plus and three minus, followed by seven plus and 35 minus. No measured laboratory rates enter the calculation.

For a single carrier with positive current, write $z_i=\pi_i/J$. Then $z_i=(1+q_i z_{i+1})/p_i$ and $1/J=\sum_i z_i$. For a block represent the input and the sum of its site values as $(a+bz)/p$ and $(d+ez)/p$ in terms of the value $z$ just after the block. A single edge has coefficients $(1,q_i,1,q_i,p_i)$. Composition gives `join` in Lean. Closing the ring gives $1/J=[d(p-b)+ea]/[p(p-b)]$. Both layouts have the same $p,b$. Lean checks the composition, closure and exact integer comparison for the two 352-site block lists. The assignment of the words to those lists is explicit above.

## Why the separation survives many carriers

The following argument is valid simultaneously for $1\le M<n$. We give the two estimates separately. They concern fixed layouts in the two families. They do not imply an extremal rearrangement theorem for arbitrary words.

### A long adverse run limits everyone

The clustered layout has $L=w+k-1$ consecutive $--$ bonds. Keep the $m=L-1$ sites between the first and last of these bonds. Bound the rightward current by replacing the left exterior site with an always-full source and the right exterior site with an always-empty sink. Rescale the rates inside by $1/\lambda$, giving right rate 1 and left rate $R=2/\lambda$. The boundary injection and extraction rates are now 1, with no reverse boundary moves.

Here is a pathwise justification for the comparison. Give both chains the same interior occupation initially and use the same attempted arrows on the $L$ bonds. Represent occupation at site $i$ as the difference of two neighbouring heights $H_{i-1}-H_i$, using initial offsets and net crossings on each bond. The open chain keeps all heights at least as high as the original. At the first possible breach on an interior bond, those two heights must be equal. A right jump below is then also possible above since the two neighbouring occupations are bounded by zero and one. For a left jump above the converse holds. At the two exteriors the full and empty reservoirs only make right jumps easier and never enable left jumps. The comparison holds after every arrow. Long-run mean current inherits it.

In the open system put $N_i=\sum_{j=1}^i x_j$, $N=N_m$ and $Z_i=R^{i-N_i}$. For $m\ge2$ take $F=\sum_{i=1}^{m-1} Z_i$. Only an exchange on bond $i$ changes prefix $i$ among interior jumps. Its drift contribution is

$$
(R-1)Z_i(x_i-x_{i+1})=(R-1)(Z_i x_i-Z_{i+1}x_{i+1}).
$$

The equality holds because when $x_{i+1}=1$ the two hole counts agree. Injection divides every term by $R$ and extraction leaves all terms unchanged. At stationarity

$$
0=(R-1)\mathbb E[x_1-Z_m x_m]-(1-1/R)\mathbb E[(1-x_1)F].
$$

Thus $\mathbb E[x_m R^{m-N}]\le1$. Reflecting the sites and interchanging occupied and empty gives $\mathbb E[(1-x_1)R^N]\le1$. Both bounds also hold directly at $m=1$.

Stationary flux across the cut $N\le j$ gives
$f_j=\Pr(N=j,x_1=0)=\Pr(N=j+1,x_m=1)$ for $0\le j<m$. The open current is $\sum f_j$. The two inequalities weight these same terms by $R^j$ and $R^{m-j-1}$. Their geometric mean is independent of $j$. Adding and using arithmetic mean at least geometric mean, then restoring the rate scale, gives

$$
\boxed{J_{\rm clustered}\le\lambda R^{1-L/2}.}
$$

The argument does not estimate how likely a pattern is to form. It bounds what it can transmit once present.

### A repeated favourable period protects transport

For clarity rescale all rates by $1/\lambda$ in this paragraph. They lie between 1 and $R$. Denote the rescaled asymmetry by $D'=D/\lambda$. The odds product along any period of $h$ consecutive bonds is $G=2^w\lambda^h>1$.

Look at each window of $h+1$ consecutive sites in the periodic layout. Write $m_i$ for the probability the window contains both occupations, $a_i,b_i$ for the probabilities its endpoints are 10 and 01, and $P$ for its marginal law. For each possible interior swap $x\to y$ oriented right, form $u=pP(x)$ and $v=qP(y)$ using rescaled rates. Sum $|u-v|$ over these unordered pairs once to obtain $E_i$. Terms with both probabilities zero contribute zero.

Let $l=h(h+1)/2$ and $B=2^{h+1}R^l$. Two words with the same number of carriers can be joined by at most $l$ adjacent exchanges, for example by moving the ordered particles to their target positions without crossing. Use a shortest path, so no swap edge repeats. Across each step the error in multiplying a probability by the forward to backward rate ratio is at most that edge's absolute discrepancy, since every rate is at least one. Iterating multiplies all error bounds by at most $R^l$.

1. Each mixed word can be reached from a 10-endpoint word of its filling. Summing the path bounds gives $m_i\le B(a_i+E_i)$.
2. Swap just the endpoints of each 10-endpoint word, leaving its interior unchanged in the final word. Along any path to that word each intervening bond has one net forward crossing by conservation, so the ratio product is $G$. This pairing is bijective. Therefore $b_i\ge G a_i-BE_i$.

Now $\sum_i(b_i-a_i)=0$ by telescoping the endpoint densities. Write $S=\sum_i m_i$, $E=\sum_i E_i$ and $C=B(1+B/(G-1))$. The two estimates imply $S\le CE$. Also $S\ge1$ because at least one adjacent pair differs in every allowed configuration.

Cauchy–Schwarz gives $E^2\le(\sum (u+v))\sum (u-v)^2/(u+v)$ across windows and swaps. The first factor is at most $hRS$, since only mixed windows allow moves. For the second factor, grouping by the outside configuration cannot increase the sum when passing to marginals, by the same weighted Cauchy–Schwarz inequality. Each full transition occurs in $h$ windows. Finally $(a-b)\log(a/b)\ge 2(a-b)^2/(a+b)$, obtained by differentiating $\log t-2(t-1)/(t+1)$ and comparing with zero at one. Consequently $2E^2\le h^2 R S D'$.

Combining these inequalities yields the deliberately conservative bound

$$
\boxed{J_{\rm periodic}\ge
\frac{2\lambda}{C^2h^2 R\,k\log G}.}
$$

Here $h$ is fixed as $k$ grows. The proof gives exponential separation in the limit for every nontrivial filling. The displayed constants are too loose to infer the 352-site numerical ratio. That number comes from the separate single-carrier calculation.

## What would be selected?

Suppose two habitats compete for an empty site. Give each a separate stationary work trial. At one bond offer the forward transfer with probability $p_i/2$ on 10 and the reverse with probability $q_i/2$ on 01. Equal occupations give no transfer. A forward transfer earns one unit, a reverse transfer costs one, and each starts the test with one. The trial samples net delivery to a reversible load. There is no reward for the number of clocks, the majority, or the measured current.

Let the resulting zero, one or two units buy that many of two equally likely tickets. Break ties fairly. Each habitat wins its ticket with probability $1/2+J/4$. Hence the first wins the vacancy with probability $1/2+(J_1-J_2)/8$. This favours the periodic layout for all sufficiently large $k$ at any nontrivial filling. The single-carrier example also shows why a large **ratio** can correspond to weak selection. At 352 sites without the added load the win probability is only about 50.0037%.

This last game assumes inheritance of the layout and access to independent stationary samples. It is a between-group comparison. It does not show the layouts assemble from a mutating population, that the counter mechanically feeds back into the oscillator drive, or that a population acquires an irreversible history without a supply of prepared resources.

## Reproduction and scope

Use Python 3.10+, Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path. Run here.

```sh
python3 -B kit_current.py
export LEAN_PATH=".:${LEAN_PATH}"
for module in KitLoad KitRouting KitFreight KitNeighbours KitEcho; do
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -j1 -DwarningAsError=true KitCurrent.lean
```

Lean checks the pulse and gate identities, sign sum, count bound, comparison at a tied height, local drift and tail inequalities, potential cancellation, scalar window estimates, one-carrier block arithmetic and contest formula. The finite Markov arguments, rate assumptions, general word construction and the assembly of the many-carrier estimates are written proofs. Python solves the stationary equations in exact arithmetic for every sign word of lengths 3 through 6 and all intermediate fillings, plus both ten-site examples. It checks the open-chain drift on 4,092 binary states and computes the longer single-carrier comparisons by a separate backward recurrence. Standard output rounds for display.
