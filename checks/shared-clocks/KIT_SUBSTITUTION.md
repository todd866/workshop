# Can a population discover when to send without inheriting the winning rule?

[Lean](KitSubstitution.lean) · [Exact checks](kit_substitution.py) · [Vacancy law](KIT_NEIGHBOURS.md) · [Motor and packets](KIT_FREIGHT.md)

Start every site on a ring hoarding its packets. Every copy is subject to a small chance of an error. The mutation law treats all six switches alike. Nobody gets a bonus for agreeing or for keeping time.

**The population readily discovers ways to coordinate. Finding the most productive one can take much longer.** With 1,024 sites, changing the grouping of copying errors raises the chance of reaching the best rule by a common deadline from below 28% to above 99.4%, at equal expected numbers of flipped switches. A change in what happens to the last packet removes the distinction between the four leading rules altogether.

These are first visits to a population entirely using that rule. Copying errors continue. The deadline is deliberately enormous to give a rigorous comparison with rare but uninterrupted mutation. The model supplies working local rhythms, resource renewal, turnover, six heritable switches and a direction of copying. It selects how a population uses those rhythms. It does not derive time or spontaneous reproduction.

## What gets stuck?

Use the same [one-slot work trial](KIT_FREIGHT.md#the-packet-and-its-cost) on each edge and the same [local competition](KIT_NEIGHBOURS.md#what-is-inherited-and-what-gets-paid) for a randomly opened site. Before an error, an offspring copies the winner. Errors are independent of work. A 1 bit sends at the corresponding local balance, a 0 keeps the packet. Nobody has to know what time it is on any other edge.

Across three launch balances for each role, the isolated switch at bit 1 sends 30 and delivers 30. Bit 3 sends 30 and delivers 29. Bits (0,2) and (4,5) each have the following joint effect, with the first bit worth 1 and the second worth 2 in the pair label.

| Pair | Sent | Delivered | 3 delivered minus 2 sent |
|---|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 30 | 29 | 27 |
| 2 | 30 | 30 | 30 |
| 3 | 60 | 30 | −30 |

The last column is the contribution to the interior growth contrast derived from the vacancy law. It is not a reward supplied to the population. All four component contributions add. A pair in state 1 must first give up 27 or 57 points if only a single bit can change. With a two-bit change, it can switch straight to state 2 **without changing the cost of sending**.

The four strict one-bit local maxima are 27, 30, 43 and 46. They all send 120 packets and deliver 117, 118, 118 and 119 respectively. Only 46 predicts the next opportunity to collect in continuing operation. Allow one extra collection from each outgoing slot at the end and all four deliver 120 and tie for the best score. Thus the fine preference is a boundary effect. The separation between sending effectively and hoarding survives this control.

## Finding a rule and keeping it

First consider isolated challenges. From a uniform ring propose one uniformly chosen bit flip in a single copy. Run the original vacancy rule without further errors until that mutant takes over or disappears. Count both outcomes as a challenge. This includes the many failed attempts.

| Sites | Reach any of the four by 4,096 challenges | Reach 46 by then | Stationary share of 46 |
|---:|---:|---:|---:|
| 9 | >99.999% | 99.84% | 1.87% |
| 32 | >99.999% | 95.50% | 5.17% |
| 128 | >99.999% | 49.23% | 26.38% |
| 256 | >99.999% | 29.25% | 40.66% |
| 512 | >99.999% | 27.60% | 58.40% |
| 1,024 | >99.999% | 27.59% | 83.51% |

The first two columns start at 0. The last samples the stationary distribution at challenge boundaries, with no absorbing target. It does not describe the distribution at a uniformly chosen vacancy in a population with continuing errors.

### Why the large-ring plateau is about 27.59%

For resident $x$ and challenger $y$ let $a$ be the decrease in packets sent, $j$ the increase in the last column summed over components, $X=1296$, $c=X+a$, $d=X-a$. Put $m=n-4$ and $z=((2X-j)/(2X+j))^m$. Summing the [ratios for a single block](KIT_NEIGHBOURS.md) gives the reciprocal fixation probability

$$
H=1+X/c+\frac{Xd}{jc}(1-z)+\frac{d(X+d)}{c^2}z.
$$

At $j=0$ the middle term is $md/c$. For the allowed changes with $j>0$ we have $j\ge3$ and $|a|\le60$, so $1/H>1/480$. Reversing a move gives takeover odds

$$
\rho(x,y)/\rho(y,x)=(c/d)^2 ((2X+j)/(2X-j))^m.
$$

This follows by multiplying the ratios of up to down rates over all block lengths. A fixed downhill change therefore has exponentially small probability as the ring grows.

From an empty pair, the two possible first successes have limiting probabilities per proposal proportional to $f(j)=1266j/(2562j+1296\cdot1326)$ for $j=27,30$. These are the $z\to0$ limits with $a=-30$. Randomly picking a bit picks one component to challenge. Its transition depends only on that component. We can draw an independent stack of attempts for each component and interleave them by the random picks. The first choices in the two pairs are independent, even though the numbers of attempts by a fixed deadline are dependent.

For any increasing challenge count $K(n)\to\infty$ with $\log K(n)=o(n)$, each component has made a first successful move with probability tending to one by the uniform uphill bound. From those choices, all one-bit exits are downhill. The probability of even one such exit before $K(n)$ tends to zero by a union bound over finitely many types and $K(n)$ steps. Hence the limiting chance of reaching 46 is

$$
\left(\frac{f(30)}{f(27)+f(30)}\right)^2
=\left(\frac{55175}{105046}\right)^2
\simeq 0.2758834474.
$$

With probability one half each, propose one uniform bit or a uniform unordered pair of distinct bits. Every state other than 46 now has an uphill move. Following a strictly increasing path takes at most 63 steps. Each required proposal has probability at least $1/30$ and each fixation probability exceeds $1/480$. The probability of hitting 46 in a block of 63 steps from any starting state is at least $(1/14400)^{63}$. This crude positive constant suffices to prove convergence to one for **any** diverging challenge count. The finite bounds below use matrix powers instead. For fixed finite $n$ both chains eventually hit 46 with probability one.

### A small directional effect

The isolated one-bit chain is a random scan of two binary components and two copies of the pair chain. The product of their stationary laws stays invariant under each update and hence under the mixture. The finite chain is irreducible and has self-loops. For each binary component the on probability is the forward rate divided by the sum of the two rates. For a pair, the replay sums the four trees directed into each possible root, normalises and verifies equal net flow on every edge.

In cycle order $0,1,3,2,0$ the changes in score are $27,-57,60,-30$. The proposal factors and the two pairs of cost factors cancel. The product of the four forward to reverse takeover ratios is

$$
\left(\frac{2619\cdot2535\cdot2652\cdot2562}{2565\cdot2649\cdot2532\cdot2622}\right)^m>1.
$$

At stationarity a nonpositive common current would imply four forward fluxes at most their respective reverse fluxes. Multiplying cancels all state masses and contradicts this product. Thus a tiny current circulates even with symmetric proposals, about $6.63\times10^{-9}$ per challenge at 32 sites. This direction belongs to the stochastic replacement process. The reversible packet swaps alone do not establish a thermodynamic arrow.

## Continuing errors at a finite deadline

Use $n=1024$, $K=65536$ and $M=2K\cdot10^{14}$ vacancies in both experiments. Each replacement independently has an error with probability $p$.

| Errors conditional on an error occurring | $p$ | Expected flipped switches | Probability of reaching 46 by $M$ |
|---|---:|---:|---:|
| One uniform switch | $1.5\times 10^{-14}$ | 196,608 | <28% |
| Equal mixture of one and two uniform switches | $10^{-14}$ | 196,608 | >99.4% |

Equal expected flips also gives equal marginal flip probability for every switch. The number of affected offspring differs. There is no assertion that the two mechanisms have the same biochemical cost.

**Computing discovery.** In the isolated chain multiply each proposal probability by fixation probability. Leave all remaining mass at the current state. Make each target absorbing for a first-visit calculation. Round all entries down to multiples of $10^{-32}$ initially and after each squaring. Nonnegativity makes every resulting entry a lower bound. Subtracting the sum of the lower bounds outside the target from one gives an upper bound. The code checks that the missing row mass at power $2^i$ is at most $64(2^{i+1}-1)10^{-32}$, by the recurrence “twice the preceding error plus one rounding”. All comparisons use integers or fractions.

**Duration of one attempt.** If the block length is $i$, use the up and down weights $u_i,d_i$ from the vacancy law with denominator $2nX$, including unchanged steps. Let $e_i$ be the mean vacancies until either boundary, starting after introduction. Then $e_0=e_n=0$ and

$$
e_{i+1}-e_i=(d_i/u_i)(e_i-e_{i-1})-2nX/u_i.
$$

All interior states have positive paths to absorption. Iterate the affine recurrence in the unknown first slope $e_1$ and set the sum of all slopes to zero. The largest $e_1$ is below 983,757 over single flips and below 1,049,012 over both kinds. The replay checks the recurrence separately against literal vacancy lotteries on two small rings for all 35 distinct effects.

**Coupling.** On an infinite run mark each vacancy independently with probability $p$. In a comparison run suppress marks during a mixed excursion, including its final update. Use independent randomness for unmutated contests and proposals. Until the first suppressed mark both runs coincide. For the first $r$ challenges the probability of interference is at most $rp\max e_1$ by conditioning on each excursion start and its unmutated duration. The lengths need not be independent. Extend the comparison beyond $M$ when making this bound.

* In the mixed proposal experiment the number of marks by $M$ has mean $2K$ and variance at most $2K$. The chance of at most $K$ marks is at most $2/K$ by Chebyshev. With **at least $K+1$ marks** and no interference during the first $K$ excursions, all $K$ have finished by the deadline. The extra mark handles the last excursion. The isolated hit probability by $K$ exceeds 0.994756. Subtract $2/K+Kp\max e_1$.
* For single flips the mean is $3K$. The chance of more than $4K$ marks is at most $3/K$. With at most $4K$ marks and no interference in the first $4K$ excursions, any hit by the deadline is covered by the isolated first $4K$. Its probability is below 0.275884. Add $3/K+4Kp\max e_1$.

These bounds are for the stipulated rare-error regime. They say little about the deadline for frequent overlapping mutants. Neither the growth of an absolute phase reference nor the creation of new oscillator frequencies follows from this calculation.

## Reproduction and scope

Run in this directory with Python 3.10+ and Lean 4.36.0, with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` on the Lean path.

```sh
python3 -B kit_substitution.py
export LEAN_PATH=".:${LEAN_PATH}"
for module in KitLoad KitRouting KitFreight KitNeighbours; do
  lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -j1 -DwarningAsError=true KitSubstitution.lean
```

Lean checks the factorisation of the work table, the four maxima, the exchanges and uphill alternatives, the scalar lower bound on fixation given its formula, the cycle inequality and current sign given balance, and the arithmetic of the limiting fraction and deadline. Python checks the finite kernels, mean times, stationary currents, rounded matrix bounds and final pickup control. The probability arguments, limiting passage and link to the physical replacement process are written arguments.
