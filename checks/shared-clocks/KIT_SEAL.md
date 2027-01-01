# Can full stores hide the loss of a shared count?

[Lean steps](KitSeal.lean) · [Exact enumeration](kit_seal.py) · [Earlier negotiated mergers](KIT_SPLICE.md) · [Earlier one-carrier assembly](../carrier-lifetimes/KIT_TRAP.md)

Start with disconnected sites and two carriers. Neighbours can trade their outgoing connections when both stores are empty. Suppose they can also trade when both are full. The extra freedom can cut off a circuit whose stores are full and whose carriers have all left. It looks supplied even though nothing on that circuit can move once the connections are fixed.

At equilibrium, permitting the extra trade everywhere strands **one third of sites on average in the large population limit**. Forbidding it everywhere strands a vanishing fraction. Yet the two laws of the entire labelled storage snapshot approach each other in total variation. A site can pay to forgo the extra trade and help preserve collective activity. The advantage depends on who else inherits the rule.

| 256 sites, three packets each | Empty swaps only | Empty and full swaps |
|---|---:|---:|
| Probability of one circuit through everyone | 43.7295% | 0.3424% |
| Mean fraction unable to work with contacts fixed | below 0.1% | 33.0580% |

With equal prior probabilities, even an optimal test of one storage snapshot succeeds at most 50.65% of the time at this size. The test sees every height and every tag. The wiring, carrier positions, inherited rules and observation history are outside this readout. The result concerns equilibrium and a specified test of function. A static picture of the wiring would make the circuit question immediate.

## Reversible local assembly

There are $n\ge2$ sites, one inlet and one outlet each. Initially each outlet points to its own inlet. Put a carrier at each of two different sites called seeds. Use a uniform pair when averaging fitness. Each store starts empty, has capacity $K=3$ and receives a binary tag on each deposited packet. All tag strings are distinct physical states in the model. Let $A=2^K=8$. Write $x_i$ for height, $q_i$ for initial carrier count and $p(i)$ for the predecessor in the current permutation. Then

$$c_i=q_i+x_{p(i)}-x_i$$

is the local carrier count. No site needs the global wiring or any expected payoff.

* A carrier can follow the outlet if the source has space. Deposit a packet with either tag at the source. The reverse takes a carrier back from the destination, removing the top packet and its tag. Use one reciprocal edge per choice, independent of carrier multiplicity.
* Any two empty sites can swap the destinations of their outlets. A full pair can also do so if both inherited the permissive rule. Neither stacks nor carrier positions move in a swap. Equal heights preserve the balance above. A swap is its own inverse.
* Optionally let every site have a private ring with $b_i\ge3$ phases, independent symmetric steps and positive site-dependent rates. Advance the source phase on deposit and restore it on withdrawal. Give that edge in either direction the same positive rate evaluated at the pre-deposit phase. All $\prod_i b_i$ combinations remain reachable at every stack configuration. Rate differences can affect the next move. They cancel from the stationary weights.

Assume all pairs have access to meetings. The graph itself has no schedule. For equilibrium use finite continuous-time dynamics with equal positive forward and reverse rates on each edge. The reachable class is uniform by detailed balance. The graph provides neither a preferred direction nor a prediction of how quickly equilibrium is reached.

At a sample, **hold the wiring fixed** and ask whether each site can ever move another packet. On a seeded loop every feasible stack tuple can drain and refill. From zero, build a legal target one packet at a time. If every unfinished site is stalled, each has no carrier. Feasibility of the target forces each such predecessor to be unfinished too. This would exhaust the loop with no carrier, a contradiction. Choose the target tags at each push. Reverse the construction to drain. On an unseeded loop the heights are constant by cyclic monotonicity and there are no carriers. This gives an operational local test in the long observation limit. It requires neither a common phase nor a direct reward for synchrony.

While the wiring stays fixed, summing the balance over an arc bounds the difference between any two counts on that circuit by its carrier total, at most two. Thus one circuit supplies a shared, reversible count. Two seeded loops need not share a count. This criterion is stronger than mere activity. The count can retreat or saturate. An idle site may recover when swaps resume.

## Which configurations are reachable?

A legal state has all carrier balances nonnegative. In addition, every unseeded circuit is either empty or full. Each full unseeded circuit must contain a permissive site, and if any such circuits exist there must be at least one permissive site outside their union.

For necessity, an unseeded circuit cannot change internally. A new one produced by a swap must have the swap height everywhere. Full circuits require a permissive cut on each new piece. When the full unseeded union grows, a cut on the remaining seeded piece leaves a permissive site outside. Trading two full unseeded circuits among themselves leaves their union unchanged.

For sufficiency, reserve one outside permissive outlet, temporarily including it on a seeded loop. Prescribe the desired full unseeded loops and splice them into that seeded loop using the reserved outlet and one permissive outlet per prescribed loop. The resulting initial wiring can be made by empty swaps, since transpositions generate every permutation. Fill the enlarged loop to capacity with the desired tags. Undo the splices in reverse order by full swaps. Drain all remaining seeded pieces, permute the empty outlets to their target wiring, and build the target stacks there. With no full detached circuits, start directly with empty swaps. This proves sufficiency even when the reserved site ends up in an empty unseeded loop.

## Exact counting

Fix the two seeds, write $N=n-2$, and divide counts by $N!A^n$. Call the number of nonseed vertices on full unseeded loops $h$, the number on empty unseeded loops $e$, and put $l=N-h-e$.

**Seeded part.** Cut just before the seeds. There are two ordered runs of lengths $a,b\ge1$, $a+b=l+2$. Assign the $l$ other labels in order. The runs close either onto one another or onto themselves. In deficit coordinates $d=K-x$, let $M_a(u,v)$ sum the weights $2^{-\sum d_i}$ of runs ending at $v$, with preceding deficit $u$. The first deficit must be at least $u-1$ and successive deficits cannot decrease inside a run. Put

$$S_l=\sum_{a+b=l+2}\big[\operatorname{tr}(M_a M_b)+\operatorname{tr}(M_a)\operatorname{tr}(M_b)\big].$$

The first term gives one seeded loop. The second gives two. The code uses actual heights and integer weights before normalization.

**Detached part.** Empty loops have arbitrary permutation and weight $A^{-e}$. Let $m$ be the number of permissive sites in the whole population, $w$ their number among the $N$ nonseeds. For a uniformly chosen $h$-subset of nonseeds write $I$ for its permissive count. For $h>0$ the fraction of admissible permutations on that subset is

$$B_h=\mathbb E\left[\frac{I}{h}\mathbf 1_{I<m}\right],\qquad B_0=1.$$

Indeed, with $i>0$ permissive sites, first permute those $i$ labels, then insert each other label after an existing vertex. Deleting the inserted labels in reverse order gives uniqueness. This counts $i!(i)(i+1)\cdots(h-1)=i(h-1)!$ permutations. The outside condition removes $i=m$. Each full **site** has $A$ possible tag strings, regardless of the number of circuits. This cancels the normalization $A^{-h}$.

Choosing the three label sets and cancelling their factorials now gives the partition sum

$$Z=\sum_{h+e\le N} B_h A^{-e} S_{N-h-e}.$$

For the spanning numerator take $h=e=0$ and just the one-loop term. For type-specific losses retain $I$ in the sum. Conditional on the full subset, empty sites are a uniform $e$-subset of the remaining nonseeds. Normalize for each seed pair before averaging, as their reachable classes can have different sizes.

## Why the loss is macroscopic

For large $a$ a run with first deficit at least one has weight at most a polynomial in $a$ times $2^{-a}$ in total, by monotonicity and fixed $K$. Otherwise it starts at zero and consists of zeros followed by a sorted positive tail. Its weight sum is bounded by $\prod_{j=1}^K(1-2^{-j})^{-1}$. In the limit the only nonzero rows of $M_a$ are rows zero and one, which coincide. In either row the entries for terminal deficits zero and one converge to 1 and $\sum_{j\ge1}2^{-j}=1$. The higher terminal deficits cannot feed the next long run. Thus each of the two trace expressions tends to 4 when both runs grow. All terms are uniformly bounded, so averaging over the splits gives $S_l\sim8(l+1)$, with half from each topology.

* With only empty exchanges, $B_h=0$ for positive $h$. Then $Z\sim8(N+1)/(1-1/A)$. The empty count tends to a geometric law on zero and above with mean $1/(A-1)$. The spanning probability tends to $(1-1/A)/2=7/16$.
* With all exchanges, $B_h=1$ for every $h$. Now $Z\sim4N^2/(1-1/A)$ and the spanning probability is asymptotic to $(1-1/A)/n$. The normalized full count $h/n$ has limiting density $2(1-x)$ on $[0,1]$, of mean $1/3$. These are Riemann sums with the geometric $e$ tail uniformly summable. The fraction in an individual sample need not be near the mean.
* With any fixed positive limiting fraction $p$ of permissive sites, $B_h\to p$ for $h/n\to x$ in $(0,1)$. The excluded probability that all permissive sites are in the subset is at most $(h/N)^w$ when it is possible. The same triangular law follows. The hypergeometric variance of $I/h$ is at most $1/h$ by sampling without replacement, so weighting by $I/h$ leaves it concentrated at $p$ on interior scales. Both types lose one third of their sites on average for $0<p<1$.
* **One permissive site changes nothing. Two suffice.** With exactly two, both lie off the seeds with probability tending to one. Then $B_h=2(N-h)/(N(N-1))$ for $h>0$. Relative to the $h=0$ contribution, positive $h$ gives limiting mass $\int_0^1 2(1-x)^2\,dx=2/3$. The mean frozen fraction tends to $\int_0^1 2x(1-x)^2\,dx/(1+2/3)=1/10$. No positive-density approximation applies to this pair.

## Why the entire storage snapshot can miss it

Compare the two pure rules, even with the seed identities given. Keep a common part of their laws on which each seeded run begins full and has a tail of sites each missing one packet. Write $j$ for the combined tail lengths. The $j+1$ splits of that length leave $T=N-e-j$ ordinary labels to distribute as additional full sites on the two runs or as full detached sites. The weights before division by the partition sums for each $(e,j)$ are

$$2(j+1)2^{-j}A^{-e}\times
\begin{cases}
T+1 & \text{empty swaps only},\\
\binom{T+2}{2} & \text{both swaps}.
\end{cases}$$

The factor two counts the two closures. For each rule divide by its own $Z$. Given $(e,j)$ here, both seeds are full. Exchangeability makes the disjoint $e$ empty and $j$ one-short positions uniform among nonseed labels, and the packet tags are independent fair bits conditional on heights. Thus the smaller probability for each pair can be coupled with **exactly the same labelled stacks**. One minus their summed overlap bounds total variation from above. For fixed $e,j$ both probabilities tend to $(1-1/A)A^{-e}(j+1)2^{-j}/4$. These limits sum to one, proving vanishing total variation by first taking finite rectangles. At 256 sites the finite upper bound is below 0.013. Any equal-prior decision rule therefore succeeds with probability at most $(1+0.013)/2$.

## Which rule spreads?

Give a site one baseline unit of reproductive weight and one extra if its carrier can return with contacts fixed. Charge a restrictive site $c$ units for maintaining its gate, with $0<c<1$. No circuit count, tag or agreement enters the return. This payoff and the closing of contacts are assumptions. In particular the fee is a reproductive debit, with no conversion to joules asserted.

Group a population with permissive frequency $p$ in two ways. A fraction $r$ of groups is clonal, drawing a single type with its population probability. The rest have the common mixed composition $p$, using integer counts with $p$ fixed in $(0,1)$ or converging to it. The type marginal agrees in both arrangements. Weight each site's descendants by the return above. Keep rule inheritance faithful. The restrictive type gains share exactly when its mean weight exceeds its rival's.

In mixed groups its limiting disadvantage is $c$. In clonal groups its advantage tends to $1/3-c$. The limiting difference is consequently

$$\Delta=r/3-c.$$

For strict inequalities, selection favours restriction for large enough groups exactly on the $r>3c$ side. At equality the limit alone gives no sign. With $c=1/6$, half of each type and 256 sites, the exact finite crossover lies between 0.49719 and 0.49720. Under the same assembly rules the restrictive type loses about 0.16154 units in mixed groups and gains about 0.16336 in clonal ones. This is a one-generation calculation. It gives no fixation theorem at rare frequencies. With a single permissive mutant the exchange graph stays the same and the mutant saves the fee under uniform seed assignment.

The gate can evolve in this model because it preserves access to a carrier. Increased probability of a spanning count is a consequence. Neither the equilibrium law nor this reproductive comparison derives the lifetime, mixing, release of usable energy, or the source of the selection arrow. No simulation of a threat is assumed or proved.

## Checks and boundaries

Run with Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in the Lean environment. The Python check uses only the standard library.

```sh
lake env lean -j1 -DwarningAsError=true KitSeal.lean
python3 -B kit_seal.py
```

The 14 Lean statements check equal-height swap balance, immobility and arc bounds, a run deficit bound, the limiting rank-one contraction identity, the insertion product, triangular sums and mean, a coupling inequality, and selection algebra. The reachable-class proof, counting decomposition, asymptotics and connection to reproductive returns are written arguments. Lean does not verify the whole chain.

The Python check independently explores the untagged state graph for 30 assignments through five sites, counting 76,882 reachable tuples across the cases. It compares the joint counts of seeded circuits, detached full and empty sites and detached permissive sites with the formula, using tag multiplicities. It also checks the snapshot bound against direct enumeration there. The larger computations use integer transfer matrices and rational probabilities. The 256-site calculation does not enumerate the full graph.
