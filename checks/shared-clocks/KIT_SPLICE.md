# Can two mobile carriers select a shared count by exchanging connections?

[Lean](KitSplice.lean) · [Exact checks](kit_splice.py) · [One carrier](../carrier-walk/README.md) · [An alternative contest](KIT_DUEL.md)

Two sites can both gain by connecting their circuits and still disagree about whether it is worth doing. A fee that vanishes as the population grows can almost certainly strand one site. **Let just the two negotiating sites divide their combined gain and every connected meeting schedule succeeds.** The reward is expected stored supply. It contains no term for alignment.

The resulting common count is local, bounded and reversible. It can retreat. Even perfect agreement of the counts leaves every combination of private phases available.

## What moves?

Take $n\ge4$ sites. Each has one outlet and one inlet. A permutation connects the outlets to inlets, initially one self-loop per site for the assembly experiment. Write $p(i)$ for the predecessor of $i$. Put two carriers down independently and uniformly with replacement. Their initial multiplicities are $q_i$. They can share a site and have no individual labels. Each site has $K\ge3$ packets, of which $x_i$ have moved to its output, initially zero. Its current carrier supply is

$$c_i=q_i+x_{p(i)}-x_i.$$

A forward move sends one carrier to the successor and increases $x_i$ by one. It requires a carrier at $i$ and space at the output. Its inverse takes one carrier from the successor and returns one output packet. This includes self-loops, which still require a carrier. Multiplicity affects availability only. Give each enabled move and its inverse equal positive rates, one rate per edge in configuration space. Alternatively work just with the undirected move graph for the reachability statements.

A site may also have a private phase on a ring of $b_i\ge3$ states. Let independent symmetric steps in either direction have arbitrary site-specific positive rates. On a forward packet move advance that site's phase at rate $g_i(\theta_i)>0$. The inverse restores the phase and uses the rate at that restored value. Two identical storage vectors can then have different next-move rates. At every reachable vector the entire product of $\prod_i b_i$ phase choices is accessible. These are reversible phase walks. No assumption of sustained oscillation or of deterministic Hamiltonian dynamics is needed.

## Where the common count comes from

On a circuit with $r$ carriers, sum $x_i-x_{p(i)}\le q_i$ along a simple arc in either direction around the circuit, using complementary directed arcs for the two inequalities. Thus $|x_i-x_j|\le r$ on every path. A spanning circuit gives every site a local indication of every other site's count within two. For a nontrivial circuit this can be sharp if both carriers start at one site. Two separate seeded circuits can attain offsets $K$ and zero. Unseeded circuits are frozen at zero, even though the static inequalities alone permit nonzero constant offsets.

On a seeded circuit **every** integer vector $y$ with $0\le y_i\le K$ and nonnegative carrier supply is reachable. Build it from zero by increasing only unfinished coordinates. If an unfinished site has no carrier then its predecessor must also be unfinished by feasibility of $y$. If all unfinished sites stall, traversing the circuit shows every site is stalled, contradicting $r>0$. Each step reduces the remaining sum by one. This proves reachability and includes the all-full vector. The reverse moves preserve feasibility.

## What each site gains

The finite continuous-time chain on this reachable class has uniform stationary weights by symmetry. This is a statement about mean storage, with zero stationary current. There is no claim of work extraction. The private phase factor cancels.

Condition on a circuit of size $s$ receiving $r>0$ carriers. Reflect its vertices by an involution $\sigma$ with $p\sigma p=\sigma$. Pair the placement and the storage vector with

$$q'_i=q_{\sigma(i)},\qquad x'_i=K-x_{p(\sigma(i))}.$$

This preserves the bounds and maps $c_i$ to $c_{\sigma(i)}$ in the reflected configuration. Applying it twice restores the original pair. Choose the reflection so $p\sigma$ fixes the particular site whose storage we read. In cyclic indices with $p(i)=i-1$, use $\sigma(j)=2i+1-j$ for that site $i$. Its two readings sum to $K$. The two placements have equal probabilities and equally many feasible vectors. **Normalize separately for each placement** before averaging. At fixed placement the site mean need not be $K/2$.

Thus the mean is $K/2$ conditional on a hit, and zero on a miss. For two independent placements the site value in a size-$s$ circuit is

$$U(s)=\frac K2\left[1-(1-s/n)^2\right]=\frac K{2n^2}u(s),\qquad u(s)=n^2-(n-s)^2.$$

For $m$ independent placements replace the exponent 2 by $m$ and the count bound by $m$. As a control, put exactly one carrier at every site. Reflection then preserves the placement and every topology gives $K/2$ at each site. Reversibility by itself supplies no incentive to merge.

## Two ways to pay for a connection

Compare wirings across freshly prepared trials by their expected stationary values. Swap the destinations of the outlets at two sites. Following the two cut arcs shows that different circuits become one, whereas one circuit splits into two. This proposal is an involution. Accepting only beneficial proposals imposes a separate direction on wiring changes.

In units of $K/(2n^2)$ the gain at an endpoint on an $a$-site loop meeting a $b$-site loop is

$$u(a+b)-u(a)=b[2(n-a-b)+b].$$

The partner interchanges $a,b$. Summing over all affected sites gives $ab[4n-3(a+b)]$. A split hurts both endpoints.

* **Free exchange.** Both gain exactly on mergers. Induction over meetings gives the connected components of the graph of proposals as the circuit partition, with initial loops contracted. The cyclic order can still depend on the schedule. Connectivity yields exactly $n-1$ accepted swaps from singletons. Disconnected proposals cannot join all the sites.
* **Separate fees.** Charge each endpoint two units ($K/n^2$) and demand strict improvement. When $a+b<n$ both gains are at least three. At the final merger the gains are $b^2,a^2$. A singleton is vetoed by the larger side, even though gross population gain $n(n-1)$ exceeds four. Adding one site at a time gets stuck. Building groups of sizes two and $n-2$ first succeeds. Append all remaining pairs to either schedule to get identical meeting sets.
* **Transferable gains.** Allow equal division of just the two gains before fees. Before the final merger both already exceed two. At the final merger $a^2+b^2\ge n^2/2\ge8$. Both can pay and profit. Splits still fail. The free-exchange connectivity conclusion is restored. This assumes enforceable transfers of expected value. The packet dynamics alone do not implement a contract.

In fact any fixed fee strictly between one and three in these units has the same three conclusions about separate vetoes, pooled gains and schedules. For fixed $n,K$, sufficiently long finite-time expected readings give the same decisions at fee two. There are finitely many placements and wirings, with convergence from empty on each reachable class. An error strictly below half a unit per site suffices. This gives no uniform mixing deadline in $n$ or guarantee for a noisy single trial.

## Why a holdout becomes likely

Start at singleton circuits on the complete meeting graph. Try pairs uniformly without replacement. Repeated independent sampling gives the same order of first appearances. Until only two circuits remain, the next merger picks two blocks of sizes $a,b$ with probability proportional to $ab$. Internal meetings do nothing. With separate fees the terminal success test is that both final blocks have size at least two. This gives an exact recursion on integer partitions.

| Sites | Separate fees, probability of one circuit | Pooled fees |
|---:|---:|---:|
| 4 | 0.200000 | 1 |
| 8 | 0.273374 | 1 |
| 16 | 0.185531 | 1 |
| 32 | 0.106723 | 1 |

**The separate-fee probability tends to zero.** Here is a direct argument. Assign independent uniform priorities to all unordered pairs. Examine the ordinary proposal graph at $p=3\log(n)/(4n)$. The isolated count $I$ has mean $M=n(1-p)^{n-1}=n^{1/4+o(1)}$ and variance at most $M+pM^2/(1-p)$ by counting pairs of isolated vertices. Hence $2\le I\le n^{1/3}$ with probability tending to one.

For $2\le k\le n/2$ the expected number of components of size $k$ is at most

$$\binom nk k^{k-1}p^{k-1}e^{-pk(n-k)}
\le \frac{[enp\exp(-p(n-k))]^k}{kp}.$$

A connected set needs a spanning tree. Root it at its smallest label and allow each other vertex any parent in the set. All external edges must be absent. Up to $n/4$ the bracket is $O((\log n)n^{-9/16})$, so the sum is $O((\log n)n^{-1/8})$. From $n/4$ to $n/2$ the bracket is $O((\log n)n^{-3/8})$ and the tail vanishes. With high probability the graph therefore consists of one large component and $I$ singletons. It has at least three blocks, so the fee process still agrees with it.

In the remaining uniform order, with $j$ singletons and one large block, the chance the next cross-block meeting pairs two singletons is at most $j/[2(n-j)]$. Up to the first such pairing or the final two blocks, summing gives $O(I^2/n)=o(1)$. With high probability the last merger therefore faces a singleton veto. The fee is small in physical units for fixed $K$, but exceeds the large side's even smaller marginal return.

## Selection among inherited circuits

Here is a separate experiment with copying and no rewiring. Start with equal mass on all labelled permutations. Each type reproduces proportionally to mean supply relative to $K/2$,

$$w=\sum_{s\text{ in cycle list}}(s/n)[1-(1-s/n)^2].$$

Repeated sizes count separately. Every merge increases this weight. Only one-loop types have weight one. Their initial fraction is $1/n$, and copying alone cannot create an absent type. In an infinite deterministic population after $t$ rounds the weights are proportional to $w^t$.

**If $t/n\to\alpha>0$ finite, the spanning share tends to $1-e^{-\alpha}$.** For a largest cycle of size $n-k>n/2$ there are $\binom nk(n-k-1)!k!$ permutations, a ratio $n/(n-k)$ to the spanning count. Put $z=k/n$. The deficit $1-w=(1-z)z^2+h$, where the other cycles contribute $z(1-z)^2\le h\le z$. Thus $|1-w-z|\le z^2$ and $1-w\ge z/4$. For fixed $k$ the ratio of weighted counts tends to $e^{-\alpha k}$, uniformly over the other cycles. For large $n$ it is bounded by $2e^{-\alpha k/8}$. Types with no cycle larger than half have $w\le3/4$ and contribute at most $n(3/4)^t$ relative to spanning types. Summing the dominated series and taking the reciprocal proves the limit. For $t=o(n)$ any fixed number of leading terms tend to one so the share vanishes. For $t/n\to\infty$ the same geometric bound gives share tending to one.

At $t=n$ exact enumeration gives shares 0.534854, 0.551465, 0.596738 and 0.618542 for 4, 8, 16 and 32 sites. This is selection on pre-existing variation. The meeting experiment instead creates new wiring. Neither experiment derives trial preparation, inheritance, forecasting or the arrow of time. A configuration graph needs no prescribed update sequence, but rates, sampling and adaptive decisions add structure. A shared storage count alone gives no autonomous clock that runs indefinitely.

## Reproduction and scope

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In that environment run

```sh
lake env lean -j1 -DwarningAsError=true KitSplice.lean
python3 -B kit_splice.py
```

The 21 Lean statements cover feasible forward moves and construction, the unseeded case, the simple-arc bound, reflection and finite pairing algebra, gain and veto inequalities, pooling and scalar selection bounds. The stationary law, the wiring and schedule arguments, random graph limit and copying limit are written proofs. The Python checks use exact rational or integer arithmetic before printing decimals. They cover 118 ordered placement cases with zero to two carriers and six fully supplied controls at capacity three, 672 directed phase transitions in one example, 118,004 swaps through seven sites and all 720 four-site orders (144 successes). Larger meeting probabilities use the partition recursion. The copying check counts permutations by cycle type.
