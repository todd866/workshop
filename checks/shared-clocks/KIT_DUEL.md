# Can one extra packet reverse the direction of selection for a shared count?

[Lean implications](KitDuel.lean) · [Exact bounds and controls](kit_duel.py) · [First-passage calculation](kit_duel.cpp) · [Earlier lifetime model](../carrier-lifetimes/KIT_HARVEST.md)

Two groups of seven sites compete for one vacant place. Each site can store two packets. The first group to accumulate the required stock seeds the vacancy. A uniformly sampled packet from the winning stock transmits the type of the site that stored it. **No deadline, extra fee, or reward for matching counts enters the contest.**

| Stock needed | Smallest loop that can win | Probability an all-specialist group beats an ordinary group | Outcome when half the groups are clonal |
|---:|---:|---:|---|
| 12 | 6 sites | 60.621% to 60.622% | Specialists spread to fixation |
| 13 | 7 sites | 44.027% to 44.028% | Specialists disappear |

The last column applies at every strictly interior starting frequency under the population rule below. Specialists still contribute more than their share of the winning packets **on average within winning groups** in both contests. At thirteen the advantage between groups points the other way and outweighs it. A group cannot win at thirteen unless all seven have joined one loop and their counts agree to within one packet.

## What is supplied and what forms

Use the reciprocal [contact model](../carrier-lifetimes/KIT_TRAP.md) with [empty-carrier diffusion](../carrier-lifetimes/KIT_TAG.md). A site has one inlet, one outlet and a stack of capacity two. An ordinary site can label a packet one way and a specialist two ways. Start empty with the carrier uniformly placed. No contacts are preset.

* A forward move stores a packet and follows the outlet. If free, the outlet binds any vacant inlet, including its own if available. Every possible labelled choice has unit rate.
* The carrier can retreat on the incoming edge at unit rate. This pops the source's last packet and releases the edge if the stack empties. An empty carrier arrangement permits diffusion to each other site at rate $1/12$.
* The two walks are independent before the first threshold crossing. A group never consults the other group’s clock. Equivalently, assign each group rate 16 for opportunities, spend the unused rate on holding, and choose the next group by a fair coin. Only relative rates matter. Finite reachability and reciprocal edges imply almost sure completion. Continuous waiting laws exclude ties.

The occupied edges always form one path or one cycle. A path has at most six packets. A cycle of length $m$ stores at most $2m$ and the stacks differ by at most one, as shown in [the path argument](../carrier-lifetimes/KIT_TRAP.md). At thirteen, six sites hold two and the seventh holds one. If $d$ sites are specialists and $I$ indicates that the short stack belongs to one, the difference between the specialist fraction among winning packets and among winning sites is $(d-7I)/91$. Either sign can occur on an individual path.

A six-site cycle can reach twelve without ever contacting the seventh site. At thirteen it has to release contacts to recruit again. A second label makes forward motion easier on *both* large and small cycles. The difference in win probabilities comes from the full first-passage calculation, not from capacity alone.

**Control with contacts fixed.** Prewire each group into a spanning ring, retain it when stacks empty, and keep the packet rules. Before hitting the target the total moves up at rate $q$ and down at rate one when positive in a homogeneous group with $q$ labels. Couple the two counts with common forward and reverse proposals and extra specialist forward proposals. The specialist count never falls below the ordinary count up to absorption, with strict hitting-time advantage on a set of positive probability. Against an independent ordinary rival this implies win probability strictly above half for either target, by integrating its strictly decreasing survival function. The reversal needs more than different processing speeds.

## From pairwise races to a population law

Each group independently draws seven templates from a population with specialist share $p$. With probability $r$ it copies one uniformly chosen template to all sites. Otherwise it uses the seven draws directly. Refill the population from independent winners and repeat. These are infinite-population expected frequencies per turnover. No common physical generation time is derived.

Write $X,Y$ for the fractions of specialists in the founder groups, $W$ for that fraction among the sites in the winner, and $A$ for that fraction among the winner's stored packets. The next frequency is $F(p,r)=\mathbb E A$. The Price decomposition here is
$$
F-p=\underbrace{\mathbb E[W-(X+Y)/2]}_{\text{between groups}}
+\underbrace{\mathbb E[A-W]}_{\text{within winners}} .
$$
With thirteen packets and $r=1/2$, the within term is strictly positive and $F-p<-0.029p(1-p)$ throughout $0<p<1$. With twelve packets, $F-p>0.05p(1-p)$ for every $r\in[0,1]$. The within term is positive for $r<1$ and vanishes for pure clones.

At thirteen, a separate transition occurs with assortment. For the constant-rate model the critical clonal probability lies in **$(0.33346,0.33352)$**. It differs from $1/3$. Below that threshold every interior frequency converges to a unique interior equilibrium. With random assembly ($r=0$) it lies in $(0.374624,0.374627)$. At or above the threshold all interior frequencies converge to zero. These are enclosures for this particular model and competition rule.

## How the signs are certified

### 1. Work with the ordered types on the route

Store the word of types in visit order, length $m$, and height $i$ above the open path. Total stock is $m-1+i$. Height zero permits extension to each unused site, with multiplicities determined by unused types, or closure to the starting site. A positive height permits a pop and, below $m+1$, a push by the source at position $(i-1)\bmod m$ counting from zero. An empty configuration can change its starting type by diffusion. A stored label's value never changes these rates. At absorption the sources are the first $k$ letters of the word repeated twice, for stock target $k$.

The Python check reconstructs a labelled representative of each of 3,058 transient rows for twelve and 3,314 for thirteen. It compares every projected transition and terminal packet count with the original [local move generator](kit_trap.py). Relabelling identical sites and changing tag values preserve aggregate transition counts. The two thresholds cover all eight compositions per group.

### 2. Bound a race by counting paths

For composition $d$, let $s_d(i)$ denote survival after $i$ local opportunities, $h_d(i)$ completion on the next one, and $a_d(i),b_d(i)$ the parts of that completion probability giving a specialist and ordinary packet respectively. For a fixed pair of compositions $d,e$, the probability the first group wins and contributes a specialist is
$$
A_{de}=\sum_{i,j\ge0}\binom{i+j}{i}2^{-(i+j+1)}a_d(i)s_e(j).
$$
The factor counts the interleavings before the next coin selects the first group. Replacing $a$ by $b$ gives $B_{de}$ and by $h$ gives $P_{de}$, the win probability. Separate first-passage walks suffice. No independence between a winner's type contribution and its finishing time is assumed.

The C++ checker retains $0\le i,j<64000$ and $|i-j|\le1200$. Its Pascal recursion drops paths leaving the band even if they could return. All discarded terms are nonnegative. Every probability is rounded **down**, with denominator $2^{50}$. Local transition weights have denominator 192. The largest packet numerator is bounded by $14\cdot192\cdot2^{50}<2^{64}$. Sums of products are at most $100000\cdot2^{100}<2^{117}$ and use unsigned 128-bit integers. The four exact packet probabilities sum to one. Their lower bounds therefore leave a rigorous error budget
$$
E=1-\underline A_{de}-\underline B_{de}-\underline A_{ed}-\underline B_{ed}.
$$
Both the total newborn error and the error in the winning group fraction lie between zero and $E$, since each lower win probability dominates the sum of its two packet bounds. The difference of the two errors is in $[-E,E]$. The largest $E$ is below $10^{-7}$ in the constant-rate calculation. The code also checks an intentionally short run leaves substantial uncertainty and the one-packet control encloses the exact $2/3$ homogeneous result.

### 3. Cover every frequency and clonal probability

Condition on $j$ specialist templates among all fourteen draws. The first group receives $l$ with probability $\binom7l\binom7{j-l}/\binom{14}j$. Given $l$, the group's final specialist count is $l$ under direct assembly, and either seven or zero under cloning, with probabilities $l/7$ and $1-l/7$. Thus its expected share is $l/7$. Conditional on $j$ the expected average founder share is $j/14$. These weights give exact rational intervals for each conditional Price term. In particular, if $c_j=\mathbb E[A\mid j]-j/14$, then $c_0=c_{14}=0$ and
$$
G(p,r)=\frac{F(p,r)-p}{p(1-p)}
=\sum_{j=1}^{13} \binom{12}{j-1}p^{j-1}(1-p)^{13-j}
\frac{182 c_j}{j(14-j)}.
$$
The right side defines $G$ at the endpoints. Each normalized coefficient is quadratic in $r$. On any interval take its endpoint values and twice its midpoint value minus half the sum of its endpoints as the three Bernstein coefficients. The verifier combines the intervals outwards, including in subtraction. Nonnegative Bernstein weights sum to one. The derivative of a degree-$m$ Bernstein polynomial has coefficients $m$ times successive differences, by differentiating the basis.

The exact inequalities checked in [certify](kit_duel.py) imply the following.

* The coefficients of $F$ strictly increase with template count, so $F$ increases with $p$. The within coefficients for the first two clonal Bernstein basis functions are positive at every interior template count. The last is exactly zero because both groups are clones.
* For twelve the normalized coefficients exceed $0.05$. For thirteen they decrease strictly with $r$. For $0\le r\le1/2$ they also decrease strictly in $j$, and the last is negative. At $r=1/2$ even the largest is below $-0.029$.
* For thirteen the first normalized coefficient crosses zero in the stated clonal interval. In fact it is affine, since with a single specialist template the opposite group is ordinary. It equals $(1-r)(14A_{1,0}-1)+r(2P_{7,0}-1)$. At the crossing $G$ is negative throughout the interior. Before the crossing, $G$ passes through zero exactly once as $p$ increases. Strict increase of $F$ prevents overshooting the fixed point. Monotonicity and continuity then give convergence. The random-assembly bracket uses rational bisection.

### 4. Allow small private phase effects

Give each site an arbitrary finite ring of at least three phases and its own reciprocal gate in $[1-10^{-12},1]$. Use the [private rotations and restored-phase rule](../carrier-lifetimes/KIT_TRAP.md). Each retained packet move keeps at least $1-10^{-12}$ of its probability. A rotation counts as a hold in the projected word and the total projected holding probability cannot decrease. Along any retained interleaving there are at most 128,000 proposals. Multiplying every lower bound by $1-128000\cdot10^{-12}$ therefore gives a bound uniform over initial phases and allowed gate functions. It is enough to condition successively on the projected past. It would be incorrect to condition on future rotations.

For the population result the preparation law at a given composition must remain fixed as $p,r$ vary, including the allocation of phase rules to sites. With this perturbation the same signs and clonal bracket survive, and the random-assembly interval widens to $(0.37461,0.37464)$. This small tolerance says nothing about strong entrainment. The rotations preserve many possible internal phases, even though the order of packet counts is restrictive.

## What remains open

This calculation replaces a supplied lifetime with first arrival at a resource threshold. It supplies the threshold, the number of sites, one mobile carrier per group, access to vacant inlets, a rate law and the empty preparation. The packet moves have reverses. Sampling a parent, starting a new group and discarding unsuccessful trials are external. A shared count can run backwards and the comparison still assumes event succession. It does not explain the origin of physical time. The particular percentages were found by exploring this model and have no proposed universal status.

## Reproduction

Use Python 3.11 or newer, a C++17 compiler supporting unsigned 128-bit integers, and the companion [kit_trap.py](kit_trap.py). Keep assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined kit_duel.cpp -o /tmp/kit_duel
python3 -B kit_duel.py /tmp/kit_duel
```

[KitDuel.lean](KitDuel.lean) checks 16 implications including capacity, the Price identity, interval and phase bounds, the sign conflict, the rare-type crossing formula in abstract form and the fixed-ring order comparison. Run `lake env lean -j1 -DwarningAsError=true /path/to/KitDuel.lean` with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The first-passage reduction, probability calculations, polynomial interpretation and convergence proofs are outside Lean.
