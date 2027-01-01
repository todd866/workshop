# Can a reversible population produce the same pulses while its private dynamics change?

[Lean lemmas](KitContour.lean) · [Exact counts and trajectory replay](kit_contour.py) · [Earlier contact model](https://github.com/todd866/workshop/blob/930acf5425ef20e9c8dc60065d6297f97dc8d172/checks/carrier-lifetimes/KIT_TRAP.md) · [Earlier selection model](https://github.com/todd866/workshop/blob/930acf5425ef20e9c8dc60065d6297f97dc8d172/checks/carrier-lifetimes/KIT_TAG.md)

**Three sites generate 385 different histories of packet labels while repeating exactly the same sequence of 492 pulses.** The carrier follows a local turning rule. No fresh random choices, external ticks or appointed leader are needed. Changing the private phase at a site changes which packet it sends first.

A second result concerns competition. Give a site one unit of credit whenever the carrier arrives at its full store. That local event certifies that every member of the current circuit has completed two deposits. The circuit may contain just one site. Nobody pays for the number of participants, agreement of counts or global topology.

Allowing a second label per packet costs each specialist a maintenance fee. For large groups, the gross gain from changing one site vanishes uniformly in the other sites' types. The gross gain per site from changing the whole group approaches **one quarter** in the units below. With the specified fee a specialist loses in every mixed group, yet specialists spread from any positive frequency when half the groups are clonal.

The pulse is a reversible event. Copying and comparing groups still requires an additional population law.

## How to follow a carrier without a scheduler

Each of $n\ge2$ sites has an inlet, an outlet and a stack for two packets. Initially all contacts are open, the stacks are empty and a single carrier is present. An ordinary site has $q_i=1$ possible label for a deposited packet. A specialist has $q_i=2$. Treat labels as equal-energy alternatives. Permitted edges of the configuration graph are as follows.

* A carrier at a site with space may push one packet there and follow its outlet. If unbound, its outlet binds to any vacant inlet, including its own. Each label and destination gives a distinct port.
* The carrier may retrace the incoming link, popping the source's actual top packet and releasing the link if the source empties.
* When the carrier is isolated it can move along an edge of any fixed undirected tree connecting the possible empty starts. In the replay this tree is a path. This gives access to all starts without resetting the state.

As in the earlier contact model, the occupied links form a path or one closed loop. Only the unoccupied sites and the initial site have vacant inlets along an open run. Extending the path therefore adds a new site or closes it at the start. Inside a loop the only pushes follow existing links. An isolated carrier is possible only at an empty start. Every nonempty configuration has **exactly one pop**. Repeated pops reach a unique empty start. This proves the packet edges form a forest, and the empty moves connect its roots into a tree. Write $Z$ for its vertex count, excluding rotor and direction registers.

The carrier remembers the port it arrived through. At each vertex take the next port in a cyclic order and cross that edge. At an empty start use a fixed cyclic order of the available ports. Elsewhere put the pop first, followed by the pushes in any fixed order, with one modification.

When the current site $i$ has height one, its outlet is bound. Order its two possible pushes by the parity of its private rotor $p_i$ if it is a specialist. On departure by the pop at such a vertex, advance $p_i$ by one modulo $b_i$. The ordinary site may carry the same rotor. Its single label gives the rotor no control over branch order.

This rule is invertible. Given the exit, first undo the rotor increment if the exit was the pop at height one, then find the previous port in the restored cyclic order. Edge travel reverses by exchanging its endpoints. The direction of the turning rule is supplied. To implement both senses with reversal symmetry, carry a sign selecting the permutation $F$ on incoming edges and phases or its inverse. Flipping that sign conjugates the resulting map to its inverse. All counts below use the forward convention. Reversing a completed path reverses its sequence of visits.

## Why the tour closes while the rotors keep changing

On entering a nonempty vertex from its parent, the carrier visits each child subtree in turn and then returns to the parent. The key is that the controlling site's rotor stays fixed throughout those excursions. Each child push at height one fills that site. Until that push is undone, no descendant can update that site's rotor, which requires height one. At the vertex itself the rotor advances only on final exit. This proves the assertion by induction from leaves. With arbitrary phase-dependent reordering in the middle of a visit, the argument would fail.

Collapse the completed excursions at empty starts. The remaining cyclic successor walk on the empty tree uses every edge once each way. For example, attach a leaf to a smaller tree and the turn through its new port merely inserts a trip out and back. Hence starting at any chosen incoming empty-tree edge, the first return to that oriented edge takes exactly $2(Z-1)$ moves. It traverses every directed edge once. The chosen edge is used for analysis only. The sites never test for it.

This is a finite deterministic trajectory. It samples each vertex in proportion to its degree. As a check, if $S$ sums total packet depths over all vertices, mean depth along the tour is $(2S-(Z-n))/(2(Z-1))$. Each nonroot packet edge contributes the child's depth and one less. The empty links contribute zero. Using a uniform vertex average would change the calculation.

At a loop of length $m$ with $j$ packets, the first $j\bmod m$ sites in visit order carry one more packet than the rest. The carrier sits at the next site, whose height is $\lfloor j/m\rfloor$. This is two exactly when $j=2m$. On an open path the carrier's site is empty. Thus the pulse is detectable at a single site and occurs exactly once at each full leaf. It is also the turning point where the next move must undo a deposit. A one-site self-loop produces a pulse too. Neither loop size nor an irreversible record can be inferred from that test alone.

## How much private motion survives?

Let $a_i$ count vertices with carrier at site $i$ and that site's height one. Each contributes one final pop. Thus a return translates the joint phase vector by $(a_i\bmod b_i)_i$. Each $a_i$ is positive by the one-site loop. Choose pairwise coprime $b_i$ with $\gcd(a_i,b_i)=1$. The Chinese remainder theorem then gives **all** $\prod_i b_i$ phase assignments at the same reference edge along one orbit. For instance distinct primes larger than all the increments suffice. For fixed $n$ these are finite periodic registers. Coprimality supplies a long orbit and does not imply independent random motion. Taking all periods to divide their increments freezes the phases at returns.

Changing the order of two labels only interchanges subtrees with identical unlabelled structure. The contact and height rules ignore all tags. Inductively, the whole unlabelled traversal is unchanged at each return, including the sites and sizes of all pulses. For tag-independent flight times determined by the unlabelled transitions the timings repeat too. In the all-specialist case each site has a genuine choice of first label, so varying rotor parities independently at the reference edge gives at least $2^n$ different labelled trajectories. The first height-one excursion at each site reveals that choice. This score will not distinguish a fixed order of both labels from a rotor-driven order. Selection here favours access to alternative labels, and gives no separate advantage to the rotors themselves.

For three specialists the tree has 945 vertices and 1,888 directed moves. Each $a_i=138$. With periods 5, 7 and 11 the replay checks all 385 returns, a total of 726,880 moves. Each tour has 492 pulses, of which 384 involve all three sites. The same list of receiving sites and circuit sizes accompanies 385 distinct ordered lists of stacks at the pulses. This uses a reduced observation. A reader who keeps the tags can distinguish the histories.

## How selection acts on local returns

Let $L_i$ count leaves paying site $i$. Use the rate $R_i=n L_i/[2(Z-1)]$ for unit-duration moves. The factor $n$ reports credits per site per $n$ moves of a single carrier. Equivalently divide all rates, the baseline and the fee by $n$ to use individual moves. Nobody counts to $n$ in the walk. The fitness rule supplies $1+R_i$ less a fee $c=3/40$ for specialists. No packet is consumed by reading a pulse. Credit is a reproductive accounting assumption. It is not energy extracted from an isolated cycle.

For a focal site with $d$ specialist neighbours let $B_d$ be its extra gross rate if it switches from ordinary to specialist. Let $G$ be the clonal specialist rate minus the clonal ordinary rate. Within a group of fixed composition, compare two different members instead. The following values are rounded for display.

| Sites | Ordinary clone | Specialist clone | $G$ | Largest $B_d$ | Largest specialist advantage inside a mixed group before fees |
|---:|---:|---:|---:|---:|---:|
| 8 | 0.05556 | 0.25031 | 0.19476 | 0.04468 | 0.02203 |
| 16 | 0.02941 | 0.25000 | 0.22059 | 0.02465 | 0.01127 |
| 32 | 0.01515 | 0.25000 | 0.23485 | 0.01296 | 0.00573 |
| 64 | 0.00769 | 0.25000 | 0.24231 | 0.00665 | 0.00290 |

Use a deterministic infinite population. With probability $r$ a group is clonal, otherwise its members are drawn independently at specialist prevalence $p$. Each individual's type is copied proportionally to its return. For each interior $p$, comparing the two expected fitnesses gives the sign of the change in share. Their difference is

$$rG+(1-r)\mathbb E[B_d]-c,\qquad d\sim\mathrm{Binomial}(n-1,p).$$

For $n=8,12,16,24,32,48,64$ the verifier checks all compositions. It finds $0\le B_d<1/20$, within-group gross advantage below $1/40$, and $G>19/100$. Thus random groups select against specialists. At $r=1/2$ they spread to fixation despite losing within every mixed group. These signs are strict with frequency-independent margins. Bounded positive fitness then gives uniform geometric growth or decline of the odds. The initial type must already be present.

### Unequal local speeds

Assign each directed flight a duration between 1 and 1.01 in arbitrary units, possibly depending on private phase. Require a matching duration on the reversed physical trajectory if elapsed time is to reverse exactly. No update needs to read a global clock. Along complete tours the rate of any site lies between $R_i/1.01$ and $R_i$. For the finite rotor model any fixed state-dependent duration law has a periodic long-run mean. Since $R_i<3/2$ as shown below, every individual rate loses at most $3/200$. A difference of rates changes by at most the same amount because both errors have the same sign.

Consequently random grouping gives a specialist disadvantage of at least $1/100$, and half clonal grouping gives an advantage of at least $1/200$, for the listed sizes. The within-group loss also survives. Comparing long-run returns supplies a time measure even though there is no simultaneous update. In particular $2(Z-1)$ can be enormous. This result gives no rapid founding time.

## Counting and the large-group bound

For $m$ distinct visited sites there are $n!/(n-m)!$ ordered words, including all starts. The stack heights in word order are either $m-1$ ones and a zero on an open path, or $i$ twos followed by $m-i$ ones on a loop for $0\le i\le m$. Outside the word all heights are zero. Each height assignment has multiplicity $\prod_j q_j^{x_j}$ where $x_j$ is the height at site $j$. In the full case $i=m$, the receiving site is the first in the word. The script marks the focal position, sums the coefficient of $z^d$ in $(1+z)^u(1+2z)^v(1+4z)^w$ over other positions of heights zero, one and two counted by $u,v,w$, then divides by $n\binom{n-1}d$ for symmetry. A pulse uses only the first position.

**Clonal limit.** Write $L=\sum_i L_i$. With one label, $L/n!=\sum_{\ell=0}^{n-1}1/\ell!$ and $Z/n!=\sum_{\ell=0}^{n-1}(n-\ell+2)/\ell!$. Thus $L/[2(Z-1)]$ tends to zero. With two labels, divide both totals by $n!4^n$. The leaf total tends to $\exp(1/4)$, and the vertex total to $2\exp(1/4)$ because for $m=n-\ell$ the sum of multiplicities per word is $2^{m-1}+\sum_{i=0}^m 2^{m+i}$. The normalized terms are bounded by $3/\ell!$. By symmetry this gives $G\to1/4$. The fraction of pulses involving all sites tends to $1/e$ and $\exp(-1/4)$ respectively. In particular, the rate of *spanning* pulses per move tends to zero and $\exp(-1/4)/4$ respectively.

**Uniform unilateral bound.** Fix $s$ specialists and put $A_s=n!4^s$. Let $N=Z-1$. A full-length loop with its first $i$ members doubled contributes normalized weight one whenever all specialists are in its first $i$ positions. Averaged over permutations and summed over $i=0,\ldots,n$, this gives $N\ge A_s(n+1)/(s+1)$. Indeed, the $s+1$ gaps separating ordered marked positions have the same expected number of cuts. Counting full leaves with one specified first member and allowing any omitted suffix gives $L_i\le e A_s/n$. Hence $R_i\le e(s+1)/(2(n+1))<3/2$.

Now hold $d$ specialist neighbours fixed and write $a,b$ for $N$ before and after the focal switch. The focal leaf count quadruples. The denominator reweights each packet configuration by 1, 2 or 4, and subtracting one can be done by omitting a single fixed empty state. Therefore

$$B_d=R_i^{\rm new}\frac{4a-b}{4a}\ge0.$$

To bound $4a-b$, only configurations where the focal site is short of two can contribute, at most three times their old weight. For each omitted count $\ell$, average over full random permutations, ignoring the final $\ell$ positions. This exactly generates ordered words with factor $n!/\ell!$. For loops extend the sum of prefix lengths to $0,\ldots,n$ for an upper bound. If $h$ of the $d+1$ marked sites (including the focal site) are outside a prefix, the chance the focal site is outside is $h/(d+1)$. In that case the normalized old weight is at most $2^{-(h-1)}$ for $h\ge1$. The mean number of cuts with each $h$ is $(n+1)/(d+2)$ by the gap argument. Summing $h2^{-(h-1)}$ gives four. The one open path adds at most $2^{-d}\le2(n+1)/[(d+1)(d+2)]$. Thus

$$0\le4a-b\le\frac{18 e A_d(n+1)}{(d+1)(d+2)}
\le\frac{18 e a}{d+2},\qquad
0\le B_d\le\frac{9 e^2}{4(n+1)}.$$

For two members of the *same* mixed group, swapping their names pairs all full leaves containing both. A remaining leaf paying the specialist must omit the ordinary member. With $\ell$ omissions, the fraction of words starting at that specialist and missing the other site is $\ell/[n(n-1)]$. Summing $\ell/\ell!$ bounds their gross rate difference from above by $e/[2(n-1)]$, since $N\ge A_s$. This suffices to prove a net within-group disadvantage at large $n$.

It follows that the specialist's net advantage converges uniformly in prevalence to $r/4-c$ at unit durations. The limiting threshold is $r=0.30$ at this fee. The limit alone does not determine the sign at equality. The strict inequalities for $r=0$ and $r=1/2$ also survive the stated duration variation for all sufficiently large groups.

## Verification and limits

Use Python 3.11 or later with the standard library and Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 -B kit_contour.py
lake env lean -j1 -DwarningAsError=true KitContour.lean
```

The script enumerates actual stacks and contacts for every type assignment on two through four sites, checking 221,608 moves and inverses over two initial phase settings. It compares individual pulse counts with a separate coefficient recurrence. It also replays the 385-return example and checks the stated finite selection margins with rational arithmetic.

Twelve Lean statements check the local inverse, pulse arithmetic, a subtree permutation step, invariance of summed increments, modular cancellation, response identities, scalar bounds and the share comparison. The global tree argument, equivalence between the local walk and the tour, counting estimates, rotor coverage and population limits use written proofs. The 385 histories are a computational check. The model supplies a single mobile carrier, cyclic ordering of ports, access to vacant inlets, reversible local memory and a particular way of translating event rates into offspring. It derives neither the physical origin of that machinery nor irreversible registration. A closed reversible walk can run back through every pulse.
