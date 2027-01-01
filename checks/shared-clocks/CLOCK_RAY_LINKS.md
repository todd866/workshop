# Can selection assemble a shared clock one connection at a time?

[Oscillator and mixer model](CLOCK_RAY_FLUX.md) · [Lean](RayLinks.lean) · [Exact checks](check_ray_links.py) · [Index](README.md)

**Every additional feedback link improves expected reproduction, yet a founder with no links has less than a $5.1\times10^{-25}$ chance of ever assembling all nine through the stipulated birth changes.** The reason is demographic. Every intermediate form produces fewer than one child on average.

Two partly equipped groups have another option. They can exchange what they already have. One reversible redistribution before their first contact raises their probability of indefinite survival by a factor exceeding 50,000 in this constructed model. Two exchange rules that agree on every one-, two- and three-position distribution give survival probabilities separated by more than a factor of 100.

## What is competing?

Keep nine mutable triples, 32 labelled phase outputs and the mixer of RayFlux. A common event occurs when the complementary outputs jointly power a transmission. A triple with conflicting frequencies gets more power at its other output. Feeding this back locally makes that triple more likely to rearrange. Pooling the power spreads the chance of rearrangement equally. The receiver learns the oscillator wiring at a clear handoff.

Replace the fixed routing fraction by nine heritable binary selectors. Each controls one ninth of **every** triple's common output. A local selector routes its slice back to its sources. A pooled selector redistributes its slice uniformly. For $k$ local selectors, the probability that triple $b$ changes next is therefore

$$\frac{k}{9}\frac{q_b}{\sum_i q_i}+\left(1-\frac{k}{9}\right)\frac19.$$

The selectors are distinct from the oscillator assignments. They remain fixed within each lifetime. Their hardware, accessibility at birth and baseline copying are supplied. No score rewards a common period or phase. All claims below start from a clear oscillator wiring, with arbitrary selector counts.

### What a link costs

As in RayFlux, the first contact is compulsory. Each contact retains memory with probability $0.99$. Keep the same pilot, energy margins, launch cost interval $[41.53,41.58]$ and two independent bids. Use a maximum of **640 contacts** in place of 320. Let $S_0=14560/31$ and let $F$ denote useful power in energy units per load. At launch, divide the undiverted budget of each bid into nine equal shares $L=239F/2250$, where $43<L<44$. Each local selector pays $c=3.5$ from its own share for its feedback connection. Pool the remainders for that bid. This prices maintenance per bid, with no additional contact-dependent upkeep.

Each bid faces a uniform independent barrier on $[0,S_0]$. Conditional on a clear launch, mean births are $2(9L-kc)/S_0$. The resulting bounds include the probability of reaching that launch before attrition or expiry.

| Local selectors | Lower mean births | Upper mean births |
|---:|---:|---:|
| 0 | 0.4257 | 0.4291 |
| 1 | 0.5003 | 0.5081 |
| 2 | 0.5762 | 0.5889 |
| 3 | 0.6514 | 0.6689 |
| 4 | 0.7239 | 0.7458 |
| 5 | 0.7921 | 0.8177 |
| 6 | 0.8549 | 0.8833 |
| 7 | 0.9115 | 0.9420 |
| 8 | 0.9617 | 0.9933 |
| 9 | 1.0054 | 1.0375 |

### How the table is checked

Use the two counts $(i,j)$ of single and triple ties and the continuation inequalities in [RayFlux](CLOCK_RAY_FLUX.md). Substitute the exact fraction $k/9$. For each of the 54 nonterminal states, check all eight corners of the three energy intervals. After multiplying by positive total energy the gap is affine separately in each class energy. Thus the corner bounds apply to the whole box. The discounted first-step inequalities iterate along the actual walk even when a class mean depends on the detailed wiring.

There are 20 tables of bounds in millionths, giving $20\cdot54\cdot8=8640$ corner checks. For a table $V$ the start bound is $99(2V(1,0)+V(0,1))/(300\cdot10^6)$. Subtract 0.0017 from the lower return bound since $0.99^{640}<0.0017$. The conditional work bounds are $1.651-7k/S_0$ and $1.652-7k/S_0$. These give the outward rounded table. The cost and the contact allowance matter. No universal optimum of nine is claimed.

## Within-group loss and between-group gain

After a successful bid the child starts with the transmitted clear wiring. Independently for each birth, change the copied selector pattern by one of two rules.

* With probability $\mu=0.001$, flip one uniform selector.
* Otherwise sample an unordered pair of selectors uniformly. If the pair differs, the pooled selector has saved $c$ units over the local one. Let it replace the local setting if this surplus covers an independent uniform challenge on $[0,L]$. Otherwise leave both unchanged. This compares remaining resources without spending the bid twice.

The challenge and the binary copying mechanism are assumptions. For a mixed group the expected change in selector count within a birth is

$$\delta_k=\mu\frac{9-2k}{9}-(1-\mu)\frac{k(9-k)}{36}\frac cL.$$

For all $1\le k\le8$ this lies strictly between $-0.05$ and zero. Local feedback loses representation inside every mixed type.

Nevertheless start with equal numbers of two-link and seven-link parents. Write $a,b$ for their cohort mean reproductive outputs. Weighting by expected offspring increases the mean count by $5(b-a)/(2(a+b))$ before transmission changes. Subtracting even 0.05 leaves a gain above **0.48 links** using $a\le0.5889$ and $b\ge0.9115$. This is the between-group term of the Price equation plus a negative within-group term. It concerns expected offspring shares. The mean number of individuals still falls in this example.

## Why a better arrangement may never arrive

Write $h_k$ for the upper mean in the table. Stop each branch when it crosses from at most $k$ links to $k+1$. Before that crossing every parent averages at most $h_k<1$ births. Starting from a single parent, the expected total number of births up to and including the crossing births is bounded by $h_k/(1-h_k)$ by summing the geometric series. Only a type-$k$ parent can cross, with probability $\mu(9-k)/9$ per birth. Hence expected first crossings are bounded by

$$b_k=\frac{h_k}{1-h_k}\frac{\mu(9-k)}9.$$

Restart at each crossing child and condition on its inherited wiring. The same bound applies uniformly. By iteration, the probability of ever reaching nine from $k$ is at most $U_k=\prod_{i=k}^8 b_i$. Regressions to lower counts are allowed. In particular $U_0<5.1\times10^{-25}$. Without reaching nine the population dies almost surely, by the same first-moment bound with $h_8$. This argument assumes independent fresh opportunities, no immigration and no later exchanges.

Nine can sustain a lineage even after mutation. A nine-link parent averages at least $1.0054(1-\mu)$ nine-link children. If the chance of continuing for another generation from each such child is at least $u$, the parent's chance is at least $1.0054(1-\mu)u-u^2$, since there are at most two children with independent subsequent histories. At $u=0.004$ this exceeds $u$. Induction and passage to the decreasing limit prove survival probability at least 0.004. This is a branching model with continuing access to fresh sites.

## A single exchange with no increase in total links

Start with one pair of founders. The first has local links at positions 1 through 4, the second at positions 5 through 9. The masks below act once, before either founder begins its contact sequence. At a marked position exchange the two settings. Repeating a known mask undoes the exchange. Every mask preserves the combined selector count, hence also the combined maintenance charge if both launch. Exchange is unpriced and does not move energy between future bids.

* **No exchange.** Survival probability is below $U_4+U_5<3.1\times10^{-10}$.
* **Independent exchange.** Choose among all 512 masks uniformly. Exactly two masks give one fully equipped founder. Survival probability is therefore at least $(2/512)(0.004)=1/64000$, more than 50,000 times the preceding upper bound.
* **Restricted exchange.** Choose uniformly from the 168 masks giving the first founder three or six active links. The pair always has counts three and six. Survival probability is below $U_3+U_6<1.51\times10^{-7}$. Independent exchange beats this upper bound by a factor exceeding 100.

Why is the third comparison interesting? The first founder's restricted pattern is uniform on weight three or six with equal probabilities. For any $j$ specified positions the probability of all ones is

$$\frac{(3)_j+(6)_j}{2(9)_j},$$

where $(a)_j$ is a falling factorial. For $j=1,2,3$ these are $1/2,1/4,1/8$. Inclusion-exclusion gives the full independent law on every such subset. Flipping the fixed initial bits gives the same conclusion for the exchange masks. At order four the all-ones probability for the resulting first founder is $5/84$, different from $1/16$. The rules differ in the joint organisation of the switches even when every triplet agrees statistically.

The lower bound for independent exchange is small in absolute terms. The large ratio reflects the difficulty of reaching nine via separate births. This example starts with nine links distributed across two founders. It explains an advantage of rearranging existing parts. It leaves open the origin of the selectors, their copying, and the selection of the exchange rule itself.

## Reproduce

From this directory with Workshop's mathlib environment available, run

~~~sh
python3 -B check_ray_links.py
file="$PWD/RayLinks.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Lean checks 19 statements including the embedded return inequalities, mean bounds, crossing-product arithmetic, within-group loss and numerical survival comparisons. Python recomputes all tables using integer iteration, checks the physical envelopes through the previous module and enumerates the 512 masks and all 129 marginal subsets of sizes one through three. The physical reduction, probability interpretation, branching induction and Price decomposition are written proofs.
