# Can the way a rule is inherited determine whether a shared count evolves?

[Lean steps](KitVocab.lean) · [Exact contest](kit_vocab.py)

**Two reversible encodings of the same 32,768 behaviours give the same fitness for every behaviour. At one per cent independent mutation per inherited bit, they differ by a factor of about 93 trillion in the probability of drawing a successful invader.** Both encodings use 15 bits. The difference comes from which behaviours are one edit apart.

A site sees its own stack of up to three tagged packets. It can decide separately for every possible stack whether to exchange connections with another consenting site at the same height. We searched the entire class of deterministic tables of this form. No rule is scored for synchrony. The best invader allows every exchange except when full. That simple distinction is enough to reduce the expected fraction stranded from 33.40% to 0.57% and raise the probability of a circuit linking everybody from 0.130% to 16.485% in homogeneous groups of 256. Most winning groups still have more than one circuit.

## What is inherited?

Start each of $n$ sites with an empty stack and an outlet pointing to its own inlet. Choose two distinct sites uniformly, placing one mobile carrier at each. These two starting locations are called seeds. All pairs can meet.

* A forward move sends a carrier along its outlet and deposits a packet with one of two tags at the source, if there is room. Its reverse returns a carrier from the destination and pops the source's actual top packet. These moves include self-loops. There is one edge per available choice regardless of carrier multiplicity.
* Any two equal-height sites can swap outlet destinations if both consent. No packet or carrier moves in this exchange.
* Give each enabled edge equal positive rates in both directions. The finite connected class reached from the initial configuration therefore has uniform stationary weights. A site may also have an independent finite phase ring with positive symmetric steps. Advancing the phase on deposit and restoring it on withdrawal preserves reciprocity when the rate in either direction is evaluated at the pre-deposit phase. All phase combinations are then accessible at every stack configuration.

If $x_i$ is height, $q_i$ is initial carrier count and $p(i)$ is the current predecessor, site $i$ has $q_i+x_{p(i)}-x_i$ carriers throughout. The formula is invariant under a swap of equal-height sources. On a fixed circuit sum the nonnegativity inequalities over complementary arcs to bound the absolute difference of two heights by the circuit's carrier total. Every legal target on a seeded circuit is attainable from empty. If every unfinished site stalls, each has zero carriers, so target feasibility makes every such predecessor unfinished. This propagates around the loop and contradicts the seed. Push toward the target, choosing its tags, until done. Reversing the path drains the circuit. An unseeded loop has constant height and cannot move with contacts fixed.

A site stores one refusal bit for each binary word of length zero through three, including the empty word. No site knows the other site's tags, global network or position in a cycle. Swapping outlets changes neither word, so consent holds in both directions. Sample the uniform equilibrium of the reachable class, hold the wiring fixed and give a site one extra unit if a carrier can ever return to it. Equivalently, its cycle must contain a seed. This tests continuing access to a resource. A cycle through both seeds keeps all its local net counts within two by conservation. These counts can retreat or saturate.

Reproductive weight is one plus that activity indicator minus a fee $f$ per refused word. Use $f=1/48$ unless specified. Charging for every refusal, even a rare one, represents maintaining a separate capacity to veto the encounter. We keep this **behavioural** cost fixed when recoding. Costs specific to implementing a decoder are outside the model. A fraction $r=3/4$ of groups is clonal with the founder drawn at population frequency. The rest form by independent draws at that frequency. In the infinite-population rare limit, a mutant therefore faces either its own clone or $n-1$ residents. It invades if its expected weight exceeds the resident's homogeneous weight.

## The finite result

Call the all-permitting rule O and the rule that rejects just the eight full words C.

| At 256 sites | O | C |
|---|---:|---:|
| Mean fraction able to work after contacts freeze | 0.66599748 | 0.99427387 |
| Chance of one spanning circuit | 0.00129735 | 0.16484956 |
| Other rules able to invade | 43 | 0 |
| Best single table edit, change in rare weight relative to resident | −0.02047646 | −0.02029577 |

All 43 invaders of O reject **every** full word. C is the unique best invader, gaining 0.08018587. Each of the first seven refusals, taken one at a time on the direct path from O, leaves the mutant worse off than O. Even the best one-entry change anywhere loses. No succession of strictly advantageous single table edits can get started there. In contrast, the best homogeneous rule is C by a margin exceeding 0.020. For every fee between $1/64$ and $1/40$ inclusive the minimum number of changed entries to invade O stays eight, C invades O, and no other table can invade C. The endpoint tests suffice because each return difference is affine in the fee.

**C also spreads from any positive frequency against O alone.** For each possible count of O among 255 independent companions, including both endpoints, the clonal-plus-mixed advantage of C exceeds 0.079. This is a pointwise comparison with the same companions and different focal type. The binomial average preserves the bound at any interior frequency. Since the rival's expected weight is positive and at most two, the C-to-O odds grow by at least $1+0.079/2$ per generation under faithful proportional reproduction. This implies convergence to C in the two-type deterministic model. It does not imply fixation in finite populations or convergence under ongoing mutation or competition with arbitrary mixtures of the other rules.

## The same behaviour can be one edit or eight away

In the direct encoding a bit is the refusal for a specific word. In the second encoding take **each** height separately, using its first word as a reference. Store its refusal and the exclusive-or difference of every other refusal from that reference. Applying the transformation twice returns the original table. Flipping the reference bit complements every decoded decision at that height. The height is already available to the packet mechanism, which checks both capacity and equality.

Start at O, the zero string in both encodings. Flip each of 15 bits independently with probability $\mu$. For each winning behaviour at distance $d$, its probability is $\mu^d(1-\mu)^{15-d}$. Here is the complete distance distribution of the same 43 successful behaviours.

| Distance | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Direct | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 6 | 15 | 20 | 1 |
| Reference and exceptions | 1 | 6 | 13 | 10 | 7 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |

At $\mu=0.01$ the probabilities are about $9.8999986\times10^{-17}$ and $0.009225584$. The ratio is about $9.3188\times10^{13}$. Even without the histogram the direct probability is at most $\mu^8$ and the single reference mutation alone contributes $\mu(1-\mu)^{14}$. At $\mu=1/2$ both give $43/32768$. The comparison is for **one draw producing a type with positive rare growth**, with no further mutation in the invasion test. It is not a waiting time, measured energy saving or speedup in the microscopic dynamics. Applying the same mutation kernel in behavioural space through both coordinate systems would remove the difference. The causal assumption is independent faults in the physically stored bits.

## How the count works

Write $a_d$ for the number of words accepted at height $d$. The stack at height $d$ has $2^d$ possibilities. There are $2\cdot3\cdot5\cdot9=270$ profiles and profile multiplicity $\prod_d\binom{2^d}{a_d}$. If the empty word is refused, an unseeded self-loop can never move or join, so homogeneous activity is exactly $2/n$. A rare mutant refusing empty is inactive unless seeded, so $2/n$ is also a sufficient upper bound for eliminating it.

**Homogeneous groups accepting empty.** On any detached circuit without a seed, heights are constant and packets cannot move. At least one site on each such circuit must consent at its stored word. To see sufficiency, first form the target circuits by empty swaps. For each intended detached circuit at positive height, splice it while empty into a seeded circuit, fill the enlarged circuit uniformly to the desired height, and use an accepted word at the reserved seed outlet and the cut site. Undo the splice, drain the seeded part and repeat. The seeded feasibility argument above builds arbitrary feasible final stacks. Necessity follows because a detached circuit can form or change only at a consenting cut. Empty consent makes all empty wirings accessible.

For $h>0$ detached sites at height $d$, a fixed word assignment with $i$ consenting sites admits $i(h-1)!$ permutations. Permute the consenting sites, then insert all others one by one after existing vertices. Across assignments the sum of $i$ is $h\,a_d(2^d)^{h-1}$ by marking a consenting site. Dividing by $h!$ gives the coefficient $a_d(2^d)^{h-1}$. Thus the detached generating function is

$$F(z)=\prod_{d=0}^3\left(1+\frac{a_d z}{1-2^d z}\right).$$

Let $N=n-2$ and use $S_l$ for the two seeded runs' total **integer** weight divided by $l!$ on $l$ nonseeds. Cut before the two seeds, obtaining ordered runs of lengths $a,b$ summing to $l+2$. Assign the other labels in order. For a run starting with preceding height $i$, let $M_a(i,j)$ count stacks ending at height $j$. The seed permits a rise of one. At each ordinary site the height can only decrease or stay constant. Each site at height $j$ contributes $2^j$ strings, so $M_1(i,j)=2^j$ for $j\le i+1$ and zero otherwise, and $M_{a+1}(i,j)=2^j\sum_{k\ge j}M_a(i,k)$. Sum $\operatorname{tr}(M_aM_b)+\operatorname{tr}(M_a)\operatorname{tr}(M_b)$ over positive splits. These terms close the runs onto each other or separately. This is the sum returned by `seeded(l)` in the code. Then

$$Z=\sum_{j=0}^N [z^j]F(z)\,S_{N-j},\qquad D=\sum_{j=0}^N j[z^j]F(z)\,S_{N-j}.$$

The class size is $N!Z$, activity is $1-D/(nZ)$ and the spanning numerator is the one-cycle term of $S_N$. This explains why only the profile matters for these equilibrium returns. Histories, finite-time rates and mutation distances can depend on word identities.

**Rare mutant.** For residents O or C and a nonseed mutant, let $Z_d$ omit detached sites at height $d$ from the resident count. At a resident-enabled height with $h>0$ detached sites, the mutant lies among them with probability $h/N$. If it refuses its word, precisely those permutations with the mutant in a singleton cycle are lost, a fraction $1/h$. The count correction is therefore

$$L=\sum_{d\text{ enabled by resident}}(1-a_d/2^d)(Z-Z_d)/N.$$

A lone mutant allowing full swaps among C residents cannot make a full trade alone. A resident seed supplies the outside outlet for every resident-enabled cut. Every removed configuration had the focal site inactive, so its conditional activity becomes $(Z-D/N)/(Z-L)$. If seeded it is active. Average the two cases after normalization. Independent mixed groups converge to this companion composition in the rare limit.

**All C versus O frequencies.** With $m$ sites of type O, condition on the number of O seeds. Among the $N$ nonseeds let $w$ be O. For each candidate subset of $h>0$ full detached sites containing $i$ O sites, the full permutation and tag count is $8^h i(h-1)!$ when $i<m$. An outside O is required to complete a full cut. If none is seeded but one is outside, temporarily include it on a seeded circuit by empty swaps. Build the full detached pieces first, drain the remaining seeded pieces, reset the remaining outlets by empty swaps and then prepare all lower pieces as above. The remaining $N-h$ labels use the C count. They contribute proportionally to both types' detached totals by symmetry. Summing $i$ and $i^2$ over candidate subsets by marking one or two O sites gives the two sums in `group`. Exclude subsets containing all $m$ O sites. Normalize for each seed composition and then average. The extreme companion counts match the separate focal calculation.

## Larger stores and a negative result

For fixed capacity $K\ge2$ replace 8 by $A=2^K$ and use a fee $c/A$ per refused word with $0<c<r/3$. Hold $K$ fixed while $n$ grows. After normalizing each detached coefficient by $A^h$, every lower-height tail is summable with finite mean. If even one full word is allowed, the full-height coefficient for all $h>0$ is the positive constant $a_K/A$. The seeded weight grows linearly after normalization, by the following run argument. Divide $M_a$ by $A^a$ and write heights as deficits from capacity. Deficits are nondecreasing within a run. Runs beginning with positive deficit have total weight at most a polynomial in $a$ times $2^{-a}$ for fixed $K$. The other runs are bounded in total weight by $\prod_{j=1}^K(1-2^{-j})^{-1}$ by counting sorted tails. Their limiting matrix has identical rows for incoming deficits zero and one, and zero remaining rows. In each nonzero row the entries ending in deficits zero and one tend to 1 and $\sum_{j\ge1}2^{-j}=1$. Thus the two trace terms each tend to 4 for two long runs. Bounded summands and averaging over splits give $S_l/A^{l+2}\sim8(l+1)$. Consequently with $a_K>0$ the full detached count $h$ has asymptotic weights proportional to $N-h+1$ on the bulk scale. More precisely, for $h/N$ tending to an interior point the weights divided by $N$ approach a common positive constant times $1-h/N$. They are uniformly bounded after division by $N$ since the lower tails are summable. Riemann sums give density $2(1-x)$ and mean $1/3$. Lower-height detached counts have bounded means by their finite first moments. With $a_K=0$ only these lower counts remain. A single mutant among O changes the normalized count by at most $(K+1)/N$ in relative terms by the correction formula. Its mixed activity tends to $2/3$ whenever it accepts empty.

Thus every partial veto with any refusal loses to O in the rare limit. Rejecting just the full words gains $r/3-c$. Empty refusal loses independently. Since the class is finite for fixed $K$, for sufficiently large groups the minimum edit distance in a direct table is $2^K$. No uniform population threshold as $K$ grows follows. Nor does this prove a forecasting mechanism is required. A memoryless capacity check already wins here. The evolutionary origin of a representation that makes this check cheap to mutate is a separate problem.

## Reproduction and limits

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Python program is standalone and uses only the standard library.

```sh
lake env lean -j1 -DwarningAsError=true KitVocab.lean
python3 -B kit_vocab.py
```

Fifteen Lean statements cover marked-word counting, edit distance, selection margins and odds, mutation bounds and reversible recoding. The reachable-class and limit arguments are written. Python computes the finite contest with exact integers and fractions, checks every decoded table and its inverse encoding, and compares selected formulas against 429,546 reachable labelled states across small control cases. The 256-site graph is counted analytically. No large-population mixing time, spontaneous choice of encoding, or pre-existing arrow of time has been derived.

[Follow-up on inherited encodings](KIT_BASIS.md) compares the growth of clonal populations when the same mutations change different combinations of decisions.

[Finite populations and the loss of a switch](KIT_ROAM.md) asks what survives when each mutation resolves before the next one arrives.
