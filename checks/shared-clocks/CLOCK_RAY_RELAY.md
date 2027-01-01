# Can a shared clock spread without a population-wide tick?

[Settlement model](CLOCK_RAY_BROOD.md) · [Payment windows](CLOCK_RAY_TOLL.md) · [Lean](RayRelay.lean) · [Checks and certificate generator](clock_ray_relay.py) · [Index](README.md)

A pair of founders can fill three sites, but the next patch needs two founders. **What happens to the odd child?** Here it waits locally. The next surplus child can start another patch with it. The founders never inspect ancestry, and no population-wide harvest or migrant pool is needed.

The result changes with the delay between patches. Independent oscillators that respond to an occupied site win when starting again is quick. With more time spent setting up each patch, the paired vibration with the same response mechanism wins. It fills all three sites every time, including the occasions when the third site takes a long time to fill.

| Local setup delay in slow time | Receiver costs 0.001 | Receiver costs 0.009 |
|---|---|---|
| 0 to 0.01 | Independent S | Independent S |
| 1.70 to 1.71 | Paired R | Independent S |
| 4 to 4.01 | Paired R | Paired R |

**Meaning of winning.** Start with one mixed SR patch with no spare. Any finite number of other patches of any composition may also be present. With probability one the fraction of live patches containing only the indicated type, including any spare, tends to one. This is a statement about relative growth. A losing lineage can continue forever. No pure winning patch is required at the start.

The shared clock here is the recurring vibration within a founder. The proof shows selection of an inherited architecture. It does not show phase locking between patches, or emergence of physical time itself.

## Local rule

Keep the [two-chain funding and three-site contest](CLOCK_RAY_TOLL.md). B and S have independent ends. H and R use the productive paired setting with opposite catches. S and R pay the stated fee on each attempt and can switch to another unpaid site on a blocked probe with probability one half. B and H cannot redirect. Each successful child inherits the successful founder's design. All sites start with a fresh supply of mechanical energy.

* A patch carries two active founders and at most one waiting child. Each active pair starts locally, with activation offsets anywhere in the earlier interval of 0 to 0.001. The earlier phase, drag and funding assumptions apply, including $0<\epsilon\le10^{-18}$ in slow time $s=\epsilon t$.
* Record children in the order in which they win sites. Close the patch as soon as all three sites are filled or both founders have spent their last available payment. The latter case requires a local completion flag. The independent design can afford two payments and the paired design three.
* The first two children become the active pair for the local successor. Two children suffice. If exactly two were born, carry any existing spare forward. With three and no spare, keep the third as a spare. With three and a spare, the third and the spare start a second patch. Both daughters then have empty buffers.
* Count the parent as live through its setup delay, replacing it by its daughters at release. The local delays may vary anywhere inside the indicated window. There is no inspection of another patch's time. We supply fresh sites, storage without loss, a local release gate and the setup interval. These costs are distinct from the receiver fee.

The probability model uses fresh independent routing and response draws, with no anticipation of future draws. Conditioning on the past, each local race has the law in the check. Within a type, activation order and phases can vary inside their boxes. Payment windows for different types are disjoint wherever the ordering matters. Within one type both first attempts precede either second attempt and likewise for thirds. The checks cover either order in each round. The comparisons below work even if all local delays take unfavourable values within their bounds.

One pair of active strategies has ten possibilities, and the spare is absent or one of four types. This gives 50 states. A pure state uses just one strategy throughout. For instance SSR denotes two independent receivers carrying a paired receiver. Its spare can re-enter competition when a third S appears.

## Getting both types started

For the higher fee an SR patch produces SRS with probability $9/32$ or SRR with probability $23/32$. The active pair stays mixed. Starting without a spare, two consecutive SRS outcomes start an SS patch and two consecutive SRR outcomes start an RR patch. For the lower fee the three possible words are SSR, SRS and SRR with probabilities $1/6,5/8,5/24$.

A uniform argument handles both fees. Fix W equal to S or R. In the subsystem using only S and R, every release of a patch containing W has at least one successor containing W, possibly as its spare. For a pure W state set $p_0=1$, otherwise set $p_0=0$. Iterate three times

$$p_{j+1}(x)=\sum_e P(e\mid x)\max_{y\in C(e),\ W\in y}p_j(y),$$

where $C(e)$ is the list of successors for outcome $e$. Following one child after each outcome gives a lower bound on the probability that **some** pure W patch appears. The maximum is an analysis tool. The population retains all its children.

| Fee | Minimum three-release probability for S | For R |
|---|---:|---:|
| 0.001 | 49/72 | 145/2048 |
| 0.009 | 81/1024 | 15341/32768 |

The minima run over the subsystem states carrying the indicated type. The probability of still missing it after $n$ blocks is at most $(1-p)^n$. A pure S patch fills the third site with probability $29/32$ on each attempt at a new patch. A pure R patch always does. A pure patch with a spare therefore produces empty-buffer copies almost surely. Both pure populations eventually start. Counting releases along a lineage for this argument imposes no update order on other lineages.

## Why elapsed time changes the comparison

In a pure S patch a third child sometimes never arrives. In a pure R patch the same fraction of races, $3/32$, require a third round of payments instead. At the high fee the second R payment arrives by slow age 1.21171 including offset, but the third can take until age 5.38061. That wait can outweigh the benefit of always filling the patch. A common setup cost makes the extra wait a smaller fraction of the complete cycle.

The following are separating rates in inverse slow time, not estimates of exact growth rates. For winner W, write $B(t)$ for the number of live patches containing anything other than W and $A(t)$ for the pure W count. We prove almost surely

$$\limsup_{t\to\infty} t^{-1}\log(1+B(t)) \le u < l \le \liminf_{t\to\infty} t^{-1}\log(1+A(t)).$$

Here $t$ labels elapsed slow time only for comparison.

| Fee | Start of delay window | W | $u$ | $l$ |
|---:|---:|---|---:|---:|
| 0.001 | 0 | S | 0.27000 | 0.28200 |
| 0.009 | 0 | S | 0.24500 | 0.25800 |
| 0.001 | 1.70 | R | 0.11330 | 0.11360 |
| 0.009 | 1.70 | S | 0.10810 | 0.10850 |
| 0.001 | 4 | R | 0.06250 | 0.06440 |
| 0.009 | 4 | R | 0.06120 | 0.06200 |

These six windows leave the intervening delays open. The comparison uses branching into fresh sites. It does not include a finite carrying capacity or migration between established branches.

## Growth argument

### Upper bound for the 48 competing states

Pure W states never produce other types. Assign them weight zero. For each of the other 48 states the script finds positive weights $v_x$ and verifies

$$\sum_e P(e\mid x)\exp(-u L_e)\sum_{y\in C(e)}v_y < 0.99995\, v_x,$$

where $L_e$ is the earliest allowed release age including setup. A successor appears twice in the sum if there are two identical daughters. The script solves small rational systems by label set to find candidates. The final check substitutes the rounded weights directly into each original row.

Sum the discounted birth weights over genealogical depth $n$. Their expectations obey $W_{n+1}\le0.99995 W_n$ by conditioning on the parent histories. The sum over all depths therefore has finite expectation and is almost surely finite. Every competing patch alive at time $t$ contributes at least $\exp(-ut)\min_{v_x>0}v_x$ to that sum. This gives the upper bound, including any mixed patches.

### A slower comparison tree for the winner

Begin at a pure W patch with an empty buffer. Give each event its **latest** allowed release age including setup. Use identical outcome draws when comparing with the real tree. This can only delay divisions. The pure population never decreases, and each split replaces one patch by two.

Write $a$ for the expected discount $\exp(-lL)$ restricted to outcomes that produce only two children and $b$ for that restricted to triples. These are unconditioned contributions using the latest duration $L$. A two-child event leaves the buffer unchanged. The discount transform through one triple is $b/(1-a)$ by summing the repeat events. Two triples split the lineage into two empty-buffer copies. In the comparison tree this defines independent, identically distributed split ages $U$, finite almost surely. The two daughters share their parent's split time.

The exact checks give

$$M=2\,\mathbb E[\exp(-lU)]=2\left(\frac{b}{1-a}\right)^2>1.0006.$$

Here is why this expectation implies almost-sure growth in this particular tree. Let $b_j$ be a node's birth time from the pure start. The sum $Z_n$ of $\exp(-l b_j)/M^n$ over depth $n$ is a mean-one nonnegative martingale. Splitting into two independent subtrees after the common parent lifetime gives its second moment recurrence

$$V_{n+1}=\frac{2\,\mathbb E[\exp(-2lU)]}{M^2}(V_n+1),\qquad V_0=1.$$

The coefficient is at most $1/M$. Thus $V_n\le1+1/(M-1)$. By the square-integrable martingale convergence theorem the limit $Z$ exists almost surely and in mean square, with mean one. The subtree recursion gives $\Pr(Z=0)=\Pr(Z=0)^2$. Since the mean is positive, $Z>0$ almost surely.

At each integer time $n$ in the comparison tree, expose the births of the two future daughters of every currently live lineage. These first births after the cut have times greater than $n$. This is a finite cut since release times have a positive lower bound. Write $N(n)$ for the number alive. Expanding the recursion to this cut gives

$$0<Z\le \exp(-ln)\sum_{j=1}^{2N(n)} Z^{(j)}.$$

Conditional on the exposed tree the unexposed daughter limits each have mean one. The probability that their sum exceeds $2N(n)\exp(\varepsilon n)$ is at most $\exp(-\varepsilon n)$ by Markov's inequality. These probabilities are summable. Thus almost surely $N(n)\ge (Z/2)\exp((l-\varepsilon)n)$ eventually. Take a countable sequence of positive $\varepsilon$ tending to zero and use monotonicity between integer times. A finite random delay to the first pure start does not change the lower exponential rate. Taking $\varepsilon<l-u$ proves vanishing competing share.

## Scope and reproduction

The release rule uses local order and an irreversible record of successful payments. It assumes physical time, a supplied completion signal and persistent storage. Sites exchange resources in a powered, dissipative system. There is no proof here of a reversible origin for those operations, a universal phase, or spontaneous creation of the initial oscillator designs. A start lacking the winning label cannot generate it. The comparison also need not survive decay of a waiting child.

Run the following in this directory with Python 3.10+ and assertions on. The generator uses [Toll](clock_ray_toll.py), [Patch](clock_ray_patch.py), [Race](clock_ray_race.py), [Write](clock_ray_write.py) and [RayToll.lean](RayToll.lean).

```sh
python3 -B clock_ray_relay.py
python3 -B clock_ray_relay.py --lean > RelayRows.lean
```

Run each Lean file from a Mathlib project with Lean 4.36.0, using the absolute paths to the two files.

```sh
lake env lean -DwarningAsError=true /path/to/RayRelay.lean
lake env lean -DwarningAsError=true /path/to/RelayRows.lean
```

* Python enumerates ordered claims, compares them with the previous count laws, checks within-type payment permutations, derives the transition table, checks access to pure starts, and encloses exponentials with rational alternating sums at one quarter of the argument raised to the fourth power.
* The generated Lean file checks 288 integer upper inequalities and six lower inequalities with outward rounding at ten decimal places. Its inputs come from Python.
* The 13 theorems in [RayRelay.lean](RayRelay.lean) check comparison steps including discounted summation, waiting and second-moment bounds, zero-probability algebra and the final limit given separated growth bounds. The mapping from mechanics to event laws and the probabilistic tree argument above are written proofs. Lean does not reconstruct them from the underlying mechanics.
