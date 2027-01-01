# When does remembering the order of events help a shared clock form?

[Lean](KitTrit.lean) · [Integer checks and policies](kit_trit.py) · [Candidate solver](kit_trit_solve.cpp) · [Local release mechanism](KIT_SCOUT.md) · [Contact accounts](KIT_TREE.md#contact-and-sale)

**Selection for memory of event order can make a shared clock either less or more likely.** In a triangle of oscillators, two local jobs favour remembering which neighbour moved first. The third favours counting one neighbour's moves. The reward is unused output after work and copying. Forming a clock carries no bonus.

Consider an installation price of $1.9\times10^{-6}$ output units. With probability $\rho$ all three sites inherit the same strategy from one parent. Otherwise they inherit independently. Compare a population using the best unpaid local rule with one that adds the profitable memory rules at this assortment, keeping the best rule for each workload. Measure the chance of reaching a working tree before the energy supply ends.

| $\rho$ | Roles where adding memory increases the allele's share | Change in clock probability, parts per billion |
|---:|---|---:|
| 0 | none | 0 |
| 0.90 | 0 | −3.838 |
| 0.94 | 0, 1 | +5.484 |
| 0.99 | 0, 1, 2 | +1.036 |

These are **tiny** effects. Baseline clock probability is about 0.000802. The price is an illustrative choice after solving for the gains. The rows compare fully deployed strategies with the baseline, conditional on the specified roles adopting them. Changing $\rho$ alone has no effect on a triangle already fixed for a given strategy. The selection test is a separate comparison while both variants coexist.

## Where the record comes from

Use the [three-site model](KIT_SCOUT.md) with all gates initially eager, independent uniform ternary phases and ordered edge loads $(2,1),(3,1),(5,2)$. Removing the common phase leaves nine equiprobable starts. Roles 0, 1 and 2 are identifiable from the two incident loads. There is no leader. Each proposal comes from a uniformly chosen site. After each proposal, including a veto, the supply ends independently with probability $1/64$. No site reads a proposal number. This supplies an order of events and a mean of 64 opportunities.

At equal phases a paid high receives 32 units in the sum port. After service and replenishment each such link has 12 to 20 left. Subtract the actual purchase price if it copies into a vacancy. Add the residuals of both incident links if both pay. Failed service, low pulses and vetoes earn no dividend. A surviving tree keeps working. We share each dividend equally among the three sites.

Before the first veto, a positive residual on a high lets the **other endpoint** buy its register once, from its own third. The integer residual is at least one, so any price $0<c\le1/3$ can be paid immediately. Installation is charged even if the register is never used. A site cannot install on its own move. There is no replenishment of dividends from the register.

An aligned packet is assumed to carry its ternary phase $q$. A receiving site at phase $s$ exchanges an unknown old symbol $x$ by

$$ (x,q)\mapsto(q-s\bmod 3,x). $$

Alignment supplies $q=s$, hence zero inside, while the outgoing packet carries the old symbol. After installation, accepted moves of the left and right neighbours apply fixed permutations $L,R$ to this symbol. The installing event itself and the site's own moves leave it alone. The communication wires report these pulses even across vacant working slots. An independent uniform initial register without the phase reference would remain uniform conditional on every underlying history. It would add nothing beyond the fact of purchase.

On the **first veto anywhere** the refused site may skip opening an enquiry this once or send one toward either actual blocker. Each site can notify both neighbours that this option has been used. Thereafter the original [scout](kit_scout.py) acts on every proposal. Default openings choose uniformly among blockers. The local decision sees both incident slots, including their private balances, and the symbol or an uninstalled flag. The unpaid baseline sees only the slots. No one sees the opposite slot. The first-veto switch and wires are supplied to both strategies.

The register update is reversible. Preparation uses a correlated carrier. The model supplies energy packets, vacancies, randomness, outgoing carriers, communication, lookup tables and the ability to stop. It charges no additional price per pulse, per table entry or for retiring the register. It does not derive microscopic reversibility of the whole system, the origin of succession, or a physical fabrication cost.

## What information pays

A clock here means a spanning tree with both ends of its two surviving links protected by waiting gates. While driven, these links bound the differences of accepted move counts. See the [tree argument](KIT_TREE.md). The checker measures entry into this regime while still supplied. A second value calculation counts that event separately after choosing each policy for revenue.

All reversible two-state letters commute. All input alphabets below use only the left or right origin of an accepted pulse after purchase. We enumerate every pair of permutations on one, two and three symbols up to renaming that fixes zero. The 25 representatives include nine noncommuting pairs. The one-symbol device sees purchase alone. The two-state claim does not cover a controller that reads additional signals at each update.

| Role | Best left and right operations | Chance of purchase $n_i$ | Extra gross output $g_i$ in millionths | $10^6g_i/n_i$ |
|---:|---|---:|---:|---:|
| 0 | swap 1 and 2, swap 0 and 1 | 0.516962 | 1.150106 | 2.224741 |
| 1 | swap 0 and 1, swap 1 and 2 | 0.507102 | 1.013088 | 1.997800 |
| 2 | identity, cycle 0 → 1 → 2 → 0 | 0.508036 | 1.002658 | 1.973597 |

All three use three symbols. No commuting rule in this search has a break-even price above 1.97360 millionths at any role. At a price of two millionths and clonal assortment, only role 0 profits, and that requires sensitivity to order. If all roles must install the **same** wiring, the best simple counter beats the best noncommuting pair by about 0.166 millionths in total gross return. For that comparison the terminal decisions can still differ by local view.

There are two stronger checks on the interpretation.

* The [earlier swapped histories](KIT_SCOUT.md#one-swap-opposite-consequences) predicted opposite effects on survival. Opening instead of skipping changes expected remaining surplus after the decision by +2.30417 and −0.08722 units respectively. They are unusual histories. The table above averages over the full distribution.
* Give a comparison reader exact counts of all accepted moves by each site since purchase. At role 0, fix these counts at one left, one right, two own. Fix the two incident slots at $(0,7,(4,0))$ and $(0,7,(0,1))$ in [the original encoding](kit_tree.py). The two orders of the neighbour pulses leave opposite best opening directions, even after averaging over all earlier prefixes and placements of the two own moves. Adding the register to the three counts improves expected return from this one class by over $5.9\times10^{-13}$ unconditionally. Elsewhere the augmented reader can copy any count-only policy. This proves extra value conditional on counts. A trit alone has no general dominance over unbounded counts.

## When the strategy spreads

Let $z_i$ indicate an inherited strategy and allow it to express only at a chosen subset of roles. Set $g_i=n_i=0$ elsewhere. Only one site makes a discretionary decision, and its earlier receipts and pulses are independent of every strategy. The extra returns therefore add exactly in expectation. For baseline group return $R_0$, the expected reproductive weight of site $j$ is

$$ w_j=\frac{R_0+\sum_i z_i g_i}{3}-c\,n_j z_j. $$

This assumes faithful inheritance with offspring drawn globally in proportion to output, in a deterministic infinite-population calculation. Every site's marginal carrier probability is $p$. The clonal or independent grouping rule gives pairwise correlation $\rho$ for $0<p<1$. Write $G=\sum g_i$ and $N=\sum n_i$. The between-group and within-group covariances for the Price equation are respectively

$$\frac{p(1-p)(1+2\rho)(G-cN)}9,\qquad
-\frac{2p(1-p)(1-\rho)cN}9.$$

The second is strictly negative with paid installations and incomplete assortment. Direct pooling of all eight genotype triples gives

$$
p'-p=\frac{p(1-p)}{R_0+p(G-cN)}
\left(\frac{1+2\rho}{3}G-cN\right).
$$

Equivalently a single enabled role spreads precisely for $\rho>(3c n_i/g_i-1)/2$ when $g_i>0$. At the example price the three thresholds lie in $(0.78104,0.78105)$, $(0.92656,0.92657)$ and $(0.94406,0.94407)$. For a fixed programme this sign holds through repeated generations if grouping is restored each time. Local competition for offspring slots, linkage between different programmes or frequency-dependent encounters could change it.

## The barrier to acquiring the rule

At $\rho=0.90$ enable role 0. Start from its fixed unpaid decision table. A mutation can install any tested wiring with a table that falls back to the old action except at $k$ specified combinations of view and symbol. The uninstalled flag also counts as a symbol for this edit cost. Before any changes installation only spends resources.

**Eight exceptions suffice and seven cannot work.** In millionths the best seven gain less than 1.04628, the exhibited eight gain more than 1.06729, and the installation probability lies between 0.51696 and 0.51697. Multiply gross gains by $14/15$ before comparing with $1.9n_0$. The eight-entry rule decreases the chance of forming a clock by more than five parts per billion.

Each entry contributes separately because only one is read. If $d_j$ is the nonnegative benefit of the best change at entry $j$, every set of at most seven has total benefit at most $7\tau+\sum_j(d_j-\tau)_+$ for $\tau\ge0$. Use the eighth largest value, or zero if there are fewer. The checker verifies this bound for each wiring and prints the eight changes. This barrier counts exceptions in this encoding. A compact instruction could change many entries. The calculation does not supply a mutation path to the winning rule.

## How the checks work

The [solver](kit_trit_solve.cpp) proposes integer vectors at scale $S=9\cdot10^{28}$. The [checker](kit_trit.py) constructs the graph and evaluates every residual with independent Python integers. Let $d=63/64$. Each full transition row has integer weights over 120, zero after extinction. The purchase calculation enumerates prices 12 through 21 and every mutation mask, checking its projection against the original transition code. There are 62,875 states continuing past tree formation and 20,980 physical states reachable before the first veto.

1. Calculate $V=r+dPV$ for future dividends including the current offer. For probability of reaching a tree before shutdown, replace tree rows by value one and other immediate rewards by zero. Both sup-norm errors are below $10^{-22}$.
2. For each receiving role and wiring calculate discounted visits $z=b+dQ^\top z$, with uniform starting mass $b$ and only accepted proposals in $Q$. No joint register distribution is needed. The sum-norm error is below $10^{-19}$. Each bound follows by multiplying the respective fixed-point residual by 64. The installation probability includes the current receipt even when the supply ends immediately afterwards.
3. For every local key accumulate $d/3$ times visit mass times the difference between each continuation value and uniform opening. Maximise separately at each key. Ties take the first option in the order skip, left if available, right if available. Unreached keys default to skip. Evaluate this same finite table on the tree values. With $0\le V\le2560$ and $\|z\|_1\le64$, the error of a single policy or the best score at one role is at most $(2560\cdot10^{-19}+128\cdot10^{-22})/3<10^{-16}$. A difference uses twice that allowance. Tree probabilities are for the specified rounded-table implementation.
4. For the count control, propagate the uninstalled visits through purchase and up to four accepted moves, retaining the counts and symbol. Each round rounds down by less than one unit of $1/S$ per branch. Fewer than two million entries per layer and at most 120 branches each give less than $1.34\times10^{-20}$ additional total error over five layers. These transitions have row sums at most one, so errors add. Using $1.134\times10^{-19}$ in place of $10^{-19}$ above still leaves each score within $10^{-16}$.

Run from this directory on Linux with a C++17 compiler supporting 128-bit integers and Python 3.10 or newer.

~~~sh
c++ -O2 -Wall -Wextra -Werror -std=c++17 kit_trit_solve.cpp -o /tmp/kit-trit-solve
python3 -Bu kit_trit.py /tmp/kit-trit-solve
lean -j1 -DwarningAsError=true KitTrit.lean
~~~

The parent revision is `a7b1625bb826f9fc5ee066d20721364678805982`. Use Lean 4.36.0 with mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Twenty Lean lemmas cover the local memory operations, binary limitation, scalar error and price bounds, population averaging, selection signs, edit bound and conditional clock reversal. The graph, optimisation, numerical bounds and choice of biological interpretation are outside Lean.
