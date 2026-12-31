# How much can a group spend to stay together?

In the [packet capture model](CYCLE_INHERITANCE.md), keeping the four links together can eventually repay a loss of up to about 3.27% of each harvest, with a strict cutoff. Both lineages start with the same mixture of groups. The one paying to keep its links together initially falls behind.

## Why successful donors can break coverage

The four link offsets determine whether a group ever misses a packet. Call a pattern odd if it has an odd number of inverted links. Suppose donors are uniform within each parity class. The two classes may be in any proportions. A recipient keeps some links and takes the rest from an independent donor. Decide which links to take independently of their values.

Pair each possible donor with the one obtained by toggling one copied link and one discarded link. This pairing stays within the donor class and flips the child's parity. Every recipient therefore has a half chance of producing an odd child, even if every donor is odd. The argument works for any nonempty proper transfer. It fails for identical donors and recipients, which preserve the arrangement exactly.

Starting uniformly over all 16 patterns gives the required symmetry. Harvest depends only on parity. A random single-link reversal also preserves uniformity within classes. When both parents are independent draws from such a pool, each proper block is uniform, so combining the two complementary blocks gives a uniform child.

## Two costs with different thresholds

First consider the ranking of **visitors**. Let e be the fraction of offspring formed by partial exchange. The rest copy their group with probability q of reversing one randomly chosen link. The frequency update is the previous one with effective error (1−e)q + e/2. Write Q for the previous critical error, about 0.094728. For 0 ≤ q ≤ 1/2 the timing visitor eventually leads from a balanced start exactly when

    e(1−2q) < 2(Q−q).

With faithful copies, exchange must stay below 18.95%. At q = 5% the ceiling falls to 9.94%. These are conditions on visitor returns, not survival thresholds for the groups.

Now compare **two group lineages** without copying errors. Each starts with equal numbers of every pattern. The free lineage reassembles every offspring from two independent selected parents within that lineage. The intact lineage retains all four links, spending a fraction c of each harvest on doing so. Assume 0 ≤ c ≤ 1. Each lineage reproduces proportionally to remaining harvest. They face the same opportunity rate. Any common normalization cancels in their ratio.

Even groups miss a fraction z = 41801/640000 of packets. Odd groups miss none. Free assembly restores a balanced pool every generation, so its mean multiplier is m = 1−z/2. The intact lineage has two multipliers. Its size relative to the free lineage after n generations is

    (rⁿ + sⁿ)/2,    r = (1−c)/m,    s = (1−c)(1−z)/m.

At generation one this ratio is 1−c. If c ≥ z/2 both factors are at most one, so the intact lineage never leads. If c < z/2 then r > 1. The ratio is at least (1+n(r−1))/2, which eventually exceeds one. The exact replay gives the first lead at generation 2 for free retention, generation 20 at a 1% fee and generation 51 at a 2% fee.

## Biological interpretation

[Fisher, Cornwallis and West](https://pubmed.ncbi.nlm.nih.gov/23746639/) compared clonal and potentially nonclonal group formation in the evolution of multicellularity. Here there is no conflict between members. Simply breaking a useful relationship can make reassembly costly. The model assumes a heritable mode of group formation, diverse founders, fixed opportunities and no demographic noise. It does not establish how physical attachment arose or estimate its price in cells.

[Lean](../lean/mathlib/Unification/Signalling/CycleExchange.lean) checks the donor pairing, the combined threshold via the earlier crossing theorem and the relative growth bounds. The symmetry argument and derivation of the lineage ratio are given above. The [exact replay](../checks/verify_cycle_exchange.py) checks all 14 partial transfer masks, all recipients and both donor classes, then follows 16 types for 100 generations with two-link exchange.

    (cd lean/mathlib && lake build Unification.Signalling.CycleExchange)
    python3 -B checks/verify_cycle_exchange.py
