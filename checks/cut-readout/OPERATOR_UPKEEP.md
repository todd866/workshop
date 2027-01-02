# Does thermodynamic upkeep select a geometry?

[Lean](OperatorUpkeep.lean) · [Exact checks](check_operator_upkeep.py) · [Two-member game](OPERATOR_CONTEST.md)

**Three distinct moves win for a range of reset prices. Their large-scale geometry remains undetermined.** The game admits every positive group size and all permutations of the sites. There is no preferred distance, coordinate system or angle.

## What pays for what?

Each of $k$ members carries a reversible move. From one exhausted source run every one- and two-move route. Each fresh endpoint yields work $W>0$ once, split equally among claimants distinguished by final member. Different groups receive separate renewed patches and compete through their shares of offspring. There are $k+k^2$ probes, so the harvest $F$ in site units satisfies $F\le k(k+1)$. The probes run in parallel with no separate charge in the baseline.

Assume the controller of each active move refreshes a register of $b$ independent unbiased error bits once per generation. They are reset isothermally in symmetric memory without side information or recovery. Price the resets at the ideal [Landauer limit](https://www.nature.com/articles/nature10872). The dimensionless cost per member is

$$c=b k_B T\ln(2)/W.$$

This is an assumed maintenance architecture. The permutation itself can be reversed. Its algebra does not require this error register, nor does Landauer's principle specify $b$. With nonideal resets use actual work divided by $W$.

## Selection at two levels

The group funds $[F-kc]_+$ daughter groups in deterministic mass units. Each daughter has $k$ slots sampled independently from the parent according to individual gross harvest shares $p_i$. A zero harvest yields no daughters. We track **intact copies of the operator set**. Daughters missing a type exit this contest. This differs from the earlier two-member model, which also followed clones. There is no mutation, entry of new types, or extra reproduction cost per slot.

Each of the $k!$ orderings of a complete daughter has probability $\prod_i p_i$. Thus its lineage multiplier satisfies

$$G=[F-kc]_+\, k!\prod_i p_i\ \le\ H_k(c)=[k(k+1-c)]_+\, k!/k^k.$$

Equal shares maximise retention by AM–GM. If all probes hit distinct fresh sites, each member claims $k+1$ endpoints and attains the bound. For fixed rates, a smaller multiplier loses relative share geometrically to a larger one given positive starting masses. The population need not grow in absolute numbers.

| Upkeep per operator | Strictly best size among positive integers |
|---|---:|
| $0\le c<1$ | 2 |
| $1<c<19/7$ | 3 |

The bounds tie at 1 for sizes 2 and 3, and at 19/7 for sizes 3 and 4. These are envelope comparisons. A tie between actual populations requires both sizes to attain their bounds. At $c=2$ sizes 1 through 4 have ceilings $0,1,4/3,9/8$. A larger team can spread fixed per-member costs over more routes, until inheritance becomes too unreliable. The thresholds follow from comparing these small sizes and bounding the entire tail using $(k/(k+1))^k\le1/2$.

**Control.** Charge instead $qW$ per probe, $0\le q<1$, with no fixed charge. The ceiling becomes $(1-q)H_k(0)$ and two wins throughout. At $c=2$ one can match the three-member bill exactly with $q=1/2$ and still change the winner. If complete sets were inherited perfectly, removing the retention factor, the uncapped envelope would grow without bound. The price schedule and inheritance both matter.

## What geometry follows?

To exhibit feasibility, label 30 sites by pairs modulo 3 and 10. The moves $T_i(u,v)=(u+1,3v+i)$ for $i=0,1,2$ are permutations. The first step reaches three sites. The second reaches another nine with offsets $3i+j$. Taking just the first two moves also attains the two-member ceiling. Labels only construct competitors. The upper bound allows arbitrary sites and maps. More generally one can use layers modulo 3 for depth two and offsets modulo $k^2+1$ with multiplier $k$, which is invertible there.

Every three-member winner at a start in the open interval must separate all twelve routes there. In particular $T_iT_jx\ne T_jT_ix$ for each distinct pair. This is a local branching condition. It does not determine the number of spatial dimensions.

In fact attach any additional set and apply an arbitrary permutation of it with each move. Projecting away this extra state already distinguishes all twelve endpoints from one another and the start. Lean proves the harvest survives every such extension.

For a concrete comparison, let the first $d$ moves increment independent integer counters, $0\le d\le3$. Count distinct states reachable in at most $r$ forward moves. Every nonnegative counter tuple with sum at most $r$ occurs, with at most 30 base states per tuple. Hence

$$\binom{r+d}{d}\le |B(r)|\le 30\binom{r+d}{d}.$$

| Growth of accessible states | Two steps including source | 24 steps including source |
|---|---:|---:|
| Bounded | 13 | 30 |
| Linear | 13 | 687 |
| Quadratic | 13 | 4,466 |
| Cubic | 13 | 14,184 |

All can act on the same countably infinite substrate by leaving unused counters fixed. This is directed reachability growth. No spacetime metric, global clock, or reason for a particular physical reset price has been derived.

## Verification boundary

Lean checks 21 declarations covering the AM–GM bound given the copying formula, all-size comparisons, reversible witness, winning inequality, necessary route separation, arbitrary extension, relative decay and the alternative ceiling comparison. The thermodynamic premise, sampling interpretation, equal shares from endpoint credit, general witness construction and counting argument are written here. Python checks 240 harvest cases, 191 prices across 64 sizes, inheritance enumeration through seven members, and reachable sets through radius 24.

From the Workshop root with Mathlib built, run

~~~sh
python3 -B checks/cut-readout/check_operator_upkeep.py
cd lean/mathlib
lake env lean -j1 -DwarningAsError=true ../../checks/cut-readout/OperatorUpkeep.lean
~~~
