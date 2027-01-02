# Can a learned relationship pay for its own upkeep?

[Learning the interaction](CLOCK_RAY_CHORD.md) · [Lean](RayDues.lean) · [Checks](check_ray_dues.py) · [Index](README.md)

In this model a receiver that stops paying for correction keeps its half of the shared harvest. Within a mixed pair it always earns more. Across the population the paying strategy gains resource share precisely when

$$x\rho>1/4.$$

Here $x$ is the fraction paying and $\rho$ is the probability that two paying neighbours learned from the same source under the sampling rule below. The threshold uses settled oscillators, long averages and a specified price. At $x=1/2$, sharing the source three quarters of the time favours upkeep. Sharing it one quarter of the time favours free riding. Each site's individual distribution of learned patterns is identical in the two cases.

## One load for all six conventions

Use the three four-port rows of RayChord. A site can keep any one row and sign active or run freely. At opposite ends of each edge use natural speeds $(1,2,4,8)$ and twice those speeds, and correction strengths 40 and 80. Free row rates on the left are $d=(-5,-9,3)$ and those on the right are $2d$. Both satisfy the teaching conditions at contact length four. The factor of two is a convenient separation of the free rates. It prevents a lasting free beat on the same channel.

Each site supplies three unit phasors $e^{iv\cdot\theta}$, one per row, including when correction is off. Combine corresponding left and right signals in a balanced mixer. The two output powers for row $j$ are $1\pm\cos(\phi_{Lj}-\phi_{Rj})$. Route the plus output to a load shared equally and lose the other to a dump. Total input and output powers are six. The load never reads the latch or tests a convention. Equal powered inputs, accessible phases and an asymmetric load are physical premises.

A settled active row has angle $\sigma+\arcsin(d_j/40)$ on either side by the scalar dynamics in RayChord. All other rows continue to drift. In any channel with at least one free arm the difference rate is $d_j,-2d_j$ or $-d_j$ up to sign, of magnitude at least three. Its cosine therefore averages to zero in the long run. The per-site gross power is $3/2$ plus

| Pair | Extra power per site |
| --- | ---: |
| Same row and sign | $1/2$ |
| Same row, opposite signs | $-1/2$ |
| Different rows or at least one free site | $0$ |

The same limits hold from attracting initial conditions since each active angle converges and a bounded error tending to zero has zero time average. Free versus converging arms can be compared to free versus their limiting phase.

## Can it stay powered before settling?

Give each paying site a bill of $3/2$ per time for the common apparatus and $c=1/8$ for feedback, in the power units above. These are assumed prices. Start both active angles within $\pi/6$ of the same sign centre on the same row. This interval is invariant. The selected cosine stays at least $1/2$. Each other cosine averages in magnitude to at most $2/(3T)\le1/96$ for every $T\ge64$. Each site therefore clears at least

$$\tfrac12(1/2-2/96)-1/8=11/96>1/16$$

per time above both bills on every such prefix. An initial reserve of 104 covers even zero receipts for the first 64 units. Thus a continuously connected compatible pair can keep the correction powered and accumulate surplus without a later subsidy beyond the stipulated input beams. For two free sites the surplus above the common bill is at most $1/64$ on the same windows. No claim is made about funding initial acquisition, waiting for a partner or supplying the beams from scratch.

## Who gets the next share?

Independently equip each end with probability $x$ in a large ensemble. Conditional on both paying, with probability $\rho$ they hear the same successful founder passage. Otherwise they hear independent successful passages. Draw each source uniformly over the six row/sign labels. This can be arranged by uniformly permuting ports and randomising polarity of the successful quartet seed in RayChord. A lone payer hears a uniform source. This mixture supplies contact correlations. Equipping is independent of the label. The probability of a successful seed in the earlier example is a different quantity from $x$.

Use gross harvested power less the extra feedback charge as the weight for proportional claims on new substrate. The common apparatus bill belongs to the separate solvency test above. This rule allocates gross resources after the surcharge, without assuming actual reproduction out of the surplus. Independent labels cancel in expectation between the two signs. Hence the mean weights of a payer and a free receiver are

$$w_A=3/2+x\rho/2-c,\qquad w_F=3/2.$$

The payer share $xw_A/[xw_A+(1-x)w_F]$ exceeds $x$ exactly at the stated threshold for $0<x<1$. Repeating this allocation with faithful strategy inheritance and the same pairing rule would amplify either side of the threshold. A rare payer loses even at full source sharing.

The multilevel accounting makes the conflict explicit. For a uniformly chosen end write $X$ for payment status, $W$ for weight and bars for pair means. Within a mixed pair the payer loses $c$ relative to its partner. Averaging the within-pair covariance gives $-x(1-x)c/2$. The between-pair covariance is

$$\operatorname{Cov}(\bar X,\bar W)=x(1-x)(x\rho/2-c/2).$$

Their sum is $x(1-x)(x\rho/2-c)$, the resource-weighted selection numerator. These are ensemble quantities. Finite populations can fluctuate.

For settled pairs measured over any duration at least 64, each endpoint weight differs from its long average by at most $3/(2\cdot96)=1/64$. The difference of conditional means can therefore move by at most $1/32$. A win is guaranteed for $x\rho>5/16$ and a loss for $x\rho<3/16$.

## Failure cases and scope

Collect both mixer outputs and every pair earns the same gross power. The charge then always hurts. Give both ends identical free speeds and identical starting phases and even two free sites deliver maximum power. Force opposite signs on a common row and both sites lose power despite perfect internal organisation. The mechanism needs accessible output imbalance and sufficiently separated free channels. It does not establish selection for arbitrary heterogeneity.

A label alone does not create energy. The two budgets above ask about solvency and competitive allocation separately. The feedback circuit, prices, initial reserve, source distribution and sampling process are supplied. No thermodynamic lower bound, autonomous origin of that circuit or emergence of physical time is claimed.

## Verification

~~~sh
python3 -B check_ray_dues.py
file="$PWD/RayDues.lean"
(cd ../../lean/mathlib && lake env lean -j1 -DwarningAsError=true "$file")
~~~

Nine Lean lemmas check power addition, the finite beat estimate, bill and buffer inequalities, and selection algebra. Dynamics, the ensemble reduction and the integral arguments are written proofs. Python enumerates all 49 ordered pairs in each of 1,023 rational contests, including equality cases, and checks 2,450 numerical settled windows. The checks use the stated rates and mixer model.
