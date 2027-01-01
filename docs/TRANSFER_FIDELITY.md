# Can an intermediate copying fidelity win but be hard to reach?

Yes, in a model where three switches jointly affect resource uptake. At 75% environmental persistence a lineage can lose by retaining a little of the association, win by retaining more, and lose again by retaining it perfectly. The result concerns long-run relative growth in one common environment.

## Charge for fidelity

Use the [common environment](TRANSFER_PERSISTENCE.md) with unchanged funding contrast 0 < s < 1. Write q in [0,1] for the fraction of the three-way contrast transmitted. With whole copying and independent switch mutation m, q = (1−2m)³. The benchmark q = 0 independently resets the association. Instead of a fixed overhead, charge an additional fraction a q per recruit, a ≥ 0. This linear schedule is a modelling choice.

For probability p of retaining the environment, let ρ = 2p−1 and assume 1/2 < p < 1. For current contrast z, write f = (z+s)/(1+sz). The next contrast is ±q f, with plus probability p. Conditional on z, the subsequent growth factor is (1±x)/(1+a q) with x = s q f. Let G(q) denote the limiting log growth rate relative to the benchmark.

## The return near zero

After one update |z| ≤ q. For q ≤ s, the bounds s−q ≤ f ≤ s+q hold. Apply log y ≥ 1−1/y to each growth factor. Conditional mean log growth is at least

    [1−x²−(1+a q)(1−ρ x)] / (1−x²).

The numerator is at least q[ρ s²−a−q(ρ s+s²)]. In the other direction, concavity of log bounds the same mean above by log[(1+ρ x)/(1+a q)]. These uniform bounds give G′(0+) = ρ s²−a. Thus small increases pay below this price slope and lose above it. For a ≥ ρ s the upper bound using x ≤ s q rules out any positive gain across the full range.

## A barrier to small improvements

Take s = 1/7, p = 3/4 and a = 0.012.

| Retained contrast q | Relative growth | Reason |
|---|---|---|
| 0 | Neutral | Independent reset |
| 0 < q ≤ 0.025 | Negative | ρ s(s+q) < a |
| 0.729 | Positive | The overhead is 0.8748%. Even at 1% a 16-transition lower bound exceeds 0.00018 log units per generation. |
| 1 | Negative | Perfect inheritance gives growth factor √(1−s²)/(1+a). |

At a = 0.005 the lower bound already gives positive growth for q = 0.05. The barrier depends on the cost schedule.

## Why a maximum exists

For each fixed q, express the two class counts as a column vector. A step multiplies by diag(1+s,1−s), then a symmetric mixing matrix with diagonal (1+q)/2 and off-diagonal (1−q)/2, then the possible class swap, and divides by 1+a q. These nonnegative matrices give exactly the contrast and growth updates above. With equal starting shares the total after n steps lies between half the induced column-sum norm of the product and that norm. All log growth increments are uniformly bounded.

By [Kingman's subadditive ergodic theorem, Theorem 2.2.3](https://irtg.math.uni-bielefeld.de/_media/rds_detailed_lecture_notes.pdf#page=31), G is the infimum of the expected log product norms divided by n. Each finite expression is continuous in q. Their infimum is upper semicontinuous, so a maximum is attained on [0,1]. Bounded convergence also transfers the conditional mean bounds above to G. At q = 1 the two fixed classes each spend half the time favoured almost surely. This gives the endpoint in the table. A positive witness therefore puts every maximiser strictly inside the interval. This also holds whenever a < ρ s². The argument neither locates a unique optimum nor supplies an evolutionary path to it.

The [finite supply calculation](TRANSFER_CROSSING.md) tests a route across the barrier by small steps.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferFidelity.lean) checks the rational contrast bounds, cleared lower expression and sufficient gain and loss inequalities. [Exact checks](../checks/verify_transfer_fidelity.py) cover 2,460 rational cases and reuse the interval calculation for all 65,536 strings of 16 transitions. The logarithmic inequalities, limit, derivative and existence argument are on paper. Run python3 checks/verify_transfer_fidelity.py and, from lean/mathlib, lake build Unification.Signalling.TransferFidelity.

**Thesis.** The best way to preserve a relationship may be inaccessible through small individually advantageous changes. The model supplies the available copying modes and compares lineages without mutation between modes. It leaves the mechanism for crossing that barrier open.
