# Can sharing spread when noncontributors can use the pool?

A group can benefit from sharing and still be vulnerable to individuals who keep their own receipts. In the [two-route model](INDIVIDUAL_ENTRY.md), contribution spreads from rarity only when almost all the transferred resources stay among contributors. Changing a four-way failure pattern can reverse the invasion result without changing any three-slot statistics.

## Who receives the resources?

Both types use the same two routes and pay the same repair and maintenance costs. They differ only in what happens to the resources left from a capture after repair and messages. Contributors pool that remainder. Noncontributors keep theirs. Each parent separately pays upkeep. Use the previous two parity classes, independent remixture after disconnection and reproductive gain g = 1/8000. Both the sharing type and route policy are copied.

Within each parity class, let p be the contributor frequency. A fraction e of the pool is distributed equally to everyone in that class. The rest is distributed equally to contributors alone. Relative to the class mean remainder, contributors therefore receive 1−e+ep and noncontributors receive ep from the pool. The weighted sum is p. This model supplies the exclusion boundary and gives it no operating cost. It does not explain how such a boundary could arise.

## Rare types

Use the [individual and pooled offspring matrices](INDIVIDUAL_ENTRY.md), called S and P respectively. The matrix T is the part of P funded by the pooled remainder. Its columns are gV(A,1−A) and g(1−z)V(B,1−B), with V the mean remainder conditional on capture and A and B the probabilities of an odd offspring by parental parity. The base contribution and upkeep stay outside T.

* A rare contributor grows according to P−eT against residents with matrix S.
* A rare noncontributor grows according to S+eT against residents with matrix P.

Here a rare type means a vanishing fraction of a large population with many members of each type. The within-type pool remains available in that limit. A lone founder in a finite population need not have such access.

For a positive two-by-two matrix with rows (a,b) and (c,d), the larger growth factor is [a+d+√((a−d)²+4bc)]/2. Its eigenvector is positive and the other root has smaller magnitude. Thus the comparison applies to any nonzero initial parity mix of the rare type in the resident background. Increasing e decreases every entry of P−eT and increases every entry of S+eT. The corresponding growth factors change strictly in those directions, as follows by applying each larger matrix to the smaller matrix's positive eigenvector.

## How much open access can contribution withstand?

The table gives strict brackets on e in **parts per million**. Below the first cutoff a contributor can invade. Above the second a noncontributor can invade.

| Potential failure law | Contributor entry cutoff | Resistance to noncontributors ends |
| --- | ---: | ---: |
| Original | 0.32990403 to 0.32990404 | 0.32990412 to 0.32990413 |
| Adjusted | 0.37104761 to 0.37104762 | 0.37104774 to 0.37104775 |

Between the two cutoffs for each law, neither rare type grows against the other. These are boundary tests. They do not determine trajectories at intermediate frequencies. The digits document an exact comparison of a narrow mathematical interval and carry no empirical precision.

At **0.35 parts per million** open access, noncontributors can invade under the original law and contributors cannot. Under the adjusted law the reverse holds. This example uses the [same triple-matched failure distributions](ROUTE_DIVERSITY.md). At full open access noncontributors win both boundary comparisons under both laws. The earlier 44.91% result concerned the fraction of resources pooled against a free-mixing alternative. Here the variable is who can draw from that pool, with both competitors already maintaining the routes.

## Checks and biological interpretation

[Lean](../lean/mathlib/Unification/Signalling/SharingEntry.lean) checks conservation, the difference between each type's receipts, the entry polynomial and the two-step comparison at a rational reference rate. The [replay](../checks/verify_sharing_entry.py) compares growth factors by integer arithmetic, then checks both sides of each bracket and the example independently with rational rates separating the two matrices. The limiting population argument is analytic.

    (cd lean/mathlib && lake build Unification.Signalling.SharingEntry)
    python3 -B checks/verify_sharing_entry.py

For a biological comparison, record which neighbours can use a released resource and follow the descendants of contributors and noncontributors separately. Measuring total output alone cannot tell whether a rare noncontributor will spread.
