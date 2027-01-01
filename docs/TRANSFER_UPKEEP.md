# Can one founder pay for enough independent sources?

Give each family one recruitment credit per generation. A source costs a quarter credit per generation. Buying a fixed number of sources eventually fails. Buying as many sources as families also fails. Buying the integer part of the square root of the current population gives a positive chance of indefinite survival in this model.

## Pay first, then reproduce

Keep the [sibling funding model](TRANSFER_SIBLINGS.md) with joint transmission. In a generation of N families buy K sources, 1 ≤ K ≤ N. Each succeeds independently with probability h = 3/4. Parents choose independently and uniformly among them. They share the source bill equally and multiply their two conditional slot probabilities by

    d = 1 − cK/N,

where c is the cost of one source. The old uncharged class means are (8/7)H/C and (6/7)H/C with H = 0.999 and C = 1+0.012 × 0.729. A funded parent with mean m has two independent opportunities, each with probability dm/(2h). Each child switches class with probability 271/2000 before the common environmental flip. All charges come out of recruitment, including those for failed sources.

## Three policies from one founder

| Sources purchased | Survival after four generations at c = 1/4 | Indefinite survival |
|---|---:|---|
| One | 14.903% | Zero |
| Floor of √N | 15.678% | Positive |
| N | 15.736% | Zero |

With any fixed upper bound on K, each round has a uniformly positive chance of losing all sources. At K = N and c = 1/4, even the better class has expected offspring below 6/7. Expected size therefore tends to zero. The policy with the best four-generation result here eventually fails.

## Why the middle policy can survive

Take K = floor(√N) and any 0 ≤ c < 1. The following argument proves possibility, with no useful lower estimate for the founder's chance. At c = 1 the founder spends its entire first credit and cannot reproduce.

**Cost.** For N ≥ 10⁸ the fraction spent is at most 1/10000. Put r = 9999/10000. Use a deterministic comparison population whose two-class mean matrix is the uncharged one multiplied by r². One factor covers upkeep and one allows for below-average realised offspring counts. The [previous growth bound](TRANSFER_FIDELITY.md) applies because C/(H r²) < 1.01. Along almost every common environmental history the comparison total grows exponentially.

**Risk.** Fix such a history, including the common flips. For either offspring class let Y be its realised count. Each parent's contribution is between zero and two, with variance at most one. Two parents share a source with probability 1/K. Their covariance equals the product of their charged means for this class divided by 3K. Thus

    Var(Y) ≤ N + 4N²/(3K).

The uncharged expected contribution to either class per parent exceeds 1/10. At large N the charged mean for Y is at least rN/10. Chebyshev's inequality and a union bound over both classes give failure probability at most

    200 [1/N + 4/(3K)] / [r²(1−r)²]

for falling below r times the charged mean in either class. On success the actual counts dominate the comparison update component by component.

**Establishment.** Start the comparison with L families split equally between the classes. For the fixed future history its totals are L times the unit trajectory. The latter stays positive and eventually grows exponentially, so the sums of its reciprocal and reciprocal square root are finite. Taking L sufficiently large keeps all comparison totals above 10⁸ and makes the sum of the failure bounds less than one. Apply the bound at each first possible failure while the actual population still dominates the comparison. There is then a positive chance of never falling below it.

The necessary starting size can depend on the future history. To avoid assuming foresight, take the countable union over population sizes L = 2, 4, 8, … . Some fixed L works on a positive-probability set of future histories. From one founder a finite sequence of complete funding, successful slots and a final even split of classes reaches that L with positive probability. Future flips are independent of that prefix.

The [local provision model](TRANSFER_PROVISION.md) lets individual families choose whether to pay for a source.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferUpkeep.lean) checks dilution of the charge, numerical growth slack, funding covariance, variance algebra, the minimum class entry, comparison monotonicity and the dense policy's upper bound. [Exact checks](../checks/verify_transfer_upkeep.py) enumerate 44 parental states per policy, verify means and variance bounds and propagate the first four generations. Run python3 checks/verify_transfer_upkeep.py and, under lean/mathlib, lake build Unification.Signalling.TransferUpkeep. The concentration and survival argument is on paper.

**Thesis.** Sharing can spread the cost of independence without exposing every family to a single failure. The square-root policy is a sufficient example. The model supplies the purchasing rule, available sources, equal cost sharing, no congestion and no population ceiling. It leaves the evolution of that rule open.
