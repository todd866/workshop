# How persistent must the environment be for joint copying to spread?

At a 73% chance of conditions persisting each generation, mean lineage odds grow across histories while joint copying loses along almost every history. The distinction matters when an entire population shares one environment.

## A common change of sign

Use the [competition between copying modes](TRANSFER_LINKAGE.md). At each transition an independent coin keeps the current favoured class with probability p or exchanges the two classes otherwise. Everyone sees the same outcome. Let N be the odds of linked versus independent copying divided by initial odds, D the corresponding signed difference within the linked lineage, and z = D/N. Initially N = 1 and D = 0. Write s for the funding contrast, q for copying fidelity and c for extra recruitment cost.

    N′/N = (1+sz)/(1+c)
    z′ = ±q(z+s)/(1+sz)

Use plus for persistence. The calculations below use accurate readings, whole copying with 5% independent mutation per switch, and 1% overhead. Thus s = 1/7, q = 729/1000 and c = 1/100.

## The average across histories

The update of (N,D) is linear. Independence gives the previous linkage recurrence for their expectations with r = (2p−1)q. The mean odds grow when

    2pq(s²+c) > c(1+c)+q(s²+c).

For these parameters this gives p > 158111/217242, about 72.781%. Mean odds give substantial weight to rare histories with very large gains. They differ from mean population share.

## One population over time

For the same parameters the long-run log growth per generation is negative for **all p ≤ 73.5%** and positive for **all p ≥ 74.2%**. The interval between those bounds remains unresolved. We do not assume a single crossing.

| Persistence | Lower bound | Upper bound |
|---:|---:|---:|
| 73% | −0.000747 | −0.000367 |
| 74% | −0.000120 | +0.000254 |
| 75% | +0.000534 | +0.000901 |

Each of the 524,288 possible strings of 19 recent transitions maps the unknown earlier z in [−1,1] into an interval. Both signed maps are monotone, so propagating both endpoints bounds the next log growth. For each string the checker uses integer ratios. For x = N′/N and t = (x−1)/(x+1), it checks |t| ≤ 1/10 and rounds 2(t+t³/3+t⁵/5) outwards with a tail allowance of 3 × 10⁻⁸, since the remaining absolute sum is at most 2|t|⁷/[7(1−t²)].

Group the bounds by the number of stays. The average within each group increases strictly with that count for both bounds, checked by rational comparison. More persistent coins increase the count under a common uniform draw at each step. Thus the two bounding expectations increase throughout [0,1].

For a fixed window length, splitting overlapping windows by their ending index modulo that length gives independent identically distributed windows in each subsequence. The strong law gives the limiting frequencies almost surely. Applying this to every length simultaneously gives a log growth limit because both maps contract distances by at most q(1+s)/(1−s) = 0.972. The 19-step bounds enclose that limit.

## A cost of perfect fidelity

At q = 1, each original class keeps its identity. For 0 < p < 1 the symmetric two-state environment spends half its time in either state almost surely. Each class therefore has geometric growth factor √(1−s²)/(1+c) relative to independent copying. Their sum has the same rate. Even at 75% persistence perfect copying loses here, while the partially mutating lineage grows. A permanently fixed environment is a different case.

The [fidelity comparison](TRANSFER_FIDELITY.md) allows the cost to vary with the fraction transmitted.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferPersistence.lean) checks the average update, cutoff algebra, intact and exchanged class identities and interval ordering. [Python](../checks/verify_transfer_persistence.py) checks the finite window bounds and coefficient inequalities. The probability limits and log remainder argument are on paper. Run python3 checks/verify_transfer_persistence.py and, under lean/mathlib, lake build Unification.Signalling.TransferPersistence.

**Thesis.** Keeping a useful association can be worth paying for while preserving it perfectly can prevent adaptation. This example assumes common environmental switches, deterministic recruitment and existing copying modes. It gives no measured mutation optimum for living populations.
