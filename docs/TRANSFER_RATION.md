# Which responses survive when two groups share a finite reserve?

In a twelve-round season with 72 credits of shared backup and a charge of 0.1 credit per additional attempt, the best of 289 inherited rules changes one contact at each event. The [long-run earnings model](TRANSFER_SELECTION.md) favoured eight after a shortage and one otherwise at the same attempt price and an advance fee of one. Here the first rule funds 60.99% of groups and the second funds 59.43%. Financing, the reproductive criterion and the time horizon have all changed.

## A season with a common budget

Two groups carry the same inherited policy. Each starts independently and uniformly among the 220 networks. Use independent supply assignments and [turnover](TRANSFER_TURNOVER.md), with 1% background events, no working store and the same 17 possible actions per event type. At each round book the deficit if any and add the fee for each attempted edit after the first. Positive returns go to other uses. They cannot cancel booked claims.

At season end each group needs its full claim settled to replace itself once. Draw priority fairly. Skip a request if it exceeds the remaining reserve without spending on it. This is deferred settlement with no interest and no mid-season failures. The finite resource limits replacement. The model supplies the grouping and settlement convention. It does not derive willingness to share.

## A guarantee for two groups

For claims x and y and total budget C the number funded in either order is

    1[min(x,y) ≤ C] + 1[x+y ≤ C].

Compared with two private budgets b = C/2, pooling can never reduce the number funded. It adds exactly one in either of two cases.

* Both claims exceed b and at least one fits C.
* Only one exceeds b and their sum fits C.

This holds for every pair of claims, even if correlated. It concerns group totals. A claimant with a small request can still lose access when a larger one is paid first. For example at C = 72, requests 60 and 24 fund just the smaller one under equal splitting. With pooling the first claimant takes the award.

Three groups break the guarantee. With three equal shares b ≥ 1, pay 2b+1 first and neither of the two remaining claims b fits. Splitting funds both smaller claims. For any group size, prioritising all requests at or below the equal share guarantees at least the split count.

## Which policies win?

For a fixed rule, let F be the probability one claim fits the entire reserve and J the probability the two claims together fit. Independence gives the expected funded fraction (2F−F²+J)/2. Shared and split columns below evaluate the same rule with the same total resources. Each row chooses the unique best rule under sharing.

| Rounds | Reserve | Extra fee | Shortage response | Background response | Shared | Split |
|---:|---:|---:|---|---|---:|---:|
| 4 | 72 | 0 | Nine, lottery | Nine, reject ties | 98.69% | 90.10% |
| 12 | 18 | 0 | Nine, lottery | One | 15.20% | 8.44% |
| 12 | 72 | 0 | Nine, reject ties | One | 63.06% | 37.89% |
| 12 | 72 | 0.1 | One | One | 60.99% | 36.25% |
| 12 | 72 | 1 | One | One | 60.99% | 36.25% |

At twelve rounds and 18 credits with free edits, the split optimum is eight with a lottery after shortage and one otherwise. Pooling changes the optimum to nine with a lottery. At 72 credits with the 0.1 fee, five rules have no strictly better one-edit neighbour under the [earlier edit convention](TRANSFER_SELECTION.md). Only one wins globally. The earlier absence of local traps does not extend to this criterion.

The [voluntary offer model](TRANSFER_CONSENT.md) lets each party decide whether to participate.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/TransferRation.lean) proves the two-claim count, both rescue conditions, the counterexample family, the small-requests-first bound and the independent-count identity. The [checker](../checks/verify_transfer_ration.py) propagates the full distribution of cumulative claims over source relabelling classes and evaluates all policy pairs. It packs integer coefficients into fields wider than the largest possible total path count. In the tenth-credit case charges above 72 are omitted because claims never decrease. All omitted paths remain in the denominator.

Run python3 checks/verify_transfer_ration.py and, in lean/mathlib, lake build Unification.Signalling.TransferRation.

**Thesis.** A shared pool can change which response to shortage is worth inheriting. The guarantee for two claimants can coexist with a private incentive to hold back resources. This leaves open when a pooling convention can spread among unrelated groups.
