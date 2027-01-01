# When can a group afford a second communication route?

Two groups can agree on every statistic of any three potential deliveries and still disagree on whether maintaining a second route pays. The difference is how often all four copies of a repair permission fail together.

## What the group pays for

Use the [four-contact repair model](REPAIR_TOKEN.md) with 14 rounds, packet value 184 and rule 3. A transfer gets four slots. Each message or receipt costs 0.0002 repair attempts. A second route costs K = 0.001 per generation, including generations with no capture. These are illustrative prices. The model supplies synchronised windows, a reliable local latch and a powered first route.

Write r for the probability of connection given capture and C for mean repair and communication expenditure per capture. With z = 41801/640000 and m = 1−z/2, the stationary capture rate is W = [m−r(1−z)]/(1−rm). The surplus over [free mixing](LOCAL_REPAIR.md) is

    (184−C)W − 184m − K.

The comparison is between stationary flows. It does not establish that a rare mutant invades or that a second route can be built from scratch.

## Two routes under common disturbances

Each transfer draws fresh outages. Each route is blocked with probability b = 0.00001, and both are blocked with probability j. Otherwise each forward copy fails independently with probability x = (0.01−b)/(1−b). Each potential copy thus has a 1% failure rate. Return receipts fail independently with probability q = 0.01.

Splitting four copies evenly between routes reduces the probability of losing every copy by (b−j)(1−x²)² compared with one route and by (b−j)x(1−x)² compared with a three-to-one split. With receipts in the first two slots, using different routes for those slots saves (b−j)(1−x)²(1−q)(1−2q) expected messages relative to starting twice on the same route. These savings disappear if both routes always fail together during outages.

| Chance the second route is blocked given the first is blocked | Surplus after maintaining both routes |
| ---: | ---: |
| 0.001% (independent outages) | +0.0002570 |
| 1% | +0.0000715 |
| 2% | −0.0001142 |
| 100% | −0.0182523 |

The one-route surplus without upkeep is −0.0172523 throughout. The [exact replay](../checks/verify_route_diversity.py) compares all 16 route orders and 16 fixed receipt schedules at each tested overlap. Alternating routes and requesting receipts on the first two slots attains the best gross return. Other orders can tie. At 2% overlap the extra route still beats a single route but fails to beat free mixing.

## A difference invisible in every triple

Start with independent route outages and the alternating order ABAB. Describe potential forward failures before any receipt suppresses later sends. Add 0.0000002 to the probability of each even-count failure pattern and subtract it from each odd-count pattern. All 16 probabilities remain nonnegative. Summing over any missing slot cancels the adjustment. Every triple, pair and single-slot distribution is unchanged. This second law is a constructed comparison outside the independent-outage family.

| Quantity | Original | Adjusted |
| --- | ---: | ---: |
| Probability all four fail | 0.00000001206 | 0.00000021206 |
| Minimum mean messages per transfer | 2.03039302 | 2.03039302 |
| Surplus after upkeep | +0.0002570 | −0.0001145 |

Reoptimising the receipt schedule for this route order preserves the reversal. The mean number of messages **per transfer** agrees. The number of transfers before a group stops can change. The choice of upkeep matters. The reversal persists for any K strictly between approximately 0.00088555 and 0.00125700.

## Reproduction and scope

[Lean](../lean/mathlib/Unification/Signalling/RouteDiversity.lean) verifies the split and order identities, the stationary upkeep identity and cancellation over a missing slot. Exact rational enumeration checks the distributions, the optimisation and the numerical reversal. The latter is a model result.

    (cd lean/mathlib && lake build Unification.Signalling.RouteDiversity)
    python3 -B checks/verify_route_diversity.py

For a biological comparison, record complete windows of attempted communication and whether the receiver acted. Distinguish a suppressed transmission from a failed one. If later attempts are cancelled after a receipt, estimating the full failure law requires trials in which all slots are observed. Individual error rates alone cannot establish the value of maintaining a second pathway.

## How much observation would distinguish the two laws?

Suppose each transfer independently uses the same law throughout the study, with equal prior probability for the two possible laws. Retain only whether the receiver got at least one copy. The first fixed sample size permitting 75% average classification accuracy is **3,699,136 transfers**. This concerns deliberately repeated transfers, not a count of generations or organisms.

Let p and t be the smaller and larger probabilities of all four copies failing. At the two adjacent sample sizes in the check, even a particular string with one failure is likelier under t, since t(1−t)^(n−1) > p(1−p)^(n−1). Each additional failure increases the likelihood ratio. With no failures, p is likelier. The best decision therefore has accuracy [1+(1−p)^n−(1−t)^n]/2. The replay bounds each power by the degree 13 and 14 inclusion-exclusion sums using exact fractions. The upper bound at 3,699,135 is below 75% and the lower bound at 3,699,136 is above. Smaller samples cannot do better since a reader can ignore extra observations.

By contrast, observing any three potential slots selected before each independent transfer gives identical data distributions forever, even if the choice uses earlier trials. This comparison excludes observations selected after inspecting the omitted outcome. The sample-size calculation is an exact arithmetic check and a written decision argument.
