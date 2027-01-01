# Does competition for service favour diverse responses?

The [queue position model](TRANSFER_RANK.md) gave everyone a common list of roles. Remove that list. Each of 115 users may request service on any 58 of the same 116 cues. Give each requester a random position in its queue with equal expected priority. A user may move one request to an unused cue if doing so strictly reduces its own expected waiting. Changes take effect one at a time. Users need access to the relevant loads or an accurate comparison.

## What individual incentives select

If a user leaves a cue with a requests for one with b requests, its expected wait falls from (a−1)/2 to b/2. The population's total waiting time falls by a−1−b. Each simultaneous pair contributes one unit to that total. This is the [congestion game argument of Rosenthal](https://www.math.cmu.edu/~af1p/Teaching/INFONET/Papers/EconomicModels/Congestion1.pdf#page=1) applied to the repair problem.

Whenever two loads differ by at least two, some user of the busier cue is absent from the quieter one and can gain by switching. Total waiting is a nonnegative integer, so strict improvements eventually stop if one keeps taking available moves. At rest the 6,670 requests must split into 58 cues with 57 users and 58 with 58. The [pooled ledger](TRANSFER_MUTUAL.md) then covers every cue at unit margin. This assumes the waiting cost is already budgeted separately.

## What the same incentives leave open

Total waiting at rest is 188,442 units per sweep. Starting with identical requests, we repeatedly chose a busiest and a quietest cue, breaking cue ties by index. Only the choice of which eligible user moved differed.

| Choice of user | Moves | Distinct final schedules | Joint requests per pair, range |
|---|---:|---:|---:|
| First eligible | 3,306 | 2 | 0 to 58 |
| Random eligible, seed 115 | 3,306 | 115 | 13 to 42 |

The first outcome has two groups with opposite schedules. The second has a separate schedule for every user. Both achieve the same minimum. The first-eligible rule breaks symmetry through update order. A simultaneous identical move can keep a crowd together.

## The price of preserving every pair

Under a uniform cue, fair pairwise-independent requests require every pair to meet 29 times. Total waiting is then 6,555 × 29 = 190,095 units, exactly **1,653 above the minimum**. This identity holds for every such repertoire. The gap measures waiting, with no assumed conversion to heat or metabolic cost.

Starting at the [116-pattern construction](TRANSFER_PATTERNS.md), at most 1,653 strict improvements are possible. Choosing the largest load gap took just 57 moves. All 115 schedules remained distinct, but pair overlaps now ranged from 28 to 30. The original all-cheap cue attracted requests until it was as busy as the rest.

**Thesis.** Economic competition can explain complementary use of a resource without explaining why a population maintains many distinct responses. Even perfect coverage leaves that question open. A separate benefit would have to justify preserving exact pair independence against these incentives.

The [recovery bound](TRANSFER_RECOVERY.md) adds a second demand before recovery and forces diversity.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferCongestion.lean) checks the two-load potential change, existence of a user in the larger set only, balance from the absence of a load gap, minimum cost, premium and move bound. The interpretation of the loads and the double count over user pairs are given above. The [exact check](../checks/verify_transfer_congestion.py) updates the individual schedules and verifies savings and final loads. The examples assume serial access to improving moves and a common set of cues. They leave the cost of finding those moves open.

Run `python3 -B checks/verify_transfer_congestion.py` from the repository root. With the imported module built, run `lake env lean Unification/Signalling/TransferCongestion.lean` from `lean/mathlib`.
