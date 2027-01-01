# How many different responses does recovery require?

Two schedules suffice to minimise [ordinary waiting](TRANSFER_CONGESTION.md). Add a second demand before recovery. If the population must also minimise the worst number of users called on twice, it needs **at least 42 distinct schedules**. The exact minimum is open.

## A shared reserve for repeat demands

Each of 115 users requests service on 58 of 116 cues. Two different cues can arrive before the users recover. Each user active on both needs one extra unit of support. Let R count those users. A reserve of B units leaves max(0,R−B) unsupported. All distinct pairs are possible. No probabilities enter the guarantee.

Each user contributes 1,653 unordered cue pairs. The mean R over 6,670 pairs is 28.5, so the largest R is at least 29. A population can attain 29 while minimising ordinary waiting.

| Schedule family | Waiting per sweep | Largest R | Pairs exceeding 29 | Total unsupported over all pairs at B = 29 |
|---|---:|---:|---:|---:|
| Two opposing groups | 188,442 | 58 | 3,306 | 94,221 |
| Random eligible movers, seed 115 | 188,442 | 39 | 2,569 | 6,321 |
| Original pairwise-independent users | 190,095 | 29 | 0 | 0 |
| Complement construction | 188,442 | 29 | 0 | 0 |

The last three examples each have 115 distinct schedules. The way the schedules overlap matters. If the same cue may repeat immediately, the worst case instead includes its entire load. If the system recovers fully between cues, the added cost disappears.

## How to reach both limits

Start from the [116-pattern design](TRANSFER_PATTERNS.md). One cue is empty. Each other cue has 58 users and any two occupied cues share 29 users. Pick one occupied cue as the anchor. Move one request from each of the 57 users outside it to the empty cue, taking requests from different source cues. Each mover has 58 choices and fewer than 57 sources have already been taken.

Each move strictly reduces the mover's expected wait. All original overlaps can only decrease. The new group meets the anchor in zero users and every other original cue in at most 58−29 = 29. Final loads are 57 or 58. This supplies a path of private improvements. It assumes coordinated choice of movers and does not show that unrestricted competition finds the path.

## Why at least 42 schedules are necessary

For each ordered pair of users, including self-pairs, let x count shared cues. At minimum waiting, 58 cues have load 57 and 58 have load 58. Counting ordered users at each cue gives

    Σ x = 58(57² + 58²).

Count ordered pairs of distinct cues and ordered user pairs active on both. Since R ≤ 29,

    Σ x(x−1) = Σ R² ≤ 29 Σ R = 29 × 115 × 58 × 57.

For integer x, (x−28)(x−29) ≥ 0. Each identical pair of schedules contributes 870 to this expression. Summing it over all 115² user pairs bounds the number E of ordered identical pairs by 327. For class sizes c, E = Σ c². Since (c−2)(c−3) ≥ 0, we have E ≥ 5 × 115 − 6 times the number of classes. Thus at least 42 classes are needed.

For a single fixed schedule, sum x over its comparisons with all users. Its 58 cues each have at least 57 users, so the sum is at least 58 × 57. The corresponding sum of x(x−1) is at most 58 × 57 × 29. The same inequality bounds its identical copies, including itself, by four.

The [private incentive model](TRANSFER_INCENTIVES.md) tests whether individual changes discover those limits.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferRecovery.lean) verifies the capacity lower bound from the total, availability of a fresh source, the complement overlap bound and both diversity bounds given the counting identities above. The [exact check](../checks/verify_transfer_recovery.py) enumerates all cue pairs and tests all 115 anchors. Run `python3 -B checks/verify_transfer_recovery.py` at the root and `lake env lean Unification/Signalling/TransferRecovery.lean` in `lean/mathlib` with the import built.

**Thesis.** Limited recovery can make diversity economically necessary even when ordinary service rewards only balanced demand. This model counts different response schedules. It supplies no estimate of the number of biological cell types or independent dynamical dimensions.
