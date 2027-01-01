# When should a population spend its extra reads?

In the [withdrawal model](ECHO_RENEW.md), a single well-timed comparison can capture nearly half the advantage of inspecting the population at every update. The gain is small enough that two extra reads spent on another vote can do better.

## One vote over 36 updates

Twelve units carry one of five labels. A copy samples one unit. A vote samples three with replacement and uses the first unless the other two agree. Either result survives with probability 4/5, otherwise it becomes uniform. Overwrite one uniformly sampled unit. The original source is absent.

Spend exactly 38 reads on 36 updates. This buys one vote and 35 copies. A fixed schedule picks the voting time in advance. A threshold policy counts carriers of the old response once and chooses between two times. Full feedback observes all five counts before every action. Observation is initially free.

For each objective we deliberately selected the starting mixture with the largest absolute full-feedback gain over the best fixed schedule among the 37 initially leading mixtures up to rival permutation. The first count is the old response. Ties fail the lead test.

| Success criterion | Start | Fixed | One threshold | Full feedback | Fixed with 40 reads |
|---|---|---:|---:|---:|---:|
| Lead continuously | (11,1,0,0,0) | 64.3284% | 64.4219% | 64.5244% | 65.1700% |
| Lead at the end, allowing recovery | (6,5,1,0,0) | 40.3425% | 40.4724% | 40.6263% | 40.5462% |

For continuous protection, the best fixed vote is update 16. After ten copies, vote on update 11 if fewer than eleven carriers remain. Otherwise wait until update 22. For recovery, the best fixed vote is update 21. After 22 copies, vote on update 23 if at least five carriers remain. Otherwise wait until update 36. These rules maximise success within the tested class of one count threshold before the vote. A single bit can be expensive to obtain. If it costs two additional reads, both rules lose to the best fixed pair of votes among all 630 pairs. Full feedback still wins in the recovery example if its observations are free.

## What information buys

For two continuation schedules A and B with the same prefix, let (a,b) be their successful path weights when the bit is zero and (c,d) when it is one. Use one common denominator including the probabilities of the bit values. Suppose a ≥ b and d ≥ c. The gain from branching over the better of those two fixed schedules is min(a−b,d−c). If the same schedule wins in both rows, the bit is useless. Independent flips with probability e cost e times (a+d−b−c) in the same units. Against the globally best fixed schedule, the two reported rules retain an advantage below approximately 35.41% and 38.38% flip probability respectively.

In nine shorter tests with ten updates a bit recording whether the most recent write carried the defence never improved on fixed timing. Even full feedback tied in eight cases. Its remaining gain was about 3.26 billionths in probability.

## Verification and interpretation

[Lean](../lean/mathlib/Unification/Signalling/EchoSchedule.lean) verifies the branching, price and flip identities. The [exact Python calculation](../checks/verify_echo_schedule.py) separately propagates integer path weights. Copy transitions are rescaled to the same denominator as votes. At each remaining horizon and vote count, compare the weighted optimal continuation after copying with that after voting. Drop paths that lose the lead only for continuous protection. With horizons through 36 and both actions available, waiting strictly wins in 1,787 of 23,310 initially leading state and budget combinations for continuous protection and 4,910 for recovery. These counts weight combinations equally, irrespective of encounter probability.

Run `python3 -B checks/verify_echo_schedule.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoSchedule`.

**Biological thesis.** A cheap local measure of recruitment could guide intermittent reinforcement. The objective determines which distinction matters. A long-lived defence need not benefit its host. The receiver, clock and threshold are supplied, and the calculation counts reads without assigning a heat cost.
