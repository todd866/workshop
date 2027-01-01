# How much can a population afford to spend on a short memory?

For continuous protection in the [twelve-unit model](ECHO_SEED.md), one rule wins across every initially leading mixture when upkeep costs less than about **0.314 population reads per reserved interval**. If only the final state matters, no single rule in the tested family wins across every mixture even at zero upkeep.

## What the receiver buys

Keep the 36 updates and five labels. A copy takes one random read. A vote overrides it when two extra reads agree. All reads sample with replacement. Writes go to a random unit and redraw uniformly with probability 1/5. The initial leader is known to the scorer. The receiver has no designated target.

Reserve L intervals of reliable memory. Copy the first read and either store it immediately or wait for two consecutive matching reads to lock a reference. During the search, copy and keep the latest candidate. After locking, spend the vote on the first mismatch. If unused, spend it unconditionally at update L+1. Copy thereafter. This gives 70 rules over L from 1 through 35. A reservation costs Lr even if the vote happens early. The full bill is 38+Lr read equivalents. Setup, comparison and control are otherwise free. This is a resource exchange rate, with no conversion to heat.

The competitor sees the population counts for free before each draw, including the identity of the original leader. It can optimise timing separately for every start. It commits to a vote count k between 0 and 36 before each run and can randomise that count across runs. It pays 36+2k reads, matching the receiver's budget on average. It must decide whether to vote before seeing the first sample. The receiver can condition on that sample. Giving both sides the same within-update information would change the comparison.

## Which objective favours maintenance?

For continuous protection the original leader must stay strictly ahead after every write. For recovery it need only lead at the end. Rivals are interchangeable, leaving 37 initially leading mixtures.

| Upkeep per interval | Most mixtures won by one rule, continuous | Most mixtures won by one rule, recovery |
|---:|---:|---:|
| 0.01 | 37 | 34 |
| 0.10 | 37 | 27 |
| 0.25 | 37 | 20 |
| 0.50 | 25 | 9 |

The table limits reservations to Lr ≤ 2. The break-even search below removes that restriction.

**Confirm a repeated phase and reserve nine intervals.** This rule tolerates the greatest upkeep across all starts for continuous protection. Its limiting mixture is (5,2,2,2,1). At the crossing both sides succeed about 10.868% of the time. The competitor takes ten votes on 24.127% of runs and zero on the rest. The mean bill is about 40.825 reads. The common strict advantage ends at a rate between 0.313931 and 0.313932. The limiting rate concerns this family and budget contract. It does not select a biological memory lifetime.

## How to check the boundary

For each initial mixture calculate the best success probability y(k) by backward induction over remaining updates and remaining votes, taking the larger expected continuation before sampling. For a memory score S above y(1), find the smallest mean vote count x attaining S by interpolating pairs of counts. Check that the line through the winning pair has positive slope and lies above every y(k). Any lottery with mean below x must then fall short, and the pair attains equality. The upkeep crossing is 2(x−1)/L. If y(1) already matches or beats S, there is no strict advantage at zero cost. Minimise the crossing over starts and maximise over rules. For recovery each rule has at least one start where y(1) already suffices.

[Lean](../lean/mathlib/Unification/Signalling/EchoUpkeep.lean) verifies the sum bound for an affine certificate and the accounting identities. The [exact calculation](../checks/verify_echo_upkeep.py) checks the supporting lines and the numerical boundary using integers and rational arithmetic. It also compares fixed schedules with one or two votes. Run `python3 -B checks/verify_echo_upkeep.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoUpkeep`.

**Biological thesis.** Preventing even a brief interruption and restoring a response by a deadline can favour different investments in memory. A useful empirical comparison would track both outcomes for the same trajectories. Protecting the initial label is the chosen task. Its value to the organism is an independent question.
