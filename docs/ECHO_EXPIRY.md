# When does a useful decision become a liability?

In the [three-report model](ECHO_REVISIT.md) a fresh decision can help even when retaining it until the next informative encounter makes the receiver worse off. At environmental retention 0.75, discarding the decision after five updates changes the long-run accuracy gain from −0.0497 to +0.1290 percentage points before costs.

## Two kinds of persistence

A training revisit here always returns to the same source within an encounter. Across encounters the hidden phase is fresh. The environment determines the joint law of the reports. Between updates it persists with probability ρ, otherwise redraw it uniformly from A and B, including the previous environment. Start with equal probabilities. The probability of the same environment next time is (1+ρ)/2.

Each tick the receiver first answers using its existing rule. When the first two reports disagree, it may obtain a third report to set the rule for later ticks. It never sees the correct label. The disagreement rate q = 2/25 is the same in both environments. The default takes a reported label and scores 92%. An alternative instruction chooses an absent label on disagreement. The training rule sets this instruction when the third report matches neither of the first two. Its probabilities conditional on training disagreement are 0.96 in A and 0.06 in B.

## Age of a rule

The advantage of the alternative on a new task is q/3 in A and −q/2 in B. After j transitions, the difference between the two environment masses associated with the stored instruction has contracted by ρʲ. Averaging over both possible training outcomes gives the gain over default

    g(j) = (75ρʲ − 17)/5000,   j ≥ 1.

Thus even the first future use needs ρ > 17/75. If the receiver replaces its decision at every disagreement, the stationary probability of age j is q(1−q)ʲ⁻¹. Averaging ρʲ gives qρ/[1−(1−q)ρ]. The resulting gain is positive exactly when ρ > 425/541.

With a charge h per active interval, retain through the last age with g(j) > h. This maximises net gain among age cutoffs for this replacement rule because later gains decrease and retirement does not change future sampling. Let c be the charge for one third report, in units where a correct answer is worth one. The long-run net gain is

    Σⱼ q(1−q)ʲ⁻¹ max(g(j)−h, 0) − qc.

If that is negative, always using the default does better. No heat conversion is assumed. A timer, comparator and opportunity to revisit are supplied.

| ρ | Last beneficial age | Replace only, gain in percentage points | With expiry, gain in percentage points | Break-even c |
|---:|---:|---:|---:|---:|
| 0.50 | 2 | −0.229 | 0.035 | 0.00442 |
| 0.75 | 5 | −0.050 | 0.129 | 0.01613 |
| 0.90 | 14 | 0.288 | 0.349 | 0.04363 |
| 0.95 | 28 | 0.565 | 0.577 | 0.07211 |
| 0.99 | 147 | 0.992 | 0.992 | 0.12398 |

Gains use c = h = 0. Buying every third report but discarding it on agreement costs c instead of qc per tick. At ρ = 0.90 and c = 0.01, selective sampling earns about 0.269 percentage points net. Buying every report loses about 0.651 points.

## A different clock

A receiver can instead wait for one disagreement, then suspend learning for L uses. The waiting period takes 1/q ticks on average. For a training charge C, the long-run gain is [Σⱼ₌₁ᴸ(g(j)−h)−C]/(1/q+L). With ρ = 0.90 and h = 0, the best fixed duration is eight at C = 0 and thirteen at C = 0.05. Expensive retraining favours longer use here. No positive return survives a charge of 0.05652. This compares fixed durations independent of what the rule says.

[Lean](../lean/mathlib/Unification/Signalling/EchoExpiry.lean) checks mass propagation, the gain identity, duration comparison and rolling boundary algebra. The [exact calculation](../checks/verify_echo_expiry.py) obtains training probabilities from the triple model, checks stationary masses, sums finite gains and compares with the geometric formula. Run `python3 -B checks/verify_echo_expiry.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoExpiry`.

**Biological thesis.** A persistent protective response can lose its value even when the original observation was informative and memory remains intact. Varying environmental persistence separately from storage reliability distinguishes obsolete information from damaged information.
