# How long does a finite population remember a phase?

Nine readers start in unanimous agreement. After the cue disappears, each reader copies one member or asks three members to vote. With 80% survival the median wait until any competing phase first takes a strict majority is nine rounds for copying, fifteen for voting and twenty-five for voting with three distinct sources. A majority can change back. These are model rounds, with no calibration to cells or elapsed time.

## Reuse a finite panel

Keep the [five-phase vote](ECHO_REGENERATION.md). Each of N members samples the old panel independently, including itself among eligible sources. For three ordered samples use the second if it matches the third, otherwise the first. Each output survives independently with probability r, otherwise it is redrawn uniformly from all five phases. Replace all members simultaneously. Distinct sampling excludes duplicates within one vote. Different voters can still share sources.

Let i count members in one phase and S be the sum of squared phase counts. Among N³ ordered triples with replacement, iN² − iS have the first reading in this phase and the last two different. Another Ni² have the last two in that phase. Excluding repeated indices subtracts (3N−2)i winning triples because the repeated index decides the outcome. Divide by N³ or N(N−1)(N−2) respectively to get the corresponding vote probability v. Each next count vector is multinomial with probabilities rv + (1−r)/5.

## When can the first vote increase bias?

Start this calculation with independent panel entries with probability (1+4b)/5 of the target phase and (1−b)/5 of each other phase. With replacement the probability of distinct indices is d = (N−1)(N−2)/N². A repeated index contributes the original bias. Three distinct indices give the independent vote. Hence the mean bias B of a single new reading satisfies

    80(B−b) = b [r(80+25d) − 80 − rd(8b−3)²].

At r = 4/5 some positive bias grows exactly when N² − 15N + 10 > 0, first at N = 15 for N ≥ 3. The best fractional gain is at b = 3/8. Arbitrarily small biases still shrink at this survival rate. Requiring three different sources gives d = 1 for every N ≥ 3. Descendants share ancestors, so iterating this marginal formula would give an unjustified prediction.

## Exact population calculation

Now start from unanimity and propagate the entire count distribution. Keep the original phase separate and sort the other four counts. Permuting rivals leaves the total transition mass into each sorted class invariant. For first passage, discard mass entering a rival majority after each step. The median is the first step with at most half the initial mass left.

| N | Copy | Vote with replacement | Vote with distinct sources |
|---:|---:|---:|---:|
| 3 | 5 | 6 | 14 |
| 5 | 7 | 9 | 17 |
| 7 | 8 | 12 | 21 |
| 9 | 9 | 15 | 25 |

For nine members, the choice of observation changes how the comparison reads.

| Rule | Original majority at round 20 | Rival majority at round 20 | Rival majority at least once by round 20 |
|---|---:|---:|---:|
| Copy | 10.79% | 38.14% | 92.21% |
| Vote with replacement | 31.33% | 42.22% | 65.41% |
| Vote with distinct sources | 53.53% | 31.74% | 42.04% |

Voting with replacement delays the first rival majority relative to copying, yet a rival majority is more likely in the round-20 snapshot. Voting also reduces the chance of a split panel. A single observation cannot reveal how often the population changed allegiance.

**Thesis.** A defence may preserve an acquired reference by consulting several sources. The distinction between three contacts and three different sources matters even when the rule and noise are identical. The original reference defines fidelity here. An environmental change could make a rival response useful. No sensing cost, routing cost, fitness or heat advantage follows from this comparison.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/EchoRecurrence.lean) checks the count identities, gain factorisation, reduction at 80% survival and integer cutoff. The probability interpretation is on paper. Run `lake build Unification.Signalling.EchoRecurrence` from `lean/mathlib`.

[Integer calculation](../checks/verify_echo_recurrence.py) enumerates ordered triples for every count vector at the four sizes, checks both sampling rules, verifies transition masses and the copying mean, and propagates 40 rounds without sampling error. Run `python3 -B checks/verify_echo_recurrence.py` from the repository root.
