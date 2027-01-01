# Can a receiver learn what to trust without seeing the original?

A third report can teach a receiver which rule to use on a different source. At 8% error in this model, the third report must revisit the same source with probability above 10/39 to make switching worthwhile. Below that threshold the reports can still carry evidence about the environment.

## One training encounter

Use the two extreme [matched pair laws](ECHO_COMMON.md), A with t = 0 and B with t = q/2. Pick one environment with equal prior probabilities and keep it fixed. Each training block draws an independent uniform hidden phase X. Obtain two reports Y,Z from that environment. A third report W independently reads X with probability r and otherwise reads a fresh uniform phase. Its channel reports the source correctly with probability 1−q and distributes errors uniformly over the four alternatives.

Every pair among Y,Z,W has exactly the same distribution in A and B. For Y,Z this is the original construction. For either report paired with W the common single-report channel and source retention determine the pair. Recording at most a preselected pair per independent block leaves the likelihood of every such transcript identical. This restriction excludes choosing a pair after inspecting the whole triple.

## Which distinction should survive?

On a fresh test source in the same environment, keep a common report on agreement. On disagreement the two available actions are to take one reported label or one absent label. Fix any tie convention. To choose a rule from a training word, let a and b be its probabilities in A and B. Taking an absent label pays 1/3 in A and zero in B on test disagreement. Taking a reported label pays zero in A and 1/2 in B. Thus store the instruction to choose an absent label exactly when 2a > 3b. The optimal choice separates by word, covering every deterministic binary mapping of the 125 training words. Randomisation cannot improve a linear payoff.

At q = 0.08 the resulting instruction is especially simple. Switch only when **all three training labels differ** and r > 10/39. The calculation checks the word margins at both endpoints and the crossing. Each margin is affine in r. At equality the receiver can keep the default. The action set and objective are supplied. The set of words that trigger a switch is derived.

## Learning from repeated encounters

Wait for the first training disagreement Y ≠ Z. Until then use the reported-label default. After that disagreement, store one bit indicating whether W was outside the reported pair. For this policy, use the absent-label rule if the bit is set. No test feedback or original phase is given to the learner.

Conditional on a training disagreement, the probabilities of W matching either report are

    hA = r q/2 + (1−r) 2/5
    hB = r (1−3q/4) + (1−r) 2/5.

The gain in accuracy on a fresh test over always taking a report is q[13r(4−5q)−12]/240 after acquisition. With at most n independent training blocks multiply that gain by 1−(1−q)ⁿ. The policy stops learning at its first disagreement. It need not be optimal for a long history.

| Same-source probability at q = 0.08 | Best environment classification from one block | Test accuracy after first training disagreement |
|---:|---:|---:|
| 0 | 50.00% | 91.60% |
| 1/4 | 51.35% | 91.99% |
| 1/2 | 52.70% | 92.38% |
| 1 | 55.40% | 93.16% |

The default scores 92%. The first two rows illustrate the cost of switching on weak evidence. At r = 1, one training block buys 92.0928% average test accuracy, eight buy 92.5647% and 36 buy 93.1023%. A training disagreement takes 12.5 blocks on average. The bit stores a decision after training. Obtaining it requires comparisons and transient storage.

## Verification and biological thesis

[Lean](../lean/mathlib/Unification/Signalling/EchoRevisit.lean) checks the contrast, transfer identity and equal-likelihood implication. The [exact calculation](../checks/verify_echo_revisit.py) enumerates all triples, compares pair tables, scores test actions and optimises the one-block decision at the specified parameters. Run `python3 -B checks/verify_echo_revisit.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoRevisit`.

A biological comparison could hold individual report reliability fixed and vary the chance of returning to the same source. The model predicts a distinction between detecting a change in the environment and benefiting from a different response. It leaves the physical acquisition of the comparator and persistence of the environment open.
