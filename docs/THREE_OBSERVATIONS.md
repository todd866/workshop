# What can a fourth observation teach a reader?

Two possible sources, A and B, are equally likely. Each of three observations names the true source with probability 7/13. Every pair of observations is independent conditional on the source. Should a reader trust the majority?

**The answer can be no even when every pair looks independent.** In one model the majority identifies the source in only 36.1% of trials. Picking the source named an odd number of times succeeds in 89.3%. The same pair statistics also permit a model where no reader beats following the first observation alone.

For a biologist comparing two responses, the practical question is which observations belong to the same underlying condition. A fourth weak observation can be useful even when nobody has labelled the first three. The calculation below assumes the condition persists. It makes no claim that a particular cell uses this rule.

## What the pairs leave open

Write 1 for a correct observation and 0 for an incorrect one. Conditional on either source, use the same law for the correctness bits. Work in integer counts out of 2,197, the cube of 13. Fix all three pair distributions to the independent values. The complete family is then as follows.

| Number correct | Ordered words | Count per word |
| --- | --- | ---: |
| 0 | 000 | x |
| 1 | 001, 010, 100 | 468 − x |
| 2 | 011, 101, 110 | 78 + x |
| 3 | 111 | 559 − x |

For instance, the first two observations must both be wrong in 468 cases. Choosing the count x for 000 leaves 468 − x for 001. Repeating the argument fixes every entry, including equality of counts within rows. All integer values from 0 through 468 work.

The reader sees names, so the two explanations of a word correspond to opposite correctness bits. Compare the count of the word with that of its complement. This gives the best rule for each x.

| x | Choose the source named… |
| --- | --- |
| 0 to 195 | an odd number of times |
| 195 to 279 | by the majority |
| 280 to 468 | an even number of times |

At 195 the two listed rules tie. Even the best rule then scores only 7/13. A reader that always takes the first name guarantees that accuracy throughout. At 216 the three observations are independent. At zero, majority gets 793 of 2,197 right and the odd rule gets 1,963.

## A reference without a known answer

Suppose each trial starts with a fresh, hidden, fair choice of source. Every unlabelled triple has exactly the same distribution for all x. Even unlimited observations of such triples cannot tell the reader which rule to use.

Keep the source fixed for one more observation, correct with probability 7/13 and independent of the first three given the source. For any observed triple, let a and b count its two explanations. The weights for the fourth observation naming A or B are proportional to 7a + 6b and 6a + 7b. Their difference is a − b. Predicting the fourth observation from the population frequencies therefore recovers an optimal decision about the source. This argument also works beyond the pair constraints.

In the table above the fourth name agrees with the odd rule with probability (15145 − 4x)/28561. That single frequency identifies x. Every three-coordinate projection of the four observations still has the same distribution across the family. If the fourth observation instead uses a fresh independent source, even the four together lose the distinction.

## How much experience helps?

Group the eight observed words into four complementary pairs. Keep a vote count for the fourth name after each word, reversing the vote for the complementary word. On a new triple predict from its counter, reversing again when appropriate. Break ties fairly. This procedure supplies the grouping and the memory. It does not supply a parity feature.

| x | Expected accuracy after 1,000 training trials | After 10,000 | Best with x known |
| ---: | ---: | ---: | ---: |
| 0 | 76.27% | 89.18% | 89.35% |
| 216 | 50.85% | 52.46% | 55.76% |
| 468 | 83.97% | 95.78% | 95.86% |

At 216, even after 10,000 trials this learner still loses to the first observation alone (53.85%). Learning a richer rule can cost more than it returns. The sign argument is related to [classification with noisy labels](https://arxiv.org/abs/1109.5231).

## Reproduce the checks

From the repository root, with Lean 4.36.0 and Python 3.10 or later, run

```sh
(cd lean/mathlib && lean Unification/CellBio/Origins/Triple.lean)
python3 -B checks/verify_three_observations.py
```

[Lean](../lean/mathlib/Unification/CellBio/Origins/Triple.lean) checks the family, optimality regions, guaranteed score, hidden distribution, reference and prediction argument. The namespace is `Unification.CellBio.Origins.Triple`. The score `credit` counts both source assignments, so divide by 4,394. Each theorem prints its axiom dependencies.

[Python](../checks/verify_three_observations.py) enumerates the 469 laws and 256 deterministic readers, checks the projections and fresh-source control, and evaluates training accuracy by a floating-point recurrence. The first printed list after x gives the counter results after 100, 1,000, 10,000 and 100,000 trials. The second uses the known family and estimates the best region from the agreement frequency. A separate probability calculation checks the counters at 100 trials. The training table is numerical. Neither check requires experimental data.
