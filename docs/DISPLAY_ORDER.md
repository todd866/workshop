# When does a chooser benefit from a higher-order display?

Two candidates see the same situation with different reliability. Both know the local convention. A chooser knows the true cues and checks whose response fits them. Which convention makes the two performances easiest to distinguish?

**A parity rule on some subset of cues always attains the best score in this model, even when the chooser can use any Boolean rule.** The subset size can increase as both performers become more accurate. It can also drop to zero if reading the display costs enough.

## Choice and cost

Take a uniform vector of independent binary cues. Each candidate flips each cue independently with error probability e or f, where 0 ≤ e ≤ f ≤ 1/2. Both apply the same rule to their impressions. Let a = 1 − 2e and b = 1 − 2f. Score a rule by twice the difference in success probabilities, less c times its total influence. Total influence counts the expected number of individual cue reversals that change the answer. It prices sensitivity. It is neither circuit size nor measured energy.

This score also has a mate-choice interpretation. If only one candidate succeeds, choose that candidate. Break ties fairly. The better candidate's chance of selection exceeds one half by half the difference in success probabilities. Thus the gross score is four times this excess in a mixed pair. A common expenditure by both candidates does not by itself measure the chooser's cost.

## Where the order comes from

Represent answers by signs. Every Boolean rule has squared Walsh coefficients summing to one. Under independent errors, a component involving k cues retains correlation aᵏ or bᵏ with the correct answer. Its total influence contribution is k times its squared coefficient. The net score is therefore a weighted average of

    S(k) = aᵏ − bᵏ − ck.

No average can exceed its largest term. The product of the signs on a maximising subset puts all the weight on that term. Reversing every answer or permuting the cues gives an equally good convention. The optimiser need not be unique. For the underlying analysis see [O’Donnell, Analysis of Boolean Functions](https://arxiv.org/abs/2105.10386).

An additional cue pays precisely if (1−b)bᵏ > (1−a)aᵏ + c. In particular, with a = 1−t, b = 1−2t and c = 0, every step with 4tk < 1 improves the score for 0 < t ≤ 1/2. Hence any finite target order can be reached as a lower bound on the optimum with enough available cues and sufficiently small errors. At a fixed price, no rule beats a constant once c ≥ a−b. Below that price even one cue beats a constant.

| Error rates | First best order at zero price | At price 0.05 |
| --- | ---: | ---: |
| 20% and 40% | 1 | 1 |
| 10% and 20% | 3 | 2 |
| 5% and 10% | 6 | 2 |
| 2.5% and 5% | 13 | 0 |

The table compares orders 0 through 64. In the bottom right, one cue ties the constant. If all cues instead reverse together for each candidate, the gross advantage is at most 2(f−e), attained by one cue. A test using several cues cannot amplify that common error.

## What follows for biology?

The [earlier transfer task](COURTSHIP_TRANSFER.md) asked what a candidate could learn. This calculation asks what a chooser could gain from a convention once both candidates know it. Better perception can favour more demanding tests even as the gap in single-cue accuracy narrows. The calculation assumes access to the true cues, a common rule, specified errors and the ability to choose among rules. It derives an optimum. It leaves open the evolution of that convention, the cost of learning it and whether any animal performs such a test.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/DisplayOrder.lean) uses the existing CubeFourier library to prove the score expansion, attainment, optimality, step comparison, sufficient escalation condition and price threshold. The model defines the price using spectral total influence. [Python](../checks/verify_display_order.py) independently flips input bits, counts answer changes and checks all 65,536 four-cue rules under both noise models at the eight table settings. From the root with the pinned Mathlib dependencies available, run

```sh
(cd lean/mathlib && lake build Unification.Signalling.DisplayOrder)
python3 -B checks/verify_display_order.py
```
