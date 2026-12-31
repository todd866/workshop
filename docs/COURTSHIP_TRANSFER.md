# When can an arbitrary display reward learning?

Imagine that one group favours a particular response to a courtship cue. Another favours the opposite response. A newcomer watches four demonstrations and then faces a new combination of cues. What could a chooser learn from the reply?

In this model either display can be correct. The transferable skill is learning **which changes in context reverse the answer**. Swapping every accepted display leaves that skill equally useful. Assigning independent answers to every context destroys the advantage.

## Four demonstrations

There are three binary cues and two displays. Draw a starting answer and three switches independently by fair coins. Each active cue flips the answer if its switch is on. This gives 16 possible conventions, the affine Boolean functions of three inputs. A learner knows this family but has to infer the local rule. A comparison learner keeps only the number of positive demonstrations when answering new questions. Both know the training and test contexts and can replay demonstrated answers.

| Training contexts | Full learner on a new context | Best count learner |
| --- | ---: | ---: |
| 000, 100, 010, 001 | 100% | 68.75% |
| 000, 100, 010, 110 | 50% | 50% |

In the first row each switch can be read separately. In the second, the last cue never appears. Flipping its switch changes every unseen answer without changing any demonstration. The same alternatives cover all 70 sets of four contexts. There are 56 affine bases and 14 planes.

For the first row the new answer is the parity of three of the four demonstrated answers. Group the 16 possibilities by the total number of positive demonstrations. The numbers of correct guesses available to the best count learner are 1, 3, 3, 3 and 1, giving 11/16. The learner with access to the associations could implement this with a small circuit. The task alone cannot identify general intelligence.

As a control, independent random answers across the eight contexts leave both learners at chance. If exactly four answers must be positive, the count itself becomes informative. Both learners then score 22/35 under a uniform random balanced table. Among balanced affine rules on a basis they score 1 and 9/14 respectively.

## Who pays for the test?

On a basis, let each success earn V, with N novel tests and R repeats. If the full learner pays an extra C per test, its expected advantage is positive exactly when

    5 N V > 16 (N + R) C.

A common display cost cancels between participants. It can still deter entry. A difference in the cost of imitation would change the comparison.

Now a chooser samples two candidates independently. On one novel test the chooser takes the sole successful candidate and breaks ties fairly. In a mixed pair the full learner wins with probability 21/32. If its population share is p and matching with it is worth an extra W, the expected gain over random choice before the test cost is

    (5/16) p (1 − p) W.

Testing pays most at equal frequencies. No composition justifies a cost of 5W/64 or more under strict improvement. The model assumes that the chooser values the skill. With W = 0, even a perfect demonstration gives no incentive to pay for the test. The model supplies neither heritability nor a population trajectory.

## Biological interpretation

[Lande (1981)](https://doi.org/10.1073/pnas.78.6.3721) models joint evolution of preferences and traits. Here the local convention is given. [Lachmann, Számadó and Bergstrom (2001)](https://pmc.ncbi.nlm.nih.gov/articles/PMC60846/) distinguish the cost of deviation from expenditure observed at equilibrium. The common cost above is only one special case.

In budgerigars, observing successful problem solving changed subsequent preferences. The [critique](https://www.sciencedirect.com/science/article/abs/pii/S0003347220300889) and [authors’ reply](https://www.sciencedirect.com/science/article/pii/S0003347220301305) explain why preference for a performance leaves open which ability matters. A useful comparison would hold the number of demonstrations and rewards fixed, vary whether the demonstrations identify a rule, and separately score familiar and novel contexts. The numerical predictions here apply to the toy task.

## Reproduction

[Lean](../lean/mathlib/Unification/Signalling/CourtshipTransfer.lean) checks the two example geometries, reversal symmetry, optimisation given the count table, and the payoff inequalities. [Python](../checks/verify_courtship_transfer.py) derives the counts and enumerates all training sets and held-out contexts under four priors. From the root with Lean 4.36.0 and Python 3.10+ run

```sh
(cd lean/mathlib && lean Unification/Signalling/CourtshipTransfer.lean)
python3 -B checks/verify_courtship_transfer.py
```

[What happens when both populations change?](COURTSHIP_DYNAMICS.md)
