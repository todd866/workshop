# Can identical pair statistics conceal a reversal in what to trust?

Yes. In a five-phase model, two readings disagree. In one environment neither can be the original. In another, one of the two must be the original. Each pair of variables has the same joint distribution in both environments.

## A single contact

Let X denote an original phase, Y the new memory phase and Z the phase used to generate a comparison tag. Start X uniformly. Given X, assign the following probabilities and choose all new distinct labels uniformly without replacement from the four alternatives.

| Pattern | Probability |
|---|---:|
| All equal | 1−q−t |
| Only Y differs | t |
| Only Z differs | t |
| Y and Z change together to the same phase | t |
| All three differ | q−2t |

Require 0 ≤ 2t ≤ q and q+t ≤ 1. Every pair disagrees with probability q. Each specified equal pair has probability (1−q)/5 and each specified unequal pair has probability q/20. This equality of pair laws assumes the uniform starting label. The conditional error rates hold for every X. The construction illustrates the [distinction between pair and higher-order information](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.91.238701).

At q = 8%, a receiver with access to both full outputs should keep their common value on agreement. When they disagree, each reported label has posterior probability t/q of being the original and each absent label has probability (q−2t)/(3q). The decision changes at t = q/5.

| Coupling | Trust Y | On disagreement choose an absent phase |
|---|---:|---:|
| t = 0 | 92% | 94.67% |
| t = q/5 | 92% | 92% |
| t = q/2 | 92% | 88% |

These are unconditional accuracies. The population receiver below sees only a tag of Z, so it cannot generally execute this full-output decision.

## The same warning rate, different consequences

Apply the [randomly relabelled tag](ECHO_WARNING.md) to Y and Z. Restart on disagreement of their tags. Let d be the probability of separating any two distinct labels. Per contact, the total alarm probability is dq. False alarms have probability dt and missed changes have probability q(1−d)+dt. These last two probabilities are joint event rates. For the 2+2+1 tag, d = 0.8. At q = 8% both extreme models raise alarms 6.4% of the time. Half are false at t = q/2 and none are false at t = 0. The blind warning reset bound is identical under the fixed eight-contact convention.

Use fresh independent contacts conditional on the current phase. Run the [nine-interval confirmation policy](ECHO_UPKEEP.md) against the 40-read comparison controller. The tag source is a noisy channel from X. Its correlation with the disturbance to Y varies. No source identity or access to X enters the decision. The confirmation status and tag comparison operation remain reliable.

| t/q | Actual phase change rate where the first mixture loses its advantage | Continuous survival from twelve identical units at q = 8% |
|---:|---:|---:|
| 0 | 10.0552% | 75.004% |
| 1/4 | 7.1099% | 74.881% |
| 1/2 | 5.4861% | 74.766% |

The shift in the cutoff is much larger than the change in absolute survival. At q = 8%, moving down each row reduces survival for all 37 starts. Only one start loses the comparison. These are matched one-contact laws. The distribution of populations changes over time, so arbitrary later pair observations need not match.

## Verification and biological thesis

Put w = dq and z = q+dt. The three outcomes are restart with probability w, silent change with probability z−w and unchanged continuation with probability 1−z. By symmetry a silent change chooses uniformly among the other four phases. The [earlier recursion](ECHO_COLLISION.md) therefore applies with effective swap probability 5z/4 and detection probability w/z in the tested range. These are computational parameters. The actual change probability remains q.

[Lean](../lean/mathlib/Unification/Signalling/EchoCommon.lean) checks the pair identities, likelihood margin and reduction algebra. The [exact calculation](../checks/verify_echo_common.py) enumerates ordered triples, tag permutations and decoder decisions, then checks population responses and rational crossing brackets. Run `python3 -B checks/verify_echo_common.py` and, from lean/mathlib, `lake build Unification.Signalling.EchoCommon`.

A biological test would record the original state, its successor and a warning source on the same events. Separate pair measurements can miss whether the warning and the protected state fail together. The model supplies the joint disturbance and does not derive a molecular cause.
