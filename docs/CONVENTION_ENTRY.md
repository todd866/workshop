# Can a better display spread when nobody recognises it?

At 10% and 20% cue error, the [display-order model](DISPLAY_ORDER.md) gives a one-cue convention a discrimination score of 0.200. A three-cue parity scores 0.296 when both sides use it. But a rare chooser testing three cues among candidates still using one scores zero. Its chance of picking the better candidate in a mixed pair is exactly one half.

## What holds a shared convention in place?

With independent errors, uniform inputs and a shared parity rule, no candidate can improve gross agreement by changing alone. Nor can the chooser increase the gap between the two accuracy classes by changing alone. This holds against any Boolean alternative. A mismatched parity on a different subset of cues has zero correlation with the accepted answer, since two distinct Walsh characters are orthogonal. The claim concerns the same distribution of contexts for both classes. Costs or a change in the contexts can alter the incentives.

With two conventions and random encounters, the new chooser does better when pH exceeds (1−p)G. Here p is the fraction of candidates using the new rule, G the old discrimination score and H the new one. In the example this requires p > 25/62. For candidates with 10% error, matching a three-cue chooser gives correlation 0.512 against 0.8 for a one-cue match. A candidate prefers the new convention only above a new-chooser fraction of 25/41. A better test for the chooser can be harder for the performer.

## A route through learning

Suppose the chooser demonstrates four contexts without error. A flexible candidate uses the unique compatible [affine convention](COURTSHIP_TRANSFER.md) if there is one, otherwise retaining the old rule. Test on an independent uniform context, which may repeat a demonstration. Both ability classes have the same proportion of flexible candidates. The new rule has no existing users.

| Four demonstrations | Chance of identifying the rule | New chooser score if all can learn |
| --- | ---: | ---: |
| Uniform distinct contexts | 56/70 | 0.2368 |
| Independent draws allowing repeats | 1,344/4,096 | 0.097125 |

The same number of demonstrations can thus favour either convention. With distinct contexts and no extra cost, over 125/148 of each ability class must already be able to learn. With universal learning the chooser can pay an extra cost strictly below 23/625 in score units. The old rule is the fallback, so a chooser retaining that convention keeps its full score even after ambiguous demonstrations.

This mechanism assumes latent learning ability and a shared family of possible rules. It shows how examples can substitute for an established audience, while leaving the initial spread of flexibility open. A population below the threshold may never reach it by selection for this particular task alone.

## Checks

[Lean](../lean/mathlib/Unification/Signalling/ConventionEntry.lean) proves the unilateral bounds, mismatch, learning from the canonical basis and the payoff comparisons. [Python](../checks/verify_convention_entry.py) enumerates unilateral alternatives on three cues, compatible conventions and both sampling laws. From the project root with Mathlib installed and Python 3.10+ run

```sh
(cd lean/mathlib && lake build Unification.Signalling.ConventionEntry)
python3 -B checks/verify_convention_entry.py
```
