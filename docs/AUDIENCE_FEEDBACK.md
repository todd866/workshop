# What does a chooser need to remember to beat free diversity?

Suppose a chooser observes one response and can change its display before meeting another candidate. A record saying whether the first response matched the display earns nothing extra in this model. A record of the same size can do better if the chooser first asks whether the rival conventions predicted different answers.

**When the audience stays the same, switch only after a mismatch on a cue where the conventions disagree.** This one-bit flag earns 17.843 more score units than staying. Even the best policy using two match observations without their cue contexts earns only 6.680432. Both gains include the price of switching. Neither pays for gathering or processing observations.

## From a display to an observation

Use the two extreme audiences of the [growth model](POLARITY_GROWTH.md). The initial display is equally likely to suit either audience. A fresh candidate adopts it with probability 56/70 in the favourable state and 40/70 in the other. The latter averages one third full readers and two thirds partial readers. Otherwise the candidate uses the old one-cue rule. The chooser observes the test cue and response, with adoption hidden.

As in [display order](DISPLAY_ORDER.md), take three independent uniform test bits and independent errors at rate 0.1 or 0.2, with the two classes equally common and independent of learning. A candidate using three-bit parity misses with probability 0.318 averaged over classes. A candidate using the old first bit misses with probability 0.15 where the clean predictions agree and 0.85 where they disagree. Each kind of context occurs half the time.

| What happened on the probe | Favourable, per 5,000 | Unfavourable, per 5,000 |
| --- | ---: | ---: |
| Agree, miss | 711 | 615 |
| Agree, match | 1,789 | 1,885 |
| Disagree, miss | 1,061 | 1,365 |
| Disagree, match | 1,439 | 1,135 |

Pooling the two kinds of misses hides evidence pointing in opposite directions. The pooled counts reduce to 443 and 495 per 1,250. In the two-probe comparison the audience stays fixed and the two candidates respond independently conditional on it. Switching only after two misses is optimal among the sixteen binary decision tables on those observations.

## Why switch?

The second encounter scores 6,216 for a favourable alignment and 4,440 otherwise. Switching costs 149. One unit is 1/26,250 of the discrimination score. Let r be the probability the audience state persists between probe and decision, the same from either state. The choice does not affect that transition.

For an event with counts x and y per N in the two columns, the expected contribution of switching on that event instead of staying is

    [1776(2r−1)(y−x) − 149(x+y)] / (2N).

Add the contributions of the events on which a policy switches. This prices each action under the hidden states without assigning a bonus for learning. A free mixture of fixed labels has the same expected score as staying because the prior is symmetric. We average many independent pairs within a generation. The chooser selects its second action before seeing the second test cue.

* Above r = 450689/539904 (about 83.5%), switch on disagreement and a miss.
* Below r = 26063/179968 (about 14.5%), switch on disagreement and a match.
* Between those thresholds, staying is optimal. At either boundary the corresponding switch ties.

This is an advantage of within-individual response over a fixed choice when the relevant evidence is available cheaply. At full persistence, a cost of 17.843 units per decision for sensing, computing and retaining the flag would exhaust its advantage over free diversity. The model assumes a repertoire of policies. It does not derive their acquisition or identify the score with physical energy.

## Four inputs, one retained bit

With full persistence and an integer switching price from **117 through 222**, every proper subset of the three clean cue bits and the raw response fails to earn a positive switching gain. All four together suffice. Once computed, the useful record is a single flag. If the cue bits are x₁, x₂, x₃ and the observed answer is y, switch when

    (x₂ ≠ x₃) and (y = x₁).

The first condition marks conflict between the conventions. The second says that the response fits the old rule. The flag need only be retained until the decision, given the chooser already knows its initial convention.

To see why the price matters, drop the response or the first cue. The two audiences then give the same distribution over what remains. Drop the second or third cue instead and the best surviving event is agreement with the old rule. Summing the corresponding rows gives 2,850 versus 3,250. This event still predicts the audience, but switching on it pays only below 710,400/6,100. With all four inputs the conflict miss pays below 539,904/2,426. The integer window follows. Some lower-order observations remain informative throughout this window.

The comparison assumes fixed sensor subsets. A sensor that already reports the parity of two cues has done some of the processing upstream. The result imposes no lower bound of four on memory width, simultaneous measurements or anatomical parts.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/AudienceFeedback.lean) proves the payoff identity, pooled bound, event thresholds and persistent optimum plus the integer price window given the counts. [Python](../checks/verify_audience_feedback.py) reconstructs those counts from demonstrations and bit errors. It enumerates all 65,536 deterministic policies on eight cues and two outcomes at the endpoints, midpoint and both ties. It also checks all 256 policies per single raw input deletion at full persistence and the payoff slopes of every surviving observation. Within each row the four individual cues have identical conditional probabilities by symmetry. Randomising over actions cannot improve an expected score linear in those probabilities.

```sh
(cd lean/mathlib && lake build Unification.Signalling.AudienceFeedback)
python3 -B checks/verify_audience_feedback.py
```
