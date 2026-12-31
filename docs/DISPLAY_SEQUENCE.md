# Can changing the order of examples reverse selection?

Yes, even if the learner keeps the same memory, sees the same four examples and pays the same cost. In the [joint decision model](JOINT_QUESTIONS.md), one third of candidates have full memory and two thirds carry a cheaper record. A rare chooser evaluating a new three-cue display can gain or lose depending on the order in which candidates see examples.

## Which examples survive in memory?

Keep the original uniform draw of four distinct contexts from eight. Sort every draw by one fixed ranking of the eight contexts. Use the same ranking regardless of the answers. The candidate knows the contexts and adopts a convention only if the four examples determine it and the retained answers identify a single word. Otherwise it keeps the old convention.

Of 70 draws, 56 identify the affine rule if all answers are available. For a three-cue parity rule, 32 of these give one or three positive answers. All the jointly optimal two-bit readers identify these. The remaining 24 split evenly between positive and negative answers within each draw.

The exhaustive search finds eight ways to recognise a subset of the balanced words while maximising the ecological scores for both two and three questions. Each recognises a word precisely when one particular position has one particular value. Thus a reader that requires a positive first answer can recognise all 24 balanced cases if positive contexts happen to come first, or none if they all come last.

## When does this matter?

If a of the 24 balanced cases are recognised, the chooser's discrimination score is

    (37/125) × (56 + 2(32+a)) / 210.

It beats the old score of 1/5 exactly when a ≥ 11. Across 40,320 rankings and eight recognition policies, 192,768 of 322,560 pairs pass. This fraction describes a uniform enumeration. It gives no estimate of how often a natural population encounters each ordering.

## A convention with two equally useful names

A chooser can swap the positive and negative labels throughout an encounter, including its final evaluation. Matched discrimination stays the same under this swap given the model's symmetric cue errors. Assume the ranking stays fixed, both versions have the same cost, and candidates have no extra cue telling them which label was chosen.

Each balanced case recognised under one version is missed under the other. If the chooser uses each version half the time independently of the draw, the partial reader therefore recognises 44 of 70 cases on average for every ranking. This recovers the [random order result](JOINT_QUESTIONS.md) without changing the examples. More generally the chooser beats the old convention for every ranking and every jointly optimal reader exactly when its probability of using the first version lies strictly between **135/296 and 161/296**. The endpoints permit a tie.

The model gives a reason to maintain variation in an arbitrary feature of a display when the audience's recording habits are unknown. If those habits are known and fixed, choosing the better label consistently can do better. The calculation leaves the origin and cost of randomisation open.

## Verification

[Lean](../lean/mathlib/Unification/Signalling/DisplaySequence.lean) proves the fixed threshold, the equal mixture and the robust interval conditional on the counts and complementary recognition. [Python](../checks/verify_display_sequence.py) exhausts the record partitions and rankings, then checks all mixtures with denominator 296. Run from the repository root with the pinned dependencies and Python 3.10 or later.

```sh
(cd lean/mathlib && lake build Unification.Signalling.DisplaySequence)
python3 -B checks/verify_display_sequence.py
```
