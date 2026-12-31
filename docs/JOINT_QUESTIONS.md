# When is a more flexible reader worth keeping?

A reader can get almost every answer right and still fail a task that depends on several answers together. In this example the price of memory stays fixed. Changing which mistakes spoil the whole task changes which reader survives.

Freeze the [record of four demonstrations](ASSOCIATION_STEPS.md) before revealing a uniform subset of the four new questions. Keep the count free and charge 0.10 of average supply per additional bit. Award one success only if every answer is correct. Each cell below gives the best success probability among deterministic encoders of that width with an optimal decoder.

| Questions | Count only | One extra bit | Two | Three |
| --- | ---: | ---: | ---: | ---: |
| One | 11/16 | 13/16 | 61/64 | 1 |
| Two | 1/2 | 5/8 | 29/32 | 1 |
| Three | 5/16 | 1/2 | 7/8 | 1 |
| Four | 5/16 | 1/2 | 7/8 | 1 |

Knowing three omitted bits and the count determines the fourth. Two extra bits can distinguish at most four words at each count, hence 1 + 4 + 4 + 4 + 1 = 14 of the sixteen words. If each question pays separately, expected credit per question always follows the first row by uniform sampling. The cheaper two-bit reader then wins against the three-bit reader at every mixture.

## A threshold for joint demands

Let t be the fraction of tasks requiring three correct answers, with two required otherwise. One two-bit encoder attains both row maxima. Its score is A = (29−t)/32. Write G = 1−A and p for the three-bit share. Divide resources in proportion to accuracy and subtract memory costs. At mean score M = A + pG the net advantage of the third bit is G/M − 0.10. It is positive exactly when

    (3+t)(11−p) > 32.

For two questions alone, the three-bit type spreads when rare and stops at one third. Above 20% three-question tasks it resists invasion even at fixation. At exactly 20% the invasion margin is zero at fixation. Cheaper zero- and one-bit readers cannot invade a full population in this range, since their scores are at most 1/2 and 5/8 against savings of 0.30 and 0.20.

For two types reproducing in proportion to net receipts, direct subtraction gives

    p_next − p = p(1−p)G / [M(8−p)] × (11−1/G−p).

For interior p the coefficient lies strictly between zero and one since G ≤ 1/8 and M ≥ 7/8. Thus the update moves towards the balance point without crossing it. By continuity the limit from any interior mixture is min(1, 11−1/G). Absent types never arise in this model.

## What could this mean for an arbitrary display?

Under the [earlier display assumptions](ECOLOGICAL_ENTRY.md), suppose only the full reader adopts the new convention and the rival retains the old one. From below, a positive share crosses the display threshold 125/148 exactly when t exceeds 227/1503, about 15.1%. A new convention can therefore become profitable while both reader types persist. A partial reader might learn the display too. The ecological scores alone cannot establish who learns it, or whether this task measures general intelligence.

## Let the cheaper reader respond too

Give both readers the four distinct contexts in random order and keep the contexts available to both. A candidate adopts the unique affine rule only if the contexts are informative and the record singles out one answer word. Otherwise it keeps the old display. This policy requires certainty. It excludes guesses and assumes access to a common decoder.

Every two-bit record optimal for both joint tasks isolates all four words at counts one and three and exactly three of six at count two. Across ordered informative contexts each of the fourteen nonconstant answer words of the new parity display occurs 96 times. Thus the partial reader adopts on 11 × 96 of 1,680 trials, equivalent to 44 of 70. The full reader succeeds on 56 of 70.

For a rare chooser the discrimination score is now (37/125)(44 + 12p)/70. It beats 1/5 exactly when p exceeds **61/222**, about 27.5%. Two-question tasks alone sustain one third, which clears this lower threshold. The earlier 15.1% requirement for three-question tasks disappears under this policy. The same ecology can support different conclusions about courtship depending on what a partial reader does with its record.

[Enumeration](../checks/verify_partial_display.py) checks all two-bit refinements that optimise both tasks and all ordered distinct samples. Lean checks the new threshold and the comparison at one third. This assumes no post-adoption change to ecological selection.

[Lean](../lean/mathlib/Unification/Signalling/JointQuestions.lean) proves the selection comparisons given the scores. [Python](../checks/verify_joint_questions.py) exhausts binary partitions within each count, checks raw parity answers and a common optimum, and tests the update with rational arithmetic. The convergence argument above is on paper. From the root run

```sh
(cd lean/mathlib && lake build Unification.Signalling.JointQuestions)
python3 -B checks/verify_partial_display.py
```
