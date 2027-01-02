# When does a local takeover lead to spread between groups?

In a two-stage competition model, the [selection potential](TRANSFER_REPERTOIRE.md) predicts the direction of spread between groups. The result needs the same logistic response to score differences at both stages. A linear response can reverse it.

## Two scales of competition

Keep the 22-member groups, 62% pooling and the [founder scores](TRANSFER_FOUNDERS.md). Seats and stocks are independently remixed at each local contest subject to the group's rule counts and the existing stock prior. Contests use conditional expected scores. Within a group, sample two members uniformly and let the winner replace the loser. Between groups, two groups each using a single rule compete on mean score. The winner sends one carrier to replace a member of the losing group. Allow local competition to reach fixation or loss before the next external contest.

Write Δ(k) for the score advantage of rule T over S among k carriers of T and 22−k of S. Write W for the mean score of an all-T group minus that of an all-S group. At both scales the probability of winning with advantage x is 1/(1+exp(−βx)), with β positive. Thus the odds of an upward rather than downward local step at k are exp(βΔ(k)).

The probability of fixation from one carrier divided by the probability of fixation of the reverse introduction is the product of the 21 local odds. Indeed, successive differences of the fixation probability solve the birth–death recurrence by multiplying by the downward-to-upward ratio. The first and last differences are the two single-carrier fixation probabilities. Including the external contest gives the ratio of successful conversions in the two directions.

    log ratio / β = W + ∑ Δ(k) = 22a + 11b = 22(F(T) − F(S)).

The sum runs from 1 to 21. Here a + bp is the T versus S score difference with independently sampled peers at T frequency p. The middle identity follows by summing the founder coefficients. Equivalently, the T score with k+1 carriers minus the S score with k carriers is a + bk/21. Summing from k = 0 to 21 leaves precisely the local differences plus W. Symmetry of the interaction matrix gives the last equality by expanding the quadratic potential F. Any common baseline cancels.

## What wins?

* Under shared interruptions with truth probability 0.1, T declining on readings 2 or 3 and S always sharing, every local difference favours T. For schedule 1, 3, 7, 9, 5 they sum to 1166.78, while W is −2534.67. The combined log ratio divided by β is −1367.89. Local success does not suffice.
* For T cancelling round four unconditionally against full sharing, the local differences sum to 6058.72. W is −4504 and the combined value is +1554.72 in both schedule classes. The lower-return group spreads more often. This rule ignores stock readings.

The cancellation depends on the contest law. With separate logistic sensitivities the two terms receive different weights. With win probability (1+x/B)/2 at both levels, the odds are (B+x)/(B−x). For the unconditional comparison the conversion ratio is 0.5920 at B = 5000 and 1.2738 at B = 10000. Both scales exceed every absolute gap in this comparison. Continuous one-way immigration from an unaffected reservoir would also change the process, since a group taken over could immediately receive a new rival.

The [conversion proof](TRANSFER_CONVERSION.md) derives the odds from first-step balance and compares unequal sensitivities.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferContestScale.lean) checks the integer prefix identity, its 22-member specialisation, the two-rule potential algebra and finite denominator bounds for the linear comparison. [Exact arithmetic](../checks/verify_transfer_contest_scale.py) checks the identity for 992 ordered pairs of distinct rules per schedule class under accurate readings, the shared interruption example and the two linear ratios. The companion proof handles the recurrence algebra. The probabilistic interpretation remains on paper.

    python3 checks/verify_transfer_contest_scale.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferContestScale

**Thesis.** The same resource interactions can support opposite outcomes at different scales of competition. The model supplies a separation of timescales and the contest law. These are pairwise conversion odds, with no assumption that a particular rule will first appear or eventually dominate a finite population.
