# How strongly must groups compete to reverse local selection?

In the [two-stage contest](TRANSFER_CONTEST_SCALE.md), cancelling round four beats full sharing when both contests have equal logistic sensitivity. The direction reverses when between-group sensitivity exceeds **6058.72 / 4504 ≈ 1.345 times** the within-group sensitivity. This comparison uses the unconditional rules and the earlier resource prices. Both rules ignore stock readings.

## From one introduction to a group conversion

Let f(k) be the probability of reaching 22 carriers of the new rule before reaching zero. Both endpoints absorb. At interior count k, write u and d for the positive probabilities of gaining or losing one carrier. The remaining probability leaves the count unchanged. Conditioning on one step gives

    u [f(k+1) − f(k)] = d [f(k) − f(k−1)].

Multiplying the successive ratios from 1 to 21 gives the ratio between 1−f(21) and f(1). These are the probabilities of fixation of one reverse and one forward introduction, respectively. The local process finishes before the next external contest. If the forward external winner sends one carrier into the losing group, the ratio of successful conversion probabilities is the external contest odds times f(1)/(1−f(21)).

Let W be the difference between the two pure groups' mean scores. Let L and E denote the local and external sensitivities. With logistic comparisons, the log of this ratio is

    L × 22 ΔF + (E−L) W.

The [founder identity](TRANSFER_CONTEST_SCALE.md) supplies 22 ΔF as the sum of the 21 local score gaps plus W. In the example W = −4504 and the local gaps sum to 6058.72. Their signs oppose each other, so the ratio of sensitivities determines direction. A common change of sensitivity changes the strength of selection while preserving direction.

The [32-rule comparison](TRANSFER_ENVELOPE.md) separates individual and collective frequencies.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferConversion.lean) reuses the first-step balance and normalisation in TransferSpread. The theorem `transfer_conversion` proves positivity in both directions and the cross-multiplied identity for positive rational odds multiplicative under addition of integer scores. `unequalScales` combines successive increments for any additive action on increments, with integer weights. Its algebra also applies to real exponential multipliers after clearing rational score and weight denominators. The factor 840 in code clears the founder denominators. The probability interpretation and real exponential specialisation are on paper.

The [independent check](../checks/verify_transfer_conversion.py) solves the 21 transient equations by elimination for 15 synthetic parameter settings, including count-dependent self-loops, neutrality and an unequal-weight reversal. These are algebraic fixtures. The biological comparison above uses the prior [resource calculation](../checks/verify_transfer_contest_scale.py).

    python3 checks/verify_transfer_conversion.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferConversion

**Thesis.** A group's collective performance can counter a convention's advantage within the group. The threshold depends on the replacement process and the assumed separation of contest timescales.
