# When does a passive response need a founding population?

A reader that prolongs contact can improve the returns of neighbours who never pay. The paying reader gains faster as participation spreads. A small increase in the price of activation creates a threshold for establishment in this model.

Use the [passive mechanism](TRANSFER_OVERFLOW.md) with activation probability 1/8 per excess half-unit. The other type never activates. Either participant can keep a partnership. All activations are charged, even redundant ones. The types share the same four-tick paths, flip probability 1/4 and recharge rules. Random rematching applies only to released readers.

| Price per activation | Payer advantage when rare | Advantage when nearly universal | Population outcome |
|---|---:|---:|---|
| 1/9 | +0.00000210 | +0.00003138 | Spreads from every interior share |
| 0.112 | −0.00001213 | +0.00001710 | Spreads above a threshold between 41.15% and 41.18% |

Advantages are differences in long-run net resource units per reader per block. At 0.112, a price increase of 0.8%, below-threshold populations lose the response. The exact interior tie is unstable. Both results assume proportional reproduction after equilibration, no mutation and an effectively infinite population. At either price the expected intake of a nonpayer increases with participation. This comparison changes the social environment as a whole and does not isolate the effect of any single partner.

## Why two frequencies matter

Use the [stationary encounter construction](TRANSFER_PREVALENCE.md) with the observed probabilities of retention and expected charges in each row. Let q denote the payer fraction among newly released readers and D₀,D₁ the mean partnership durations for payers and nonpayers. The census fraction is

    x = q D₀ / (q D₀ + (1−q) D₁).

The higher-price tie lies between 835/2048 and 1671/4096 in q. Counting everyone still paired moves it above 41% in x. Each D is at least one and each absolute derivative with respect to q is below 0.1. Thus q D₀ increases and (1−q) D₁ decreases. The census fraction rises strictly from zero to one.

## Why there is only one crossing

Write u for the two conditional schedule distributions at release. Their fixed point map Φ has contraction bound L below 0.467 in maximum total variation. It is polynomial in u and q. On zero-mass tangents I−Φᵤ is invertible by the geometric series, so the fixed point is differentiable and u′ solves

    u′ = Φ_q + Φᵤ u′.

The [checker](../checks/verify_transfer_spillover.py) uses 2048 closed intervals per price. At each midpoint it obtains a trial distribution and tangent v with zero row sums. The earlier residual estimate gives a distribution error δ throughout the interval. For any averaged column H, let W be the sum of the two maximum row ranges as each schedule varies separately. Write S₀ and S₁ for the derivatives along v with the partner type fixed. For radius r the error in H_q + Hᵤ v from changing the point is bounded by

    2δ W (1 + 2‖v‖) + r |S₀−S₁|.

Indeed the difference of the two partner averages costs at most 2δW. In each bilinear cross term the tangent has absolute mass at most twice its total variation. The last term accounts for the change of mixture at the trial point. Applying this to exit probabilities, adding the tangent residual and dividing by 1−L bounds the error in v. For scalar columns add W times that tangent error.

For rate R/D, centre the reward column at the trial rate c by subtracting cD. Bound its derivative as above, allowing for the error in c times the bound on |D′| and the trial rate derivative times the duration error. Division by the true D cannot enlarge the bound. All interval comparisons use rational arithmetic.

Over both price cases the nonpayer rate derivative exceeds 0.0002 and the derivative of the payer advantage exceeds 0.000007. These strict bounds and the endpoint signs give the outcomes in the table. Proportional reproduction moves the share in the direction of the advantage. Monotonicity and continuity exclude any other limit on either side of the tie.

The [replacement model](TRANSFER_REPLACEMENT.md) allows births to interrupt active partnerships.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSpillover.lean) checks five algebraic steps for the tangent error, census order, slope comparison and declining share. The previous increase lemma covers the other direction. The contraction, differentiation and population limit arguments are on paper. The threshold is conditional on this particular ecology and on equilibration between generations. Finite populations and simultaneous ecological and reproductive change remain open.

Run `python3 -B checks/verify_transfer_prevalence.py` and `python3 -B checks/verify_transfer_spillover.py` from the root. Run `lake env lean Unification/Signalling/TransferSpillover.lean` in lean/mathlib with imports built.

**Thesis.** A response can be useful once many neighbours have it and still fail to spread from a lone founder. This makes collective establishment a distinct question from the physical origin of a receiver.
