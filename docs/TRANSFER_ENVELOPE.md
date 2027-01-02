# Does competition favour reading the stock level?

At the fourth exchange a member can refuse at any subset of five stock levels. Of the 32 possible rules, 30 respond to stock. In both [resource examples](TRANSFER_REPERTOIRE.md), **none of those 30 is ever the most probable individual rule** in the stationary model below. Yet together they can account for most observations.

## From takeover to occupancy

Use the [conversion model](TRANSFER_CONVERSION.md). Each proposed change resolves before the next proposal. Count proposal opportunities, including failed changes. Assume symmetric proposals on a connected graph of rules, positive fixation chances and logistic contests with local sensitivity L > 0 and external sensitivity E ≥ 0. Write r = E/L. For each rule s let F(s) be the interaction potential and W(s) the pure group return relative to always sharing. Define

    S(s) = 22 F(s) + (r − 1) W(s).

The [founder identity](TRANSFER_CONTEST_SCALE.md) gives the local sum as 22 ΔF − ΔW. Adding the external contest gives log forward/reverse odds L ΔS. Symmetric proposal probabilities cancel. Thus weights exp(L S(s)) balance every pair of flows. Summing and normalising gives the stationary probabilities. Counting only successful conversions or sampling physical time with rule-dependent waiting times can change this answer.

## An exact comparison over all sensitivities

Always sharing scores zero. Always refusing scores 6058.72 − 4504 r. They tie at r = 37867/28150. Every conditional rule lies strictly below refusal at zero and below both at the tie. Affinity proves strict loss throughout that interval. All conditional slopes are negative, so sharing stays ahead thereafter.

At the tie, let g(s) be the positive score deficit of a conditional rule. Their combined weight is the sum of exp(−L g(s)) against two units for the unconditional pair. It decreases continuously from 30 to zero as L increases from zero to infinity. Hence their combined share falls from 30/32 to zero and crosses one half exactly once. The closest competitor in both examples refuses only at stock six.

The [scarcity comparison](TRANSFER_SCARCITY.md) changes the fee burden and checks a shuffled control.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferEnvelope.lean) proves detailed balance and preservation of unnormalised weights for integer scores, multiplicative rational weights and rows summing to one given the transition relation. The probability reading uses positive weights and a list containing each state once. The real exponential argument and limits above are on paper. The [exact checker](../checks/verify_transfer_envelope.py) checks the group differences and affine inequalities in both examples.

    python3 -B checks/verify_transfer_envelope.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferEnvelope

**Thesis.** Resource dependence gives a receiver something consequential to observe. A population may often respond to that observation simply because many rules do so. Testing for selection of a reader requires a baseline for how alternative rules arise.
