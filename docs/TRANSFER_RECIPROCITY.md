# Would each member keep sharing?

One member can drop an exchange, save its fee and keep exactly the same final stock for every input. Eight other members then lose the guarantee that they can read collective intake. This happens in the [five-round reader](TRANSFER_DIFFUSION.md) if only the final stock matters. Charging for imbalance along the way changes the incentive.

## Who pays and who can refuse?

Keep the [exchange selection model](TRANSFER_GRADIENT.md). A member commits before the random placement of stocks. It can decline either or both contacts in any round. For each declined contact both parties retain the thirds they would have sent. Other edges operate as usual. The group chooses a common schedule and we test a single member's incentive to participate given that schedule.

Each member pays P/2 per accepted contact. Its other loss is the squared deviation of its own stock from the group mean, divided by the initial population variance and scaled by H = 21 × 9⁶. Count the final loss once and each earlier post-exchange loss with weight λ. At zero rounds count only the initial loss. These are losses for exposure to imbalance. Comparing different lengths assumes no extra baseline reward for taking longer.

Reciprocal refusal preserves the expected stock at every step because the input is exchangeable and each update is doubly stochastic. The expected squared loss therefore measures the cost of risk under quadratic concave yield. No one earns anything for reading a signal.

## A private saving with a public cost

Use distances 1, 3, 9, 5, 7. Number members from zero. Member zero declines only the exchange with member three in round two. Its final weights are identical to those with full participation. For readers 1, 2, 5, 7, 11, 14, 18 and 20, the earlier low and high intake witnesses can now yield **898/243 and 892/243** respectively. The placements may differ by reader. No increasing threshold can separate these cases. With λ = 0 every one of the 120 orders admits a refusal with zero expected terminal loss increase. Any positive saved fee then defeats full participation.

## When the two incentives agree

At **λ = 1/45** the same objective gives two comparisons.

* For 5751/45 < P < 8127 the group minimises expected per-member loss with five rounds. Exactly 60 orders minimise dispersion at every prefix. Each uses the five selected distances once and gives the same final reading.
* For 0 ≤ P < 5544 every member strictly prefers full participation in any of the 120 orders against all precommitted unilateral refusals. At 5544 there is a tie. Above it a refusal pays.

Thus **127.8 < P < 5544** supports both group selection of the reader and strict individual participation. This compares schedules at group level and participation at individual level. It leaves open how members settle on a common schedule.

For the first comparison, use each round's minimum scaled residual from the earlier table. Add one forty-fifth of each earlier residual to the terminal residual and nP. Balanced ternary attains all these bounds through six rounds with offsets 1, 3, 9, 5, 7, 1. For longer schedules retain only the first five interim terms and bound the rest below by zero. Four and six tie five at the respective upper and lower endpoints.

For the second comparison, follow the focal member's path counts backwards. At step i let Δᵢ be the change in the sum of squared counts caused by a fixed refusal plan. Write A = Δ₅, B = ∑ᵢ₌₁⁴ 9^(5−i) Δᵢ and d for the number of refusals. The covariance calculation gives the member's expected loss change as

    198 (A + λ B) − d P/2.

For all 120 × 1,023 nonempty plans, A and B are nonnegative and 45A + B ≥ 630d. Every order admits A = 14d with B = 0. All 60 prefix-optimal orders also admit A = 12d with B = 90d. This last plan gives less than 14 per refusal for λ < 1/45. Hence 1/45 is the smallest interim weight reaching the maximum sustainable fee for these orders. Smaller positive weights can still sustain smaller fees.

The [private stock test](TRANSFER_SELF_STOCK.md) lets members see a cue before they commit.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferReciprocity.lean) checks the length comparison, strict price bound given the integer certificate, and threshold arithmetic. [Exact enumeration](../checks/verify_transfer_reciprocity.py) supplies the certificate, counts the orders and independently propagates basis inputs forward for the failed readers. The expected loss derivation is on paper.

    python3 checks/verify_transfer_reciprocity.py
    cd lean/mathlib
    lake build Unification.Signalling.TransferReciprocity

**Thesis.** Dependence on resources during exchange could protect a channel that would otherwise be vulnerable to individual savings. The model assumes reciprocal settlement. For unrestricted gifts, withholding the last outgoing thirds while receiving incoming ones can increase the sender's stock. The fixed-mean argument then fails. Decisions after seeing stocks, coalitions and noisy exchanges also require separate tests.
