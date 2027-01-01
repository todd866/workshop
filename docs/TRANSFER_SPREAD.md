# Does a useful timing response spread?

A single carrier has a 0.869606% chance of taking over the model population when a redraw costs one score unit. The neutral chance is 0.869565%. Although selection favours the response at every mixed count, its effect on takeover is small. Changing which resources pay for reproduction changes the size of the effect substantially.

## What is inherited?

Keep the [two-round comparison](TRANSFER_CHOICE.md) with n = 115 families and 256 slots. All subscribe. A carrier redraws after an alarm if given the opportunity. Residents stay. At the start of each two-round episode all positions are drawn afresh. One uniformly chosen family gets an opportunity between rounds. Offspring inherit the response rule. Positions do not pass to offspring.

Let B be the two-round expected recruitment score without any timing change, including subscription fees. Use the earlier exact calculation of the mover's benefit v before movement cost, alarm probability p and average benefit w to each other family. Write u = v−pc for the mover's return at cost c. With k carriers, the two expected scores per family are

    Aₖ = B + [u + (k−1)w]/n      carrier
    Rₖ = B + kw/n                 resident.

Only one family can move. Each other carrier has the same chance to help a focal family. Subtracting cancels the benefit of all but one opportunity. The gap (u−w)/n keeps its sign across every mixed composition. This calculation would need revisiting with multiple moves before replacement or inherited timing.

## From a score to takeover

Select a parent proportionally to these positive expected scores and independently choose a uniform family to replace, possibly the parent. There is no mutation. This assumes selection on averages across encounters. Choosing parents from realised random scores could give a different result.

At count k the ratio of downward to upward transition probabilities is rₖ = Rₖ/Aₖ. Every interior count can reach a boundary through a finite run of decreases with positive probability. Taking the minimum over the finitely many interior counts gives eventual absorption almost surely. Conditioning the probability f of reaching n first on the next step gives

    f(k+1)−f(k) = rₖ [f(k)−f(k−1)],    f(0) = 0,    f(n) = 1.

Thus f(1) is the reciprocal of 1 + r₁ + r₁r₂ + … + r₁…rₙ₋₁. Unlike the [constant ratio example](../lean/mathlib/Unification/Signalling/EchoResetInvasion.lean), these ratios may vary. If u > w, every product after the first term is below one. If u < w, each exceeds one.

| Redraw cost | One carrier reaches all 115 |
|---|---:|
| 0 | 0.86977652% |
| 1 | 0.86960623% |
| Exact tie (v−w)/p ≈ 1.24087 | 0.86956522% |
| 1.245 | 0.86956451% |

At 1.245 the response benefits its carrier in isolation but reduces its chance of takeover. Even free movement changes the neutral probability by less than 0.025% in relative terms.

## Which budget funds replacement?

For the table B is about 860.17516. As a separate test, let only the expected surplus above the free action fund a replacement pool. This subtracts 860.16 from both scores and leaves both positive here. With the same cost of one, takeover rises to **4.34529%**. The score difference is unchanged. The ratio changes because the common background is much smaller. This alternative needs an independent reason to reserve baseline output for other uses. It fails as a proportional sampling rule wherever weights go negative.

The [repair model](TRANSFER_REPAIR.md) tests a variable maintenance bill before replacement.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferSpread.lean) checks the score gap, transition numerator, telescoping identity from first-step balance, and bounds on the variable-ratio denominator. The sampling and absorption arguments are on paper. The [exact check](../checks/verify_transfer_spread.py) uses integer weights at all 114 mixed counts in five cases, reusing the earlier joint occupancy calculation.

    python3 -B checks/verify_transfer_spread.py
    cd lean/mathlib
    lake env lean Unification/Signalling/TransferSpread.lean

**Thesis.** Establishing what a signal lets a recipient do leaves a second question. How much of the resulting benefit reaches the process that copies the response? In this example that distinction matters more to takeover than eliminating the cost of moving.
