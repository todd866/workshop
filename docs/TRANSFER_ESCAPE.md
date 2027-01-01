# How many rearrangements can reliably reverse fixation?

In this model the [square-root scale for detection](TRANSFER_MASKING.md) also separates reliable opposite fixation from unavoidable error. Consider two populations of N readers with identical individual counts. Exchange b batches of eleven nonpayer pairs around the mixed equilibrium. Use early newborns, activation price 1/9 and death probability δ of 0.001 or 0.01.

| Behaviour of b/√N | Consequence as N grows |
|---|---|
| Tends to zero | The difference in fixation probabilities vanishes. |
| Stays bounded | The two predicted outcomes cannot both have probability tending to one. |
| Tends to infinity | Contributors fix in arrangement A and nonpayers in B with probabilities tending to one. |

The last row allows the fraction rearranged to vanish. We take b = o(N) throughout. We have no estimate of practical sample size or of the exact probability at a fixed multiple of √N.

## The initial change

Use the [signed swap matrix](TRANSFER_INSTABILITY.md) J supported on nonpayers. Round the symmetric equilibrium pair law to a table of N/2 unordered pairs with entrywise error O(1/N) in frequencies. Take even b and add or subtract bJ/(2N) in ordered frequencies. This changes no endpoint count. The two tables differ by b batches. Even b ensures integer pair counts, and rounding b by one cannot change the regimes. All required entries are positive in the limiting equilibrium.

For the unrounded tables the neutral update returns exactly to equilibrium. Relative to the midpoint, nonpayer receipts per capita change by ∓3b/(16N). Contributor receipts per capita are unchanged and at least the equilibrium contributor share x★. Since total receipts per capita are at most two, the deterministic census moves by at least δ x★ 3b/(64N) towards the predicted winner. The [pair error bound](TRANSFER_INSTABILITY.md) after this step is at most 44 times that movement. Rounding changes the result by O(1/N) because the update is Lipschitz on the simplex, with reward and loose denominators bounded away from zero.

## Amplifying a distinction that shrinks with population size

Write D for the signed distance of the contributor share x from x★, positive on the proposed winner's side. Let e be the L1 distance from the neutral stationary pair law S(x). Use the signed score V = 250D−e. The first deterministic update gives V at least 0.0001 b/N before rounding, by the [exact constants](../checks/verify_transfer_escape.py).

Suppose 0 < V < 1/2. Then 0 < D < 0.01 since e ≤ 2. Let g be the census increment towards the winner at S(x), and h the corresponding deterministic increment at the current pair table. The earlier estimates give

    |h−g| ≤ e/1000,      e′ ≤ 5e/8 + 44|h|.

The stationary return gap has derivative greater than 10⁻⁶ with respect to the released contributor share q, checked over 2048 intervals for each death rate. The census derivative is positive and at most three. Indeed the two occupancies qD₀ and (1−q)D₁ have absolute derivatives below three since durations lie between 1 and 64/27 and their absolute derivatives are below 0.1. Their sum is at least one, so differentiating their normalised share gives the bound.

Thus the absolute return gap is at least 10⁻⁶ D/3. Multiplying by δ x(1−x) and dividing by mean receipts gives g. In this neighbourhood x(1−x) exceeds 1/200, so g ≥ D/(1.2 × 10¹²). Consequently

    V′−V ≥ 206g + 0.08e,      V′ ≥ (1 + 10⁻¹³)V.

These are deliberately loose bounds. The growth factor is a guarantee and should not be used as a fitted rate.

## Why later noise cannot accumulate indefinitely before escape

Let ξ be the L1 discrepancy between a finite update and its deterministic prediction. Uniformly over current tables, its conditional expectation is O(1/√N). The [one-block variance argument](TRANSFER_FIXATION.md) gives this directly by taking mean absolute deviations of the finitely many coordinates. The exceptional event of too few loose readers contributes O(1/N) since the discrepancy is bounded by two. The Lipschitz bound 40 for S gives a score error at most 291ξ.

Write λ = 1 + 10⁻¹³. Starting after the first update and until exit from (0,1/2), the score divided by λ to the power of elapsed blocks can lose at most

    291 Σᵢ ξᵢ / λⁱ,

where i starts at one. The expected sum is O(1/√N) by geometric summation. No independence across blocks is required. Include the first update error without discounting. If b/√N diverges, Markov's inequality makes the probability of losing half the initial deterministic lower bound tend to zero. On the remaining paths the score stays positive and grows at least as a positive constant times (b/N)λⁱ until it reaches 1/2.

The exit set V ≥ 1/2 is compact and lies inside the deterministic basin of the chosen winner. The [finite fixation argument](TRANSFER_FIXATION.md) applies uniformly there. Otherwise a sequence of failing initial tables would have a convergent subsequence in that set, contradicting its fixed-limit conclusion. Restarting at exit proves reliable fixation.

## Why bounded multiples cannot guarantee both outcomes

The previous masking bound handles b/√N tending to zero. For b ≤ C√N, use its three fair binomial counts from unchanged early–late nonpayer pairs. Their category sizes are all at least cN with probability tending to one for some c > 0 because the equilibrium has a positive share of these pairs. Each required translation is at most 22b in absolute value, including the receipts coordinate.

For n ≥ cN fair trials each shift has magnitude at most K√n for a fixed K. At least 3/4 of the mass lies within √n of the centre by Chebyshev. For each such index, the translated point probability divided by the original is bounded below by a positive constant depending only on K for large n. Along the translation the ratio of adjacent binomial masses in either direction is at least 1−Cₖ/√n, by the formula (n−j)/(j+1) and its reciprocal. At most K√n factors occur. Hence each translated law has overlap bounded away from zero. Conditional independence gives a positive product overlap for the three coordinates. On matching the totals the entire future can be coupled identically. This excludes simultaneous certainty even at a large fixed multiple of √N.

The [boundary calculation](TRANSFER_WINDOW.md) estimates fixation odds at fixed multiples of the square-root scale.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferEscape.lean) checks the signed progress, amplification, perturbation and accumulated error inequalities on common integer scales. The [checker](../checks/verify_transfer_escape.py) reuses the stationary certificate with a stronger derivative floor. Run `python3 -B checks/verify_transfer_escape.py` at the root and `lake env lean Unification/Signalling/TransferEscape.lean` in lean/mathlib with imports built. The probability bounds, compactness argument and limiting result are on paper.

**Thesis.** A population can amplify a relational distinction carried by a vanishing fraction of its members. This example depends on starting near a particular unstable mixture and on independent local noise. It establishes no universal population law.
