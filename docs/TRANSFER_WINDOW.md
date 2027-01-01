# What are the odds of takeover at the square-root scale?

The [escape result](TRANSFER_ESCAPE.md) leaves a large practical question. How big is the effect when b batches of eleven pairs change and b/√N approaches a finite number c? In the same two cases, the limiting probability of the predicted winner is

    Φ(κ c),

where Φ is the standard normal distribution function. Arrangement A favours contributors and B favours nonpayers. The coefficient κ is extremely small in this example.

| Replacement per block | Mixed contributor share | Growth factor minus one | Estimated κ | Limiting c for 75% |
|---|---:|---:|---:|---:|
| 0.1% | 0.018492 | 2.97 × 10⁻¹⁰ | 7.76 × 10⁻⁹ | 86,877,744 |
| 1% | 0.864741 | 1.79 × 10⁻⁸ | 3.52 × 10⁻⁶ | 191,367 |

These are asymptotic ratios, not counts of individuals. For b close to √N the odds are practically even in both limits. The square-root exponent alone is a poor guide to the strength of this mechanism. No finite-size accuracy guarantee is available.

## One growing coordinate

Use the signed swap J and midpoint rounding in the [previous calculation](TRANSFER_ESCAPE.md). The initial pair law differs from the mixed equilibrium by ±bJ/(2N) up to O(1/N). Work on symmetric tables with the sum of absolute entries as norm. Equivalently combine opposite orientations and use 21 unordered pair frequencies.

Let u be the first-order census displacement and y the residual pair displacement after subtracting S′u, where S is the stationary pairing under neutral replacement. The [fixed-census contraction](TRANSFER_INSTABILITY.md) gives differentiability by the implicit function theorem in the interior and ‖S′‖ ≤ 40. Write the derivative of the selective update as

    u′ = u + h,     y′ = H y + w h,     h = g u + B y.

Here H is the neutral derivative along a fixed census. The change in newborn types enters rematching in a single direction of norm at most four per unit census change. Subtracting S′ gives ‖w‖ ≤ 44. Also ‖H‖ ≤ 0.625 and ‖B‖ ≤ 0.001 by the earlier estimates. The stationary advantage slope gives g > 0. For g ≤ 1 use the global derivative bound two for parent share (row rewards below two and denominator above one), ‖S′‖ ≤ 40 and replacement at most 0.01.

For λ ≥ 1 put L = B(λI−H−wB)⁻¹. The inverse exists since ‖H+wB‖ ≤ 0.669 and ‖L‖ ≤ 0.004. The equation λ = 1+g(1+Lw) has a solution above one by continuity and |Lw| ≤ 0.176. Then ℓ = u+Ly is a left eigenfunctional. On its kernel the y norm contracts by a factor at most 0.845. This leaves one simple expanding direction. Its right eigenvector with unit census component has y = (λ−1)(λI−H)⁻¹w, of norm at most 44. Hence it points strictly inside the positive escape region. The first swap has zero neutral derivative and positive census kick in orientation A, so ℓ(J/2) is positive by the same 0.176 bound.

## Noise from a generation

At the equilibrium denote the unordered pair frequencies by P, loose endpoint fraction by R and conditional loose distribution by z. Let p be the contributor parent share, T mean receipts per reader and d replacement probability. Represent ℓ on tables by symmetric scores vᵢⱼ. Additive constants cancel. Define

    mᵢ = 2 Σⱼ zⱼ vᵢⱼ − Σⱼₖ zⱼ zₖ vⱼₖ.

This is the derivative of the score of random rematching with respect to loose mass. In a single initial pair let a and t be contributor and total receipts divided by two, and f the fraction dying. Write m₊ and m₋ for the two early newborn scores. Define the pair score W by adding

* the retained pair score, or half the sum of m over loose survivors,
* f times the mean newborn score p m₊ + (1−p)m₋,
* d(m₊−m₋)(a−pt)/T.

For the fluctuation scaled by √N the innovation variance is

    σ² = 2 Σₛ Pₛ Var(W | s)
       + d p(1−p)(m₊−m₋)²
       + 2R Σᵢⱼ zᵢ zⱼ [vᵢⱼ − (mᵢ+mⱼ)/2]².

The first term includes path, activation and death draws, the second parent sampling and the third final matching. The first two contribute nearly equal amounts here. The last is below 0.002% of the total in both calculations. Parent sampling alone ensures positive variance because the difference of newborn scores is the response of ℓ to a unit birth shift, proportional to 1+Lw.

For clarity, the fixed-time normal approximation uses independent bounded pair draws conditional on the starting table, then conditional binomial draws for newborn type, then uniform matching. The first two steps follow by the central limit theorem and linearisation of the receipt ratio. For the third, sample independent endpoint pairs from the empirical loose law and condition on exact endpoint counts. This gives uniform matching. Subtraction of the two endpoint effects above gives a centred residual with zero conditional mean given either endpoint.

One justification of this conditional normal limit is Fourier inversion on the first five endpoint counts, the sixth being redundant. With M loose pairs, divide the count-conditioned characteristic integral for the residual sum scaled by √M by the same integral at zero. The count target equals its mean. The count characteristic function has modulus strictly below one away from zero on the torus because every label has positive limiting mass and two identical or two different labels are possible. This persists for a fixed residual argument scaled by 1/√M. Near zero the Taylor expansion has no mixed quadratic term by conditional centring. The count covariance is positive definite, so after scaling angles by √M the powered integrand is bounded by a constant times a Gaussian in the angles (absorb the bounded cubic remainder on a sufficiently small neighbourhood). The count Gaussian cancels in the ratio, leaving the residual Gaussian. This argument applies along every converging sequence of loose laws. For related conditional limit theory see [Janson (2001)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/moment-convergence-in-conditional-limit-theorems/F7FF2075AD4AE33AEF365ED706313036).

## From a finite horizon to eventual fixation

At any fixed number of blocks, √N times the displacement converges to the linear recurrence with independent centred Gaussian innovations. This follows by conditional convergence at the same equilibrium at each step, applying the argument to every score. In the expanding coordinate, dividing by λ to the elapsed power gives a Gaussian limit as the horizon grows, with mean ±c ℓ(J/2) and variance σ²/(λ²−1). The kernel component after division vanishes in mean square by contraction. Consequently

    κ = ℓ(J/2) √(λ²−1) / σ.

To justify using the sign for fixation, first exclude a small interval about zero in the limiting scalar. At a sufficiently large fixed horizon k the remaining scaled states are, with arbitrarily high probability, in the corresponding escape cones with signed score at least a positive constant times λᵏ/√N. This uses differentiability of S and the strict eigenvector bound. The expected discounted future error is at most C/√N uniformly by the [escape estimate](TRANSFER_ESCAPE.md). Markov's inequality bounds failure after this horizon by a constant times λ⁻ᵏ plus the vanishing error after reaching the compact exit set. Take N to infinity at fixed k, then k to infinity, then shrink the excluded interval. The limiting scalar has no atom at zero. No fixed-time approximation is extrapolated to an N-dependent horizon.

The [repeated-use calculation](TRANSFER_REPLAY.md) compares staying paired with using one observation across fresh encounters.

## Verification and scope

[Lean](../lean/mathlib/Unification/Signalling/TransferWindow.lean) checks the correction, kernel and cone inequalities and finite geometric sum. The [numerical calculation](../checks/verify_transfer_window.py) enumerates pair outcomes, bisects the stationary tie, iterates the adjoint on scores modulo constants, checks the derivative along a spanning set by central differences and compares 26- and 45-digit arithmetic. The displayed constants are numerical estimates. Spectral, normal-limit and fixation arguments are on paper. Run `python3 -B checks/verify_transfer_window.py` and, from lean/mathlib with imports built, `lake env lean Unification/Signalling/TransferWindow.lean`.

**Thesis.** The ability to amplify a small difference can coexist with very poor reliability at accessible sizes. A biological explanation would need a source of stronger coupling, reduced noise or repeated reinforcement.
