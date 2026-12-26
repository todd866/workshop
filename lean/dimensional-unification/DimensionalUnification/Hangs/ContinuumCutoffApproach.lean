import DimensionalUnification.Hangs.MultiVelocityBTFR

/-!
# UV-cutoff continuum approach and mutual-information finiteness

Advances Roadmap Win #1 (`Cut`): explains why bare entanglement entropy diverges as the lattice
cutoff `a → 0`, whereas entropy differences, mutual information `I(A : B)`, and relative entropy
`D(ρ ‖ ρ_vac)` cancel the UV area counterterm identically and remain finite in the continuum limit.

1. **UV area term diverges as cutoff shrinks (`uv_area_term_diverges_as_cutoff_shrinks`):**
   for `c, R > 0` and `0 < a₂ < a₁`, `c * (R / a₁) ^ 2 < c * (R / a₂) ^ 2`.
2. **Entropy differences cancel UV counterterms (`entropy_difference_cancels_uv_counterterm`):**
   `(u + s₁) - (u + s₂) = s₁ - s₂`.
3. **Mutual information cancels shared boundary UV terms
   (`mutual_information_cancels_shared_boundary_uv`):**
   `(u + sA) + (u + sB) - (2 * u + sAB) = sA + sB - sAB`.
4. **Relative entropy cancels UV divergence (`relative_entropy_uv_finite_cancellation`):**
   `(u + kFin) - (u + sFin) = kFin - sFin`.
5. **Halving the cutoff quadruples the 3D area term (`halving_cutoff_quadruples_3d_area_term`):**
   for `a ≠ 0`, `c * (R / (a / 2)) ^ 2 = 4 * (c * (R / a) ^ 2)`.

**What is taken.** Additive separation of the UV boundary counterterm `u` from finite continuum
terms.

**What is not shown.** Full Tomita-Takesaki modular operator construction on Type III₁ von
Neumann factors without lattice regularization.
-/

namespace DimensionalUnification.Hangs.ContinuumCutoffApproach

/-- **Refining the UV cutoff strictly increases the 3D bare area-law entropy term.** -/
theorem uv_area_term_diverges_as_cutoff_shrinks {c R a₁ a₂ : ℝ}
    (hc : 0 < c) (hR : 0 < R) (ha₂ : 0 < a₂) (hlt : a₂ < a₁) :
    c * (R / a₁) ^ 2 < c * (R / a₂) ^ 2 := by
  have hdiv : R / a₁ < R / a₂ := div_lt_div_of_pos_left hR ha₂ hlt
  have hnn : 0 ≤ R / a₁ := div_nonneg hR.le (le_trans ha₂.le hlt.le)
  have hsq : (R / a₁) ^ 2 < (R / a₂) ^ 2 := pow_lt_pow_left₀ hdiv hnn (by norm_num)
  exact mul_lt_mul_of_pos_left hsq hc

/-- **Subtracting two states cancels any shared UV entropy counterterm identically.** -/
theorem entropy_difference_cancels_uv_counterterm (u s₁ s₂ : ℝ) :
    (u + s₁) - (u + s₂) = s₁ - s₂ := by
  ring

/-- **Mutual information cancels the boundary UV divergences of disjoint regions `A` and `B`.** -/
theorem mutual_information_cancels_shared_boundary_uv (u sA sB sAB : ℝ) :
    (u + sA) + (u + sB) - (2 * u + sAB) = sA + sB - sAB := by
  ring

/-- **Relative entropy `ΔK - ΔS` cancels a shared UV term identically.** -/
theorem relative_entropy_uv_finite_cancellation (u kFin sFin : ℝ) :
    (u + kFin) - (u + sFin) = kFin - sFin := by
  ring

/-- **Halving the lattice spacing in 3D exactly quadruples the bare area-law term.** -/
theorem halving_cutoff_quadruples_3d_area_term {c R a : ℝ} (ha : a ≠ 0) :
    c * (R / (a / 2)) ^ 2 = 4 * (c * (R / a) ^ 2) := by
  field_simp [ha]
  ring

end DimensionalUnification.Hangs.ContinuumCutoffApproach

#print axioms DimensionalUnification.Hangs.ContinuumCutoffApproach.uv_area_term_diverges_as_cutoff_shrinks
#print axioms DimensionalUnification.Hangs.ContinuumCutoffApproach.entropy_difference_cancels_uv_counterterm
#print axioms DimensionalUnification.Hangs.ContinuumCutoffApproach.mutual_information_cancels_shared_boundary_uv
#print axioms DimensionalUnification.Hangs.ContinuumCutoffApproach.relative_entropy_uv_finite_cancellation
#print axioms DimensionalUnification.Hangs.ContinuumCutoffApproach.halving_cutoff_quadruples_3d_area_term
