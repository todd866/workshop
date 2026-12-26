import DimensionalUnification.Hangs.DisjointMixtureRigidity

/-!
# 3+1D continuum spherical-shell mutual information and relative entropy

Extends `ContinuumCutoffApproach` (1+1D) to concentric 3+1D spherical shells on a radial lattice
of resolution `N_r`: bare entanglement entropy `S_{3D}(A)` diverges quadratically with `N_r`,
while mutual information `I_{3D}(A : B)` across a finite buffer cancels both spherical-boundary
UV area terms identically, and every partial-wave channel carries nonnegative `(2l + 1)` weight.

1. **Shell mutual information cancels both spherical boundaries
   (`shell_mutual_info_cancels_both_spheres`):**
   `(uA + sA) + (uB + sB) - (uA + uB + sAB) = sA + sB - sAB`.
2. **Doubling radial resolution quadruples the 3D area counterterm
   (`radial_refinement_quadruples_area_term`):**
   `c * (rPhys * (2 * N)) ^ 2 = 4 * (c * (rPhys * N) ^ 2)`.
3. **Quadratic area divergence strictly outpaces linear scaling
   (`quad_area_ratio_exceeds_linear`):**
   for `0 < N₁ < N₂`, `N₂ / N₁ < (N₂ / N₁) ^ 2`.
4. **Finite radial buffer preserves physical separation
   (`spherical_buffer_positive_gap`):**
   if `r₁ < r₂`, `x ≤ r₁`, and `r₂ ≤ y`, then `r₂ - r₁ ≤ y - x`.
5. **Nonnegativity of partial-wave weighted sum
   (`partial_wave_sum_nonneg`):**
   if `0 ≤ f l` for all `l < L`, then `0 ≤ ∑ l ∈ Finset.range L, (2 * l + 1) * f l`.

**What is taken.** Additive separation of boundary UV area counterterms `uA`, `uB` from finite
continuum mutual information terms on concentric regions separated by a positive buffer.

**What is not shown.** Interacting (non-Gaussian) 3+1D QFT or algebraic Type III₁ modular
operators without lattice regularization.
-/

namespace DimensionalUnification.Hangs.Continuum3DCut

/-- **Mutual information cancels the independent UV area counterterms of inner ball `A` and outer shell `B`.** -/
theorem shell_mutual_info_cancels_both_spheres (uA uB sA sB sAB : ℝ) :
    (uA + sA) + (uB + sB) - (uA + uB + sAB) = sA + sB - sAB := by
  ring

/-- **Doubling radial lattice resolution `N` quadruples a 3D spherical area-law term.** -/
theorem radial_refinement_quadruples_area_term {c rPhys : ℝ} (N : ℝ) :
    c * (rPhys * (2 * N)) ^ 2 = 4 * (c * (rPhys * N) ^ 2) := by
  ring

/-- **For any refinement `N₂ > N₁ > 0`, quadratic area growth strictly exceeds linear growth.** -/
theorem quad_area_ratio_exceeds_linear {N₁ N₂ : ℝ} (h₁ : 0 < N₁) (hlt : N₁ < N₂) :
    N₂ / N₁ < (N₂ / N₁) ^ 2 := by
  have hr : 1 < N₂ / N₁ := (one_lt_div h₁).mpr hlt
  nlinarith

/-- **A positive radial buffer `(r₁, r₂)` enforces a uniform separation between points of `A` and `B`.** -/
theorem spherical_buffer_positive_gap {r₁ r₂ x y : ℝ}
    (_hbuf : r₁ < r₂) (hx : x ≤ r₁) (hy : r₂ ≤ y) :
    r₂ - r₁ ≤ y - x := by
  linarith

/-- **A finite partial-wave sum with `(2l + 1)` angular degeneracy preserves nonnegativity.** -/
theorem partial_wave_sum_nonneg (L : ℕ) (f : ℕ → ℝ)
    (hf : ∀ l ∈ Finset.range L, 0 ≤ f l) :
    0 ≤ ∑ l ∈ Finset.range L, ((2 * l + 1 : ℕ) : ℝ) * f l := by
  refine Finset.sum_nonneg fun l hl => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (hf l hl)

end DimensionalUnification.Hangs.Continuum3DCut

#print axioms DimensionalUnification.Hangs.Continuum3DCut.shell_mutual_info_cancels_both_spheres
#print axioms DimensionalUnification.Hangs.Continuum3DCut.radial_refinement_quadruples_area_term
#print axioms DimensionalUnification.Hangs.Continuum3DCut.quad_area_ratio_exceeds_linear
#print axioms DimensionalUnification.Hangs.Continuum3DCut.spherical_buffer_positive_gap
#print axioms DimensionalUnification.Hangs.Continuum3DCut.partial_wave_sum_nonneg
