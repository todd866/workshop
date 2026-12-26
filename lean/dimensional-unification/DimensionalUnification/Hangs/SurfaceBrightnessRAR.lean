import DimensionalUnification.Hangs.Continuum3DCut

/-!
# Mass-discrepancy acceleration relation (MDAR) and scale invariance

Formalizes the analytic properties of the simple mass-discrepancy acceleration relation
`mdar g a = (1 + √(1 + 4 a / g)) / 2`, which bridges the 2D-pinned deep-fold scaling
(`D ∝ √(a / g)`) to the 3D Newtonian core (`D → 1`) with no free surface-brightness parameter.

1. **Universal positive mass discrepancy (`mdar_gt_one`):**
   for `g > 0` and `a > 0`, `1 < mdar g a`.
2. **Strict monotonic decrease with baryonic acceleration (`mdar_strict_anti_gbar`):**
   for `0 < g₁ < g₂` and `a > 0`, `mdar g₂ a < mdar g₁ a`.
3. **Deep-2D square-root lower bound (`mdar_deep_sqrt_lower_bound`):**
   for `g > 0` and `a > 0`, `√(a / g) < mdar g a`.
4. **Newtonian upper bound (`mdar_newtonian_upper_bound`):**
   for `g > 0` and `a > 0`, `mdar g a < 1 + a / g`.
5. **Exact joint scale invariance (`mdar_scale_invariant`):**
   for any `λ > 0`, `mdar (λ * g) (λ * a) = mdar g a`.

**What is taken.** Analytic form of the simple interpolation function `mdar`.

**What is not shown.** First-principles derivation of the exact interpolation shape between
`g ≪ a_H` and `g ≫ a_H` (tested empirically on SPARC HSB vs. LSB galaxies in
`rust/dm-landscape/src/sparc_sb_profile.rs`).
-/

namespace DimensionalUnification.Hangs.SurfaceBrightnessRAR

/-- Simple mass-discrepancy acceleration relation `g_obs / g_bar = (1 + √(1 + 4 a / g)) / 2`. -/
noncomputable def mdar (g a : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * a / g)) / 2

/-- **For every positive acceleration and scale `a > 0`, `mdar g a` strictly exceeds `1`.** -/
theorem mdar_gt_one {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    1 < mdar g a := by
  unfold mdar
  have hpos : 0 < 4 * a / g := div_pos (by linarith) hg
  have hsq : 1 < Real.sqrt (1 + 4 * a / g) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (1 + 4 * a / g) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

/-- **Mass discrepancy decreases strictly as baryonic acceleration `g` increases.** -/
theorem mdar_strict_anti_gbar {g₁ g₂ a : ℝ} (hg₁ : 0 < g₁) (hlt : g₁ < g₂) (ha : 0 < a) :
    mdar g₂ a < mdar g₁ a := by
  unfold mdar
  have hdiv : 4 * a / g₂ < 4 * a / g₁ := div_lt_div_of_pos_left (by linarith) hg₁ hlt
  have hnn : 0 ≤ 1 + 4 * a / g₂ := by
    have : 0 < 4 * a / g₂ := div_pos (by linarith) (by linarith)
    linarith
  have hsq : Real.sqrt (1 + 4 * a / g₂) < Real.sqrt (1 + 4 * a / g₁) :=
    Real.sqrt_lt_sqrt hnn (by linarith)
  linarith

/-- **Deep-2D square-root lower bound: `√(a / g) < mdar g a` for all `g, a > 0`.** -/
theorem mdar_deep_sqrt_lower_bound {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    Real.sqrt (a / g) < mdar g a := by
  unfold mdar
  have hag : 0 ≤ a / g := div_nonneg ha.le hg.le
  have h4 : 4 * (a / g) < 1 + 4 * a / g := by ring_nf; linarith
  have hsq : Real.sqrt (4 * (a / g)) < Real.sqrt (1 + 4 * a / g) :=
    Real.sqrt_lt_sqrt (by positivity) h4
  have htwo : Real.sqrt (4 * (a / g)) = 2 * Real.sqrt (a / g) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  linarith

/-- **Newtonian upper bound: `mdar g a < 1 + a / g` for all `g, a > 0`.** -/
theorem mdar_newtonian_upper_bound {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    mdar g a < 1 + a / g := by
  unfold mdar
  have hag : 0 < a / g := div_pos ha hg
  have hcmp : 1 + 4 * a / g < (1 + 2 * (a / g)) ^ 2 := by
    have : 1 + 4 * a / g = 1 + 4 * (a / g) := by ring
    nlinarith [sq_pos_of_pos hag]
  have hsq : Real.sqrt (1 + 4 * a / g) < 1 + 2 * (a / g) := by
    have h := Real.sqrt_lt_sqrt (by positivity) hcmp
    rwa [Real.sqrt_sq (by linarith)] at h
  linarith

/-- **Exact joint scale invariance under rescaling both `g` and `a` by `λ > 0`.** -/
theorem mdar_scale_invariant {g a lam : ℝ} (hlam : 0 < lam) :
    mdar (lam * g) (lam * a) = mdar g a := by
  unfold mdar
  congr 3
  field_simp [hlam.ne']

end DimensionalUnification.Hangs.SurfaceBrightnessRAR

#print axioms DimensionalUnification.Hangs.SurfaceBrightnessRAR.mdar_gt_one
#print axioms DimensionalUnification.Hangs.SurfaceBrightnessRAR.mdar_strict_anti_gbar
#print axioms DimensionalUnification.Hangs.SurfaceBrightnessRAR.mdar_deep_sqrt_lower_bound
#print axioms DimensionalUnification.Hangs.SurfaceBrightnessRAR.mdar_newtonian_upper_bound
#print axioms DimensionalUnification.Hangs.SurfaceBrightnessRAR.mdar_scale_invariant
