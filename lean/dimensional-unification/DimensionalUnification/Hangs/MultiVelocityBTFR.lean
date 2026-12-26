import DimensionalUnification.Hangs.CosmologicalIngress

/-!
# Multi-velocity baryonic Tully-Fisher dimensionality bounds

Formalizes the slope-to-dimension inversion used to compare outer flat rotation velocities
(`V_f`, `V_max`) against inner disk velocities (`V_2eff`, `V_2exp`) and HI linewidths (`W/2`)
in the Lelli, McGaugh, Schombert, Desmond & Katz (2019) BTFR dataset:

1. **Exact slope-to-dimension anchors (`dim_from_slope_values`):**
   `dimFromSlope beta = beta / (beta - 2)` maps `beta = 4` (deep 2D flat plateau) to `D = 2`
   and `beta = 3` (Newtonian 3D core scaling) to `D = 3`.
2. **Strict antitone inversion (`dim_from_slope_strict_anti`):**
   for `2 < b₁ < b₂`, `dimFromSlope b₂ < dimFromSlope b₁`.
3. **Baryonic core shallows the slope (`baryon_core_shallows_slope`):**
   `dimFromSlope 4 < dimFromSlope 3`.
4. **Orthogonal weighted residual nonnegativity (`orthogonal_weighted_residual_nonneg`):**
   for positive uncertainties `sx, sy > 0`, the Deming-orthogonal objective term
   `(y - (a * x + b))² / (sy² + a² * sx²)` is always nonnegative.
5. **Horizon BTFR intercept shifts down with rising `a₀` (`horizon_btfr_intercept_strict_anti_a0`):**
   for `G > 0` and `0 < a₁ < a₂`, `-log (G * a₂) < -log (G * a₁)`.

**What is taken.** Power-law BTFR scaling `M_b ∝ V^β` and the Deming-orthogonal residual form.

**What is not shown.** Inclination-correction systematics across face-on disks.
-/

namespace DimensionalUnification.Hangs.MultiVelocityBTFR

noncomputable section

/-- Effective dimensionality implied by BTFR slope `β`: `D = β / (β - 2)`. -/
def dimFromSlope (beta : ℝ) : ℝ := beta / (beta - 2)

/-- **Exact anchor values: `β = 4` gives `D = 2`, and `β = 3` gives `D = 3`.** -/
theorem dim_from_slope_values :
    dimFromSlope 4 = 2 ∧ dimFromSlope 3 = 3 := by
  unfold dimFromSlope
  constructor <;> norm_num

/-- **Effective dimension strictly decreases as BTFR slope `β > 2` increases.** -/
theorem dim_from_slope_strict_anti {b₁ b₂ : ℝ} (h₁ : 2 < b₁) (hlt : b₁ < b₂) :
    dimFromSlope b₂ < dimFromSlope b₁ := by
  unfold dimFromSlope
  have d₁ : 0 < b₁ - 2 := by linarith
  have d₂ : 0 < b₂ - 2 := by linarith
  have hdiff : b₁ / (b₁ - 2) - b₂ / (b₂ - 2) = 2 * (b₂ - b₁) / ((b₁ - 2) * (b₂ - 2)) := by
    field_simp [d₁.ne', d₂.ne']
    ring
  have hpos : 0 < 2 * (b₂ - b₁) / ((b₁ - 2) * (b₂ - 2)) := by
    exact div_pos (by linarith) (mul_pos d₁ d₂)
  linarith

/-- **The outer 2D plateau (`β = 4`) has strictly lower implied dimension than a 3D core (`β = 3`).** -/
theorem baryon_core_shallows_slope :
    dimFromSlope 4 < dimFromSlope 3 :=
  dim_from_slope_strict_anti (by norm_num) (by norm_num)

/-- **Every Deming-orthogonal weighted residual term is nonnegative.** -/
theorem orthogonal_weighted_residual_nonneg {x y a b sx sy : ℝ} (_hsx : 0 < sx) (hsy : 0 < sy) :
    0 ≤ (y - (a * x + b)) ^ 2 / (sy ^ 2 + a ^ 2 * sx ^ 2) := by
  refine div_nonneg (sq_nonneg _) ?_
  have : 0 < sy ^ 2 := sq_pos_of_pos hsy
  nlinarith [sq_nonneg (a * sx)]

/-- **Higher horizon acceleration scale `a₀` lowers the BTFR mass intercept `-log(G a₀)`.** -/
theorem horizon_btfr_intercept_strict_anti_a0 {G a₁ a₂ : ℝ}
    (hG : 0 < G) (ha₁ : 0 < a₁) (hlt : a₁ < a₂) :
    -Real.log (G * a₂) < -Real.log (G * a₁) := by
  have h := Real.log_lt_log (mul_pos hG ha₁) (mul_lt_mul_of_pos_left hlt hG)
  linarith

end

end DimensionalUnification.Hangs.MultiVelocityBTFR

#print axioms DimensionalUnification.Hangs.MultiVelocityBTFR.dim_from_slope_values
#print axioms DimensionalUnification.Hangs.MultiVelocityBTFR.dim_from_slope_strict_anti
#print axioms DimensionalUnification.Hangs.MultiVelocityBTFR.baryon_core_shallows_slope
#print axioms DimensionalUnification.Hangs.MultiVelocityBTFR.orthogonal_weighted_residual_nonneg
#print axioms DimensionalUnification.Hangs.MultiVelocityBTFR.horizon_btfr_intercept_strict_anti_a0
