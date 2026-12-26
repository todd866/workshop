import DimensionalUnification.Hangs.ShellLensingAndRelaxation

/-!
# Radial Acceleration Relation (RAR) limits, bulk contamination, and merger relaxation

Formalises the exact analytical properties tested on the full 3,391-point Lelli+ (2016) SPARC
`MassModels` table and the 2,048-patch 3D merger-relaxation halo in `rust/dm-landscape/`:

1. **RAR strictly exceeds Newtonian (`rar_strictly_exceeds_newton`):**
   for all `a > 0, g > 0`, `g < rarAccel a g = g / (1 - exp(-√(g / a)))`.
2. **Deep-2D geometric-mean floor (`rar_deep_limit_geomean_lower_bound`):**
   since `1 - u < exp(-u)` for `u > 0`, `√(g * a) < rarAccel a g` everywhere.
3. **High-acceleration Newtonian recovery (`rar_high_accel_recovers_newton`):**
   since `exp(-u) < 1 / (1 + u)`, `rarAccel a g / g - 1 < 1 / √(g / a) → 0` as `g → ∞`.
4. **Constant linear bulk contaminates high-`g` cores (`linear_bulk_contaminates_high_accel`):**
   adding `f_bulk * g` (`f_bulk > 0`) keeps `(rarAccel a g + f_bulk * g) / g > 1 + f_bulk` at every
   acceleration scale, preventing recovery of Newtonian gravity in galaxy cores.
5. **Merger-kick relaxation decay (`merger_kick_relaxation_decay`):**
   `relaxOrder S_eq dS tau t = S_eq + dS * exp(-t / tau)` decays strictly from `S_eq + dS` toward
   `S_eq` within any `ε > 0` past `T₀ = tau * (dS / ε + 1)`.

**What is taken.** Simple RAR interpolation function `rarAccel` and exponential relaxation law.

**What is not shown.** Microscopic derivation of the empirical acceleration scale `g_†` or galaxy
merger rates across cosmic time.
-/

namespace DimensionalUnification.Hangs.RadialAccelerationAndSeam

noncomputable section

/-- Screened 2D Radial Acceleration Relation `g / (1 - exp(-√(g / a)))`. -/
def rarAccel (a g : ℝ) : ℝ := g / (1 - Real.exp (-Real.sqrt (g / a)))

/-- Post-merger nematic order relaxation `S_eq + dS * exp(-t / tau)`. -/
def relaxOrder (S_eq dS tau t : ℝ) : ℝ := S_eq + dS * Real.exp (-t / tau)

/-- **The screened RAR strictly exceeds the Newtonian acceleration for all `a, g > 0`.** -/
theorem rar_strictly_exceeds_newton {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    g < rarAccel a g := by
  unfold rarAccel
  have hu : 0 < Real.sqrt (g / a) := Real.sqrt_pos.mpr (div_pos hg ha)
  have hexp_pos : 0 < Real.exp (-Real.sqrt (g / a)) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.sqrt (g / a)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-Real.sqrt (g / a)) := by linarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- **The geometric-mean deep-2D acceleration `√(g * a)` strictly lower-bounds `rarAccel`.** -/
theorem rar_deep_limit_geomean_lower_bound {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    Real.sqrt (g * a) < rarAccel a g := by
  unfold rarAccel
  set u := Real.sqrt (g / a) with hu_def
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos hg ha)
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-u) := by linarith
  have hadd : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  have hden_lt : 1 - Real.exp (-u) < u := by linarith
  have hquot : g / u < g / (1 - Real.exp (-u)) := div_lt_div_of_pos_left hg hden_pos hden_lt
  have hsqrt_eq : Real.sqrt (g * a) = g / u := by
    have hmul_eq : Real.sqrt (g * a) * u = g := by
      rw [hu_def, ← Real.sqrt_mul (mul_pos hg ha).le (g / a)]
      have hsimp : g * a * (g / a) = g ^ 2 := by
        field_simp [ha.ne']
      rw [hsimp, Real.sqrt_sq hg.le]
    exact (eq_div_iff hu.ne').mpr hmul_eq
  linarith

/-- **At high acceleration `g ≫ a`, `rarAccel a g / g` converges back to Newtonian `1`.** -/
theorem rar_high_accel_recovers_newton {a : ℝ} (ha : 0 < a) :
    ∀ ε : ℝ, 0 < ε → ∃ G₀ : ℝ, 0 < G₀ ∧ ∀ g : ℝ, G₀ ≤ g →
      rarAccel a g / g - 1 < ε := by
  intro ε hε
  refine ⟨a * (1 / ε + 1) ^ 2, by positivity, ?_⟩
  intro g hg
  have hfrac_ge : (1 / ε + 1) ^ 2 ≤ g / a := (le_div_iff₀ ha).mpr (by linarith)
  have hg_pos : 0 < g := by
    have h1 : 0 < (1 / ε + 1) ^ 2 := by positivity
    have h2 : 0 < g / a := lt_of_lt_of_le h1 hfrac_ge
    exact (div_pos_iff_of_pos_right ha).mp h2
  set u := Real.sqrt (g / a) with hu_def
  have h1e_pos : 0 < 1 / ε + 1 := by positivity
  have hu_ge : 1 / ε + 1 ≤ u := by
    calc 1 / ε + 1 = Real.sqrt ((1 / ε + 1) ^ 2) := (Real.sqrt_sq h1e_pos.le).symm
      _ ≤ Real.sqrt (g / a) := Real.sqrt_le_sqrt hfrac_ge
  have hu_pos : 0 < u := lt_of_lt_of_le h1e_pos hu_ge
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hadd : u + 1 < Real.exp u := Real.add_one_lt_exp hu_pos.ne'
  have hexp_neg_lt : Real.exp (-u) < 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith : 1 + u < Real.exp u)
  have hden_gt : u / (1 + u) < 1 - Real.exp (-u) := by
    have heq : 1 - 1 / (1 + u) = u / (1 + u) := by
      field_simp [show (1 + u) ≠ 0 by linarith]
      ring
    linarith
  have hden_pos : 0 < 1 - Real.exp (-u) := lt_trans (div_pos hu_pos (by linarith)) hden_gt
  have hratio : rarAccel a g / g = 1 / (1 - Real.exp (-u)) := by
    unfold rarAccel
    rw [← hu_def]
    field_simp [hg_pos.ne', hden_pos.ne']
  have hinv_lt : 1 / (1 - Real.exp (-u)) < (1 + u) / u := by
    have hpos_du : 0 < u / (1 + u) := div_pos hu_pos (by linarith)
    have := one_div_lt_one_div_of_lt hpos_du hden_gt
    rwa [one_div_div] at this
  have hsplit : (1 + u) / u = 1 + 1 / u := by
    field_simp [hu_pos.ne']
    ring
  have h1u_lt : 1 / u < ε := by
    have hgt : 1 / ε < u := by linarith
    have hmul : 1 < ε * u := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    exact (div_lt_iff₀ hu_pos).mpr (by linarith)
  linarith

/-- **Any constant linear bulk fraction `f_bulk > 0` prevents Newtonian core recovery.** -/
theorem linear_bulk_contaminates_high_accel {a g f_bulk : ℝ}
    (ha : 0 < a) (hg : 0 < g) (_hf : 0 < f_bulk) :
    1 + f_bulk < (rarAccel a g + f_bulk * g) / g := by
  have hr := rar_strictly_exceeds_newton ha hg
  have hsplit : (rarAccel a g + f_bulk * g) / g = rarAccel a g / g + f_bulk := by
    field_simp [hg.ne']
  have hgt1 : 1 < rarAccel a g / g := (one_lt_div hg).mpr hr
  linarith

/-- **Post-merger order parameter relaxes strictly toward equilibrium with timescale `tau`.** -/
theorem merger_kick_relaxation_decay {S_eq dS tau : ℝ} (hdS : 0 < dS) (htau : 0 < tau) :
    relaxOrder S_eq dS tau 0 = S_eq + dS ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
      relaxOrder S_eq dS tau t₂ < relaxOrder S_eq dS tau t₁) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      relaxOrder S_eq dS tau t - S_eq < ε) := by
  refine ⟨by simp [relaxOrder], ?_, ?_⟩
  · intro t₁ t₂ _h1 h12
    unfold relaxOrder
    have harg : -t₂ / tau < -t₁ / tau := div_lt_div_of_pos_right (by linarith) htau
    have hexp : Real.exp (-t₂ / tau) < Real.exp (-t₁ / tau) := Real.exp_lt_exp.mpr harg
    have hmul := mul_lt_mul_of_pos_left hexp hdS
    linarith
  · intro ε hε
    refine ⟨tau * (dS / ε + 1), by positivity, ?_⟩
    intro t ht
    unfold relaxOrder
    have hdiv_ge : dS / ε + 1 ≤ t / tau := (le_div_iff₀ htau).mpr (by linarith)
    have ht_pos : 0 < t / tau := by
      have : 0 < dS / ε := div_pos hdS hε
      linarith
    have hadd : t / tau + 1 < Real.exp (t / tau) := Real.add_one_lt_exp ht_pos.ne'
    have hgt : dS / ε < Real.exp (t / tau) := by linarith
    have hmul : dS < ε * Real.exp (t / tau) := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hexp_pos : 0 < Real.exp (t / tau) := Real.exp_pos _
    have hrew : -t / tau = -(t / tau) := by ring
    have hsmall : dS * Real.exp (-t / tau) < ε := by
      rw [hrew, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_iff₀ hexp_pos).mpr (by linarith)
    linarith

end

end DimensionalUnification.Hangs.RadialAccelerationAndSeam

#print axioms DimensionalUnification.Hangs.RadialAccelerationAndSeam.rar_strictly_exceeds_newton
#print axioms DimensionalUnification.Hangs.RadialAccelerationAndSeam.rar_deep_limit_geomean_lower_bound
#print axioms DimensionalUnification.Hangs.RadialAccelerationAndSeam.rar_high_accel_recovers_newton
#print axioms DimensionalUnification.Hangs.RadialAccelerationAndSeam.linear_bulk_contaminates_high_accel
#print axioms DimensionalUnification.Hangs.RadialAccelerationAndSeam.merger_kick_relaxation_decay
