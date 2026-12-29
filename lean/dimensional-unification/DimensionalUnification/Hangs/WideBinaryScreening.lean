import DimensionalUnification.Hangs.MilkyWayDeclineBounds

/-!
# Wide-binary gravity and solar-neighborhood EFE screening

Formalises the exact algebraic bounds governing wide-binary stars in the Milky Way solar
neighborhood (`g_ext ≈ 1.9–2.1 × 10⁻¹⁰ m s⁻²`, `e = g_ext / a_scale ≈ 1.6–2.0`) under
modified-inertia / AQUAL External Field Effect (EFE) screening:

1. **Simple-IF deep-internal EFE boost (`gammaSimpleEFE_bounds`):**
   for `e > 0`, `γ_simple(e) = 1 / μ_simple(e) = 1 + 1 / e` satisfies `1 < γ_simple(e)`.
2. **Standard-IF deep-internal EFE boost (`gammaStdEFE_bounds`):**
   for `e > 0`, `γ_std(e) = 1 / μ_std(e) = √(1 + 1 / e²)` satisfies
   `1 < γ_std(e) < γ_simple(e)` and `γ_std(e)² = 1 + 1 / e²`.
3. **Strict monotonicity in acceleration scale (`gamma_strict_lt_of_scale_lt`):**
   for any `g_ext > 0` and `0 < a₁ < a₂`, setting `e₁ = g_ext / a₁ > e₂ = g_ext / a₂`,
   both `γ_simple(e₁) < γ_simple(e₂)` and `γ_std(e₁) < γ_std(e₂)`.
   Hence `a_Λ < a_H(0) = 1.042e-10 < a_0 = 1.20e-10` strictly predicts a **smaller**
   wide-binary gravity boost than canonical MOND at every solar-neighborhood `g_ext`.
4. **Asymptotic Newtonian recovery (`gammaSimpleEFE_tendsto_floor`):**
   for any tolerance `ε > 0` and any `e > 1 / ε`, `γ_simple(e) - 1 < ε`.
5. **Screening threshold from `α_grav` upper bound (`screening_threshold_from_alpha`):**
   if the measured gravity anomaly `α` satisfies `γ_simple(g_ext / a) - 1 ≤ α` with `α > 0`,
   then `g_ext / a ≥ 1 / α` (equivalently `a ≤ α · g_ext`).

**What is taken.** Abstract positive real parameters `g_ext, a_H, a_0, e, α` and 1D deep-EFE
interpolating functions (paired with Banik+ 2024 & Chae 2023/2024 Gaia DR3 comparisons and a
50,000-binary 3D Monte Carlo projection in `rust/dm-landscape/src/wide_binaries.rs`).

**What is not shown.** Full 3D anisotropic QUMOND PDE solutions for arbitrary binary orbital
orientations or Gaia DR3 astrometric selection/triple-star contamination pipelines.
-/

namespace DimensionalUnification.Hangs.WideBinaryScreening

noncomputable section

/-- Simple interpolating function `μ_simple(e) = e / (1 + e)`. -/
def muSimple (e : ℝ) : ℝ := e / (1 + e)

/-- Standard interpolating function `μ_std(e) = e / √(1 + e²)`. -/
def muStd (e : ℝ) : ℝ := e / Real.sqrt (1 + e ^ 2)

/-- Deep-internal EFE boost factor `γ_simple(e) = 1 / μ_simple(e)`. -/
def gammaSimpleEFE (e : ℝ) : ℝ := 1 / muSimple e

/-- Deep-internal EFE boost factor `γ_std(e) = 1 / μ_std(e)`. -/
def gammaStdEFE (e : ℝ) : ℝ := 1 / muStd e

/-- Closed form `γ_simple(e) = 1 + 1 / e` for `e > 0`. -/
theorem gammaSimpleEFE_eq {e : ℝ} (he : 0 < e) :
    gammaSimpleEFE e = 1 + 1 / e := by
  unfold gammaSimpleEFE muSimple
  have h1 : 1 + e ≠ 0 := by linarith
  have h2 : e ≠ 0 := he.ne'
  field_simp [h1, h2]
  ring

/-- **Simple-IF EFE boost strictly exceeds unity for every finite external field.** -/
theorem gammaSimpleEFE_gt_one {e : ℝ} (he : 0 < e) :
    1 < gammaSimpleEFE e := by
  rw [gammaSimpleEFE_eq he]
  have : 0 < 1 / e := div_pos one_pos he
  linarith

/-- Closed form `γ_std(e)² = 1 + 1 / e²` for `e > 0`. -/
theorem gammaStdEFE_sq {e : ℝ} (he : 0 < e) :
    (gammaStdEFE e) ^ 2 = 1 + 1 / e ^ 2 := by
  unfold gammaStdEFE muStd
  have harg : 0 < 1 + e ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + e ^ 2)) ^ 2 = 1 + e ^ 2 := Real.sq_sqrt harg.le
  have hne : e ≠ 0 := he.ne'
  have hsne : Real.sqrt (1 + e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  field_simp [hne, hsne]
  linarith [hsq]

/-- **Standard-IF EFE boost lies strictly between unity and Simple-IF.** -/
theorem gammaStdEFE_bounds {e : ℝ} (he : 0 < e) :
    1 < gammaStdEFE e ∧ gammaStdEFE e < gammaSimpleEFE e := by
  have hpos_std : 0 < gammaStdEFE e := by
    unfold gammaStdEFE muStd
    positivity
  have hsq := gammaStdEFE_sq he
  have h1 : 1 < gammaStdEFE e := by
    have : 0 < 1 / e ^ 2 := by positivity
    nlinarith
  have h2 : gammaStdEFE e < gammaSimpleEFE e := by
    rw [gammaSimpleEFE_eq he]
    have hpos_sim : 0 < 1 + 1 / e := by positivity
    have hsq_lt : (gammaStdEFE e) ^ 2 < (1 + 1 / e) ^ 2 := by
      rw [hsq]
      have : 0 < 2 / e := by positivity
      have hring : (1 + 1 / e) ^ 2 = 1 + 2 / e + 1 / e ^ 2 := by ring
      linarith
    nlinarith
  exact ⟨h1, h2⟩

/-- **Smaller acceleration scale `a₁ < a₂` strictly yields a smaller wide-binary EFE boost
under both Simple and Standard interpolating functions.** -/
theorem gamma_strict_lt_of_scale_lt {g_ext a1 a2 : ℝ}
    (hg : 0 < g_ext) (ha1 : 0 < a1) (h12 : a1 < a2) :
    gammaSimpleEFE (g_ext / a1) < gammaSimpleEFE (g_ext / a2) ∧
    gammaStdEFE (g_ext / a1) < gammaStdEFE (g_ext / a2) := by
  have ha2 : 0 < a2 := lt_trans ha1 h12
  have he1 : 0 < g_ext / a1 := div_pos hg ha1
  have he2 : 0 < g_ext / a2 := div_pos hg ha2
  have he_lt : g_ext / a2 < g_ext / a1 := div_lt_div_of_pos_left hg ha1 h12
  constructor
  · rw [gammaSimpleEFE_eq he1, gammaSimpleEFE_eq he2]
    have : 1 / (g_ext / a1) < 1 / (g_ext / a2) :=
      div_lt_div_of_pos_left one_pos he2 he_lt
    linarith
  · have hpos1 : 0 < gammaStdEFE (g_ext / a1) := by unfold gammaStdEFE muStd; positivity
    have hpos2 : 0 < gammaStdEFE (g_ext / a2) := by unfold gammaStdEFE muStd; positivity
    have hsq1 := gammaStdEFE_sq he1
    have hsq2 := gammaStdEFE_sq he2
    have hsq_e_lt : (g_ext / a2) ^ 2 < (g_ext / a1) ^ 2 := by nlinarith
    have hinv_lt : 1 / (g_ext / a1) ^ 2 < 1 / (g_ext / a2) ^ 2 :=
      div_lt_div_of_pos_left one_pos (sq_pos_of_pos he2) hsq_e_lt
    nlinarith

/-- **Strong external fields recover Newtonian gravity (`γ - 1 < ε`) once `e > 1 / ε`.** -/
theorem gammaSimpleEFE_newtonian_recovery {e eps : ℝ}
    (heps : 0 < eps) (he : 1 / eps < e) :
    0 < gammaSimpleEFE e - 1 ∧ gammaSimpleEFE e - 1 < eps := by
  have he_pos : 0 < e := lt_trans (div_pos one_pos heps) he
  rw [gammaSimpleEFE_eq he_pos]
  refine ⟨by have := div_pos one_pos he_pos; linarith, ?_⟩
  have h1 : 1 < e * eps := by rwa [div_lt_iff₀ heps] at he
  have h2 : 1 / e < eps := by rw [div_lt_iff₀ he_pos]; linarith
  linarith

/-- **Any observational upper bound `γ_simple(g_ext / a) - 1 ≤ α` forces `a ≤ α · g_ext`.** -/
theorem screening_threshold_from_alpha {g_ext a alpha : ℝ}
    (hg : 0 < g_ext) (ha : 0 < a) (hobs : gammaSimpleEFE (g_ext / a) - 1 ≤ alpha) :
    a ≤ alpha * g_ext := by
  have he_pos : 0 < g_ext / a := div_pos hg ha
  rw [gammaSimpleEFE_eq he_pos] at hobs
  have hsimp : 1 / (g_ext / a) = a / g_ext := by field_simp
  have hdiv : a / g_ext ≤ alpha := by linarith
  rwa [div_le_iff₀ hg] at hdiv

end

end DimensionalUnification.Hangs.WideBinaryScreening
