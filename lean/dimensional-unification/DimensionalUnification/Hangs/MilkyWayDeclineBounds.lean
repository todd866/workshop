import DimensionalUnification.Hangs.ExternalFieldEffect

/-!
# Milky Way outer rotation-curve decline bounds

Formalises the exact kinematic inequalities governing the outer Milky Way rotation curve
(`R = 5 → 27.5 kpc`) under horizon-scale acceleration laws (`a_Λ < a_H(0) < a_0`),
pure Newtonian baryons, and AQUAL external-field screening:

1. **Simple-IF asymptotic velocity floor (`simple_if_velocity_floor`):**
   for `g_N = G M / R² > 0` and `a_H > 0`, `g_simple = (g_N + √(g_N² + 4 g_N a_H)) / 2`
   satisfies `g_simple² > g_N · a_H`, hence `v_c(R)⁴ = (R · g_simple)² > G M · a_H` for all `R > 0`.
2. **RAR-IF asymptotic velocity floor (`rar_if_velocity_floor`):**
   for `g_RAR = g_N / (1 - exp(-√(g_N / a_H)))`, the elementary inequality `1 - exp(-x) ≤ x`
   yields `g_RAR ≥ √(g_N · a_H)`, hence `v_c(R)⁴ ≥ G M · a_H` for all `R > 0`.
3. **Baryonic mass ceiling from an observed minimum (`baryonic_mass_ceiling`):**
   any outer measurement `v_min` obeying `v_min⁴ ≥ G M · a_H` enforces
   `M ≤ v_min⁴ / (G · a_H)`, proving that a sharp outer decline below `(G M · a_H)^{1/4}`
   cannot occur without either lowering `M_bar`, lowering `a_H`, or turning on screening.
4. **Acceleration-scale floor ordering (`floor_ordering_lambda_H_mond`):**
   for `0 < a_Λ < a_H < a_0` and `G M > 0`, the quartic floors strictly obey
   `G M · a_Λ < G M · a_H < G M · a_0`.
5. **Quasi-Keplerian EFE screening limit (`efe_keplerian_transition`):**
   under the deep-EFE boost `1 + 1 / (2 e)` (simple `μ` large-`e` asymptotic) and radius `R > 0`,
   `v_c(R)² = (G M / R) · (1 + 1 / (2 e))` drops strictly below the unscreened floor
   `√(G M · a_H)` once `R > R_crit(e) = √(G M / a_H) · (1 + 1 / (2 e))`.

**What is taken.** Abstract positive real parameters `G, M, R, a_H, e` and radial force laws
(paired with Gaia DR3 Milky Way data tests against Ou+ 2024, Jiao+ 2023, and Eilers+ 2019 in
`rust/dm-landscape/src/mw_gaia_rc.rs`).

**What is not shown.** Full 3D anisotropic axisymmetric disc + halo Poisson solutions or
non-equilibrium disequilibrium terms (warp, Sagittarius infall, radial velocity cross-term).
-/

namespace DimensionalUnification.Hangs.MilkyWayDeclineBounds

noncomputable section

/-- Simple interpolating-function acceleration `g_simple = (g_N + √(g_N² + 4 g_N a_H)) / 2`. -/
def gSimple (aH gN : ℝ) : ℝ := (gN + Real.sqrt (gN ^ 2 + 4 * gN * aH)) / 2

/-- Radial Acceleration Relation interpolation `g_RAR = g_N / (1 - exp(-√(g_N / a_H)))`. -/
def gRAR (aH gN : ℝ) : ℝ := gN / (1 - Real.exp (-Real.sqrt (gN / aH)))

/-- **Simple-IF strictly enforces the asymptotic floor `v_c(R)⁴ > G M a_H` at every radius.** -/
theorem simple_if_velocity_floor {G M R aH : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (ha : 0 < aH) :
    G * M * aH < (R * gSimple aH (G * M / R ^ 2)) ^ 2 := by
  set gN := G * M / R ^ 2 with hgN_def
  have hgN : 0 < gN := div_pos (mul_pos hG hM) (sq_pos_of_pos hR)
  have harg : 0 < gN ^ 2 + 4 * gN * aH := by positivity
  have hsqrt_pos : 0 < Real.sqrt (gN ^ 2 + 4 * gN * aH) := Real.sqrt_pos.mpr harg
  have hsq : Real.sqrt (gN ^ 2 + 4 * gN * aH) ^ 2 = gN ^ 2 + 4 * gN * aH :=
    Real.sq_sqrt harg.le
  have hg_sq : gN * aH < (gSimple aH gN) ^ 2 := by
    unfold gSimple
    nlinarith [sq_nonneg gN, mul_pos hgN hsqrt_pos]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  calc G * M * aH
      = R ^ 2 * (gN * aH) := by rw [hgN_def]; field_simp
    _ < R ^ 2 * (gSimple aH gN) ^ 2 := mul_lt_mul_of_pos_left hg_sq hR2
    _ = (R * gSimple aH gN) ^ 2 := by ring

/-- **RAR interpolation enforces the asymptotic floor `v_c(R)⁴ ≥ G M a_H` at every radius.** -/
theorem rar_if_velocity_floor {G M R aH : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (ha : 0 < aH) :
    G * M * aH ≤ (R * gRAR aH (G * M / R ^ 2)) ^ 2 := by
  set gN := G * M / R ^ 2 with hgN_def
  have hgN : 0 < gN := div_pos (mul_pos hG hM) (sq_pos_of_pos hR)
  set x := Real.sqrt (gN / aH) with hx_def
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos hgN ha)
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-x) := by linarith
  have hden_le : 1 - Real.exp (-x) ≤ x := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hdiv_ge : gN / x ≤ gRAR aH gN := by
    unfold gRAR
    rw [← hx_def]
    exact div_le_div_of_nonneg_left hgN.le hden_pos hden_le
  have hsqrt_eq : (gN / x) ^ 2 = gN * aH := by
    have hx2 : x ^ 2 * aH = gN := by
      rw [Real.sq_sqrt (div_pos hgN ha).le]
      field_simp
    have hne : x ≠ 0 := hx.ne'
    have hane : aH ≠ 0 := ha.ne'
    field_simp [hne, hane]
    linarith [hx2]
  have hg_nn : 0 ≤ gN / x := div_nonneg hgN.le hx.le
  have hg_sq : gN * aH ≤ (gRAR aH gN) ^ 2 := by
    rw [← hsqrt_eq]
    nlinarith [hdiv_ge, hg_nn]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  calc G * M * aH
      = R ^ 2 * (gN * aH) := by rw [hgN_def]; field_simp
    _ ≤ R ^ 2 * (gRAR aH gN) ^ 2 := mul_le_mul_of_nonneg_left hg_sq hR2.le
    _ = (R * gRAR aH gN) ^ 2 := by ring

/-- **Any outer velocity obeying the asymptotic floor caps the allowed baryonic mass.** -/
theorem baryonic_mass_ceiling {G M aH vmin : ℝ}
    (hG : 0 < G) (ha : 0 < aH) (hfloor : G * M * aH ≤ vmin ^ 4) :
    M ≤ vmin ^ 4 / (G * aH) := by
  have hpos : 0 < G * aH := mul_pos hG ha
  rw [le_div_iff₀ hpos]
  linarith

/-- **Strict ordering of asymptotic velocity-fourth floors for `a_Λ < a_H(0) < a_0`.** -/
theorem floor_ordering_lambda_H_mond {G M aL aH a0 : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hLH : aL < aH) (hH0 : aH < a0) :
    G * M * aL < G * M * aH ∧ G * M * aH < G * M * a0 := by
  have hGM : 0 < G * M := mul_pos hG hM
  exact ⟨mul_lt_mul_of_pos_left hLH hGM, mul_lt_mul_of_pos_left hH0 hGM⟩

/-- **Beyond the screening radius `R_crit(e)`, the EFE quasi-Keplerian curve falls below the
unscreened asymptotic floor `√(G M a_H)`.** -/
theorem efe_keplerian_transition {G M aH R e : ℝ}
    (hG : 0 < G) (hM : 0 < M) (ha : 0 < aH) (hR : 0 < R) (_he : 0 < e)
    (hR_gt : Real.sqrt (G * M / aH) * (1 + 1 / (2 * e)) < R) :
    (G * M / R) * (1 + 1 / (2 * e)) < Real.sqrt (G * M * aH) := by
  have hGM : 0 < G * M := mul_pos hG hM
  have hsqrt_rel : Real.sqrt (G * M / aH) * aH = Real.sqrt (G * M * aH) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hmul : Real.sqrt (G * M * aH) * (1 + 1 / (2 * e)) < R * aH := by
    have h := mul_lt_mul_of_pos_right hR_gt ha
    calc Real.sqrt (G * M * aH) * (1 + 1 / (2 * e))
        = Real.sqrt (G * M / aH) * aH * (1 + 1 / (2 * e)) := by rw [hsqrt_rel]
      _ = Real.sqrt (G * M / aH) * (1 + 1 / (2 * e)) * aH := by ring
      _ < R * aH := h
  have hcross : G * M * (1 + 1 / (2 * e)) < R * Real.sqrt (G * M * aH) := by
    have hsq : Real.sqrt (G * M * aH) * Real.sqrt (G * M * aH) = G * M * aH :=
      Real.mul_self_sqrt (by positivity)
    have h1 := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr (by positivity : 0 < G * M * aH))
    have h2 : aH * (G * M * (1 + 1 / (2 * e))) < aH * (R * Real.sqrt (G * M * aH)) := by
      calc aH * (G * M * (1 + 1 / (2 * e)))
          = (G * M * aH) * (1 + 1 / (2 * e)) := by ring
        _ = (Real.sqrt (G * M * aH) * Real.sqrt (G * M * aH)) * (1 + 1 / (2 * e)) := by rw [hsq]
        _ = Real.sqrt (G * M * aH) * (1 + 1 / (2 * e)) * Real.sqrt (G * M * aH) := by ring
        _ < R * aH * Real.sqrt (G * M * aH) := h1
        _ = aH * (R * Real.sqrt (G * M * aH)) := by ring
    exact lt_of_mul_lt_mul_left h2 ha.le
  rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
  linarith

end

end DimensionalUnification.Hangs.MilkyWayDeclineBounds
