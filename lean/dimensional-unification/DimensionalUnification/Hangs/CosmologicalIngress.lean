import DimensionalUnification.Hangs.GoldilocksCascade

/-!
# Cosmological horizon drift and living thermodynamic ingress

Joins the cosmic horizon acceleration drift `a_H(z) = c H(z) / (2π)` (which predicts redshift
evolution in the baryonic Tully-Fisher relation) with the thermodynamic budget governing living
ingress into higher-dimensional reversible space:

1. **Horizon acceleration strictly rises with redshift (`horizon_accel_strict_mono_redshift`):**
   for `ΛCDM` (`c, H₀, Ω_m, Ω_Λ > 0`) and `0 ≤ z₁ < z₂`, `aHorizon z₁ < aHorizon z₂`.
2. **BTFR velocity boost from horizon drift (`btfr_vflat_boost_from_horizon_drift`):**
   for `G, M_b > 0` and `0 < a₁ < a₂`, `(G M_b a₁)^{1/4} < (G M_b a₂)^{1/4}`.
3. **Multiplicative living ingress leverage (`living_ingress_multiplicative_leverage`):**
   `2^(k₁ + k₂) = 2^k₁ * 2^k₂` and `k₁ < 2^k₁`, capturing compounding state-space access.
4. **Zero effort trapped at the crust (`zero_effort_trapped_at_crust_unit`):**
   `(2 : ℝ)^0 = 1`.
5. **Metabolic budget caps ingress (`metabolic_budget_caps_ingress`):**
   if `cBit > 0` and `cBit * dk ≤ Pmax * tau`, then `dk ≤ Pmax * tau / cBit`.

**What is taken.** Flat `ΛCDM` Friedmann factor `Ω_m (1+z)³ + Ω_Λ`, the `a_H = c H / (2π)`
horizon scale, and linear Landauer bit cost `cBit`.

**What is not shown.** Direct observational confirmation of `v_flat(z)` drift above `z = 2`
against JWST/ALMA systematics.
-/

namespace DimensionalUnification.Hangs.CosmologicalIngress

noncomputable section

/-- Flat `ΛCDM` squared Hubble rate. -/
def hubbleSq (H0 Om Ol z : ℝ) : ℝ :=
  H0 ^ 2 * (Om * (1 + z) ^ 3 + Ol)

/-- Cosmic horizon acceleration scale `a_H(z) = c H(z) / (2π)`. -/
def aHorizon (c H0 Om Ol z : ℝ) : ℝ :=
  c * Real.sqrt (hubbleSq H0 Om Ol z) / (2 * Real.pi)

/-- **Horizon acceleration strictly increases with redshift in flat `ΛCDM`.** -/
theorem horizon_accel_strict_mono_redshift {c H0 Om Ol z₁ z₂ : ℝ}
    (hc : 0 < c) (hH : 0 < H0) (hOm : 0 < Om) (hOl : 0 < Ol)
    (hz₁ : 0 ≤ z₁) (hlt : z₁ < z₂) :
    aHorizon c H0 Om Ol z₁ < aHorizon c H0 Om Ol z₂ := by
  unfold aHorizon hubbleSq
  have h1 : 0 ≤ 1 + z₁ := by linarith
  have hpow : (1 + z₁) ^ 3 < (1 + z₂) ^ 3 := pow_lt_pow_left₀ (by linarith) h1 (by norm_num)
  have hsq_nn : 0 ≤ H0 ^ 2 * (Om * (1 + z₁) ^ 3 + Ol) := by positivity
  have hsq_lt : H0 ^ 2 * (Om * (1 + z₁) ^ 3 + Ol) < H0 ^ 2 * (Om * (1 + z₂) ^ 3 + Ol) := by
    have hH2 : 0 < H0 ^ 2 := sq_pos_of_pos hH
    have hinner : Om * (1 + z₁) ^ 3 + Ol < Om * (1 + z₂) ^ 3 + Ol := by nlinarith
    exact mul_lt_mul_of_pos_left hinner hH2
  have hsrt : Real.sqrt (H0 ^ 2 * (Om * (1 + z₁) ^ 3 + Ol)) <
      Real.sqrt (H0 ^ 2 * (Om * (1 + z₂) ^ 3 + Ol)) :=
    Real.sqrt_lt_sqrt hsq_nn hsq_lt
  have hnum : c * Real.sqrt (H0 ^ 2 * (Om * (1 + z₁) ^ 3 + Ol)) <
      c * Real.sqrt (H0 ^ 2 * (Om * (1 + z₂) ^ 3 + Ol)) :=
    mul_lt_mul_of_pos_left hsrt hc
  exact div_lt_div_of_pos_right hnum (by positivity)

/-- **Rising horizon acceleration raises the BTFR flat rotation speed `(G M_b a)^{1/4}`.** -/
theorem btfr_vflat_boost_from_horizon_drift {G Mb a₁ a₂ : ℝ}
    (hG : 0 < G) (hM : 0 < Mb) (ha₁ : 0 < a₁) (hlt : a₁ < a₂) :
    (G * Mb * a₁) ^ ((1 : ℝ) / 4) < (G * Mb * a₂) ^ ((1 : ℝ) / 4) := by
  refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
  exact mul_lt_mul_of_pos_left hlt (mul_pos hG hM)

/-- **Living ingress state-space capacity compounds multiplicatively and exceeds effort.** -/
theorem living_ingress_multiplicative_leverage (k₁ k₂ : ℕ) :
    (2 : ℝ) ^ (k₁ + k₂) = (2 : ℝ) ^ k₁ * (2 : ℝ) ^ k₂ ∧ k₁ < 2 ^ k₁ :=
  ⟨pow_add (2 : ℝ) k₁ k₂, Nat.lt_two_pow_self⟩

/-- **Zero metabolic ingress effort yields unit factor (trapped at the crust).** -/
theorem zero_effort_trapped_at_crust_unit : (2 : ℝ) ^ (0 : ℕ) = 1 := by
  norm_num

/-- **Finite metabolic power `Pmax` over window `tau` caps sustainable ingress gain.** -/
theorem metabolic_budget_caps_ingress {cBit Pmax tau dk : ℝ}
    (hc : 0 < cBit) (hbud : cBit * dk ≤ Pmax * tau) :
    dk ≤ Pmax * tau / cBit :=
  (le_div_iff₀ hc).mpr (by linarith)

end

end DimensionalUnification.Hangs.CosmologicalIngress

#print axioms DimensionalUnification.Hangs.CosmologicalIngress.horizon_accel_strict_mono_redshift
#print axioms DimensionalUnification.Hangs.CosmologicalIngress.btfr_vflat_boost_from_horizon_drift
#print axioms DimensionalUnification.Hangs.CosmologicalIngress.living_ingress_multiplicative_leverage
#print axioms DimensionalUnification.Hangs.CosmologicalIngress.zero_effort_trapped_at_crust_unit
#print axioms DimensionalUnification.Hangs.CosmologicalIngress.metabolic_budget_caps_ingress
