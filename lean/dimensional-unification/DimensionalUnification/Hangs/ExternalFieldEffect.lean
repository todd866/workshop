import DimensionalUnification.Hangs.PageCurveFold

/-!
# External Field Effect (EFE) in the Horizon-Fold hybrid model

Formalises the exact suppression of the 2D-pinned gravitational boost when a low-acceleration
galaxy (e.g., an ultra-diffuse galaxy such as NGC 1052-DF2 or NGC 1052-DF4) sits inside an
external gravitational field `g_ext`:

1. **Isolated boost exceeds unity (`boostFactor_gt_one`):**
   for any `aH > 0` and `g > 0`, `boostFactor aH g = (1 + √(1 + 4 aH / g)) / 2 > 1`.
2. **External field strictly suppresses the boost (`external_field_strictly_suppresses_boost`):**
   for any `g_ext > 0`, `efeBoost aH g_int g_ext = boostFactor aH (g_int + g_ext) < boostFactor aH g_int`.
3. **Strict anti-monotonicity in `g_ext` (`efe_monotone_decreasing_in_gext`):**
   stronger external fields monotonically drive the effective gravitational boost downward.
4. **Newtonian recovery in the strong-field limit (`strong_external_field_recovers_newtonian`):**
   using `√(1 + x) ≤ 1 + x / 2`, `efeBoost aH g_int g_ext - 1 ≤ aH / (g_int + g_ext) → 0`
   as `g_ext → ∞`.
5. **Hybrid convex discriminator (`hybrid_efe_convex_discriminator`):**
   for a hybrid mixture putting fraction `f` of the excess in the 2D-pinned channel (subject to
   the EFE) and `1 - f` in the isolated channel, the predicted velocity dispersion squared
   `hybridDispSq` decreases strictly with `f` and lies strictly between the pure EFE (`f = 1`)
   and pure isolated (`f = 0`) bounds whenever `0 < f < 1`.

**What is taken.** Isotropic total-field acceleration replacement `g_tot = g_int + g_ext` inside
the simple interpolation function `boostFactor`.

**What is not shown.** Full anisotropic 3D-tidal EFE tensor solutions or the microphysics fixing
the exact hybrid fraction `f` in cluster UDGs such as Dragonfly 44.
-/

namespace DimensionalUnification.Hangs.ExternalFieldEffect

noncomputable section

/-- Simple 2D-pinned acceleration boost factor `g_eff / g`. -/
def boostFactor (aH g : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * aH / g)) / 2

/-- Isotropic total-field External Field Effect boost factor. -/
def efeBoost (aH g_int g_ext : ℝ) : ℝ := boostFactor aH (g_int + g_ext)

/-- Hybrid velocity dispersion squared mixing EFE-sensitive fraction `f` with isolated boost `1 - f`. -/
def hybridDispSq (f σNsq aH g_int g_ext : ℝ) : ℝ :=
  f * (σNsq * efeBoost aH g_int g_ext) + (1 - f) * (σNsq * boostFactor aH g_int)

/-- **Any finite-`aH` pinned acceleration exceeds the Newtonian baseline.** -/
theorem boostFactor_gt_one {aH g : ℝ} (ha : 0 < aH) (hg : 0 < g) :
    1 < boostFactor aH g := by
  unfold boostFactor
  have hfrac : 0 < 4 * aH / g := div_pos (by linarith) hg
  have hsqrt : 1 < Real.sqrt (1 + 4 * aH / g) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * aH / g) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

/-- **A positive external field strictly suppresses the 2D-pinned boost.** -/
theorem external_field_strictly_suppresses_boost {aH g_int g_ext : ℝ}
    (ha : 0 < aH) (hi : 0 < g_int) (he : 0 < g_ext) :
    efeBoost aH g_int g_ext < boostFactor aH g_int := by
  unfold efeBoost boostFactor
  have hlt : g_int < g_int + g_ext := by linarith
  have hfrac : 4 * aH / (g_int + g_ext) < 4 * aH / g_int :=
    div_lt_div_of_pos_left (by linarith) hi hlt
  have hnn : 0 ≤ 1 + 4 * aH / (g_int + g_ext) := by
    have : 0 < 4 * aH / (g_int + g_ext) := div_pos (by linarith) (by linarith)
    linarith
  have hsqrt : Real.sqrt (1 + 4 * aH / (g_int + g_ext)) < Real.sqrt (1 + 4 * aH / g_int) :=
    Real.sqrt_lt_sqrt hnn (by linarith)
  linarith

/-- **The EFE boost is strictly decreasing in external field strength `g_ext`.** -/
theorem efe_monotone_decreasing_in_gext {aH g_int g_ext1 g_ext2 : ℝ}
    (ha : 0 < aH) (hi : 0 < g_int) (he1 : 0 ≤ g_ext1) (h12 : g_ext1 < g_ext2) :
    efeBoost aH g_int g_ext2 < efeBoost aH g_int g_ext1 := by
  unfold efeBoost boostFactor
  have hpos1 : 0 < g_int + g_ext1 := by linarith
  have hlt : g_int + g_ext1 < g_int + g_ext2 := by linarith
  have hfrac : 4 * aH / (g_int + g_ext2) < 4 * aH / (g_int + g_ext1) :=
    div_lt_div_of_pos_left (by linarith) hpos1 hlt
  have hnn : 0 ≤ 1 + 4 * aH / (g_int + g_ext2) := by
    have : 0 < 4 * aH / (g_int + g_ext2) := div_pos (by linarith) (by linarith)
    linarith
  have hsqrt : Real.sqrt (1 + 4 * aH / (g_int + g_ext2)) <
      Real.sqrt (1 + 4 * aH / (g_int + g_ext1)) :=
    Real.sqrt_lt_sqrt hnn (by linarith)
  linarith

private lemma sqrt_one_add_le_half {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- **Strong external fields recover the Newtonian limit arbitrarily closely.** -/
theorem strong_external_field_recovers_newtonian {aH g_int : ℝ}
    (ha : 0 < aH) (hi : 0 < g_int) :
    ∀ ε : ℝ, 0 < ε → ∃ G₀ : ℝ, 0 < G₀ ∧ ∀ g_ext : ℝ, G₀ ≤ g_ext →
      efeBoost aH g_int g_ext - 1 < ε := by
  intro ε hε
  refine ⟨aH / ε + 1, by positivity, ?_⟩
  intro g_ext hg
  have hpos_ext : 0 < g_ext := by
    have : 0 < aH / ε := div_pos ha hε
    linarith
  have hpos_tot : 0 < g_int + g_ext := by linarith
  have hbound : efeBoost aH g_int g_ext - 1 ≤ aH / (g_int + g_ext) := by
    unfold efeBoost boostFactor
    have hx : 0 ≤ 4 * aH / (g_int + g_ext) := (div_pos (by linarith) hpos_tot).le
    have hsq := sqrt_one_add_le_half hx
    have hrew : 4 * aH / (g_int + g_ext) / 2 = 2 * (aH / (g_int + g_ext)) := by ring
    linarith
  have hgt : aH / ε < g_int + g_ext := by linarith
  have hmul : aH < ε * (g_int + g_ext) := by
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have hdiv : aH / (g_int + g_ext) < ε := (div_lt_iff₀ hpos_tot).mpr (by linarith)
  linarith

/-- **Hybrid dispersion squared strictly separates EFE-sensitive from isolated branches.** -/
theorem hybrid_efe_convex_discriminator {σNsq aH g_int g_ext : ℝ}
    (hσ : 0 < σNsq) (ha : 0 < aH) (hi : 0 < g_int) (he : 0 < g_ext) :
    (∀ f₁ f₂ : ℝ, f₁ < f₂ →
      hybridDispSq f₂ σNsq aH g_int g_ext < hybridDispSq f₁ σNsq aH g_int g_ext) ∧
    (∀ f : ℝ, 0 < f → f < 1 →
      hybridDispSq 1 σNsq aH g_int g_ext < hybridDispSq f σNsq aH g_int g_ext ∧
      hybridDispSq f σNsq aH g_int g_ext < hybridDispSq 0 σNsq aH g_int g_ext) := by
  have hsup := external_field_strictly_suppresses_boost ha hi he
  have hdiff : 0 < σNsq * (boostFactor aH g_int - efeBoost aH g_int g_ext) :=
    mul_pos hσ (sub_pos.mpr hsup)
  have hanti : ∀ f₁ f₂ : ℝ, f₁ < f₂ →
      hybridDispSq f₂ σNsq aH g_int g_ext < hybridDispSq f₁ σNsq aH g_int g_ext := by
    intro f₁ f₂ h12
    unfold hybridDispSq
    have hmul : 0 < (f₂ - f₁) * (σNsq * (boostFactor aH g_int - efeBoost aH g_int g_ext)) :=
      mul_pos (sub_pos.mpr h12) hdiff
    linarith
  refine ⟨hanti, ?_⟩
  intro f hf0 hf1
  exact ⟨hanti f 1 hf1, hanti 0 f hf0⟩

end

end DimensionalUnification.Hangs.ExternalFieldEffect

#print axioms DimensionalUnification.Hangs.ExternalFieldEffect.boostFactor_gt_one
#print axioms DimensionalUnification.Hangs.ExternalFieldEffect.external_field_strictly_suppresses_boost
#print axioms DimensionalUnification.Hangs.ExternalFieldEffect.efe_monotone_decreasing_in_gext
#print axioms DimensionalUnification.Hangs.ExternalFieldEffect.strong_external_field_recovers_newtonian
#print axioms DimensionalUnification.Hangs.ExternalFieldEffect.hybrid_efe_convex_discriminator
