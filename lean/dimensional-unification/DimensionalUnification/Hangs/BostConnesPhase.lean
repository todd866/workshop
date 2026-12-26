import DimensionalUnification.Hangs.ContinuumCutoffApproach

/-!
# Bost–Connes prime partition function and the `β → 1⁺` phase transition

Advances Roadmap Win #2 (`PrimeMixtures`): establishes the elementary analytic structure of
Euler factors and the prime free energy in the Bost–Connes bosonic prime gas, plus the dyadic
harmonic lower bound underlying the pole at `β = 1`.

1. **Each Euler factor strictly exceeds one (`euler_factor_gt_one`):**
   for `p > 1` and `β > 0`, `1 < (1 - p ^ (-β))⁻¹`.
2. **Each Euler factor strictly decreases with inverse temperature
   (`euler_factor_strict_anti_beta`):**
   for `p > 1` and `0 < β₁ < β₂`, `eulerFactor p β₂ < eulerFactor p β₁`.
3. **Per-prime free-energy contribution is strictly negative
   (`prime_free_energy_strictly_negative`):**
   for `p > 1` and `β > 0`, `Real.log (1 - p ^ (-β)) < 0`.
4. **Inserting a prime strictly increases the truncated Euler product
   (`truncated_euler_product_grows_on_insert`):**
   for `Z > 0`, `p > 1`, `β > 0`, `Z < Z * eulerFactor p β`.
5. **Dyadic harmonic block lower bound (`harmonic_dyadic_lower_bound`):**
   for every `k : ℕ`, `1 / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), 1 / (2 ^ k + i + 1)`.

**What is taken.** Real-valued Euler factor expressions `(1 - p ^ (-β))⁻¹` for `p > 1`, `β > 0`.

**What is not shown.** Dynamic derivation of the physical inverse temperature `β` or the
full C*-algebraic KMS classification of Bost–Connes (1995).
-/

namespace DimensionalUnification.Hangs.BostConnesPhase

/-- Local Euler factor `(1 - p ^ (-β))⁻¹` for a bosonic prime mode `p` at inverse temperature `β`. -/
noncomputable def eulerFactor (p β : ℝ) : ℝ :=
  (1 - p ^ (-β))⁻¹

/-- Per-prime free-energy contribution `log (1 - p ^ (-β))`. -/
noncomputable def primeFreeEnergy (p β : ℝ) : ℝ :=
  Real.log (1 - p ^ (-β))

/-- **Every prime mode contributes an Euler factor strictly greater than `1` for `β > 0`.** -/
theorem euler_factor_gt_one {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    1 < eulerFactor p β := by
  unfold eulerFactor
  have hpow_pos : 0 < p ^ (-β) := Real.rpow_pos_of_pos (by linarith) (-β)
  have hpow_lt : p ^ (-β) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : -β < 0)
    simpa [Real.rpow_zero] using h
  have hden_pos : 0 < 1 - p ^ (-β) := by linarith
  have hden_lt : 1 - p ^ (-β) < 1 := by linarith
  exact (one_lt_inv₀ hden_pos).mpr hden_lt

/-- **Each Euler factor strictly decreases as the system cools (`β₁ < β₂`).** -/
theorem euler_factor_strict_anti_beta {p β₁ β₂ : ℝ}
    (hp : 1 < p) (hβ₁ : 0 < β₁) (hlt : β₁ < β₂) :
    eulerFactor p β₂ < eulerFactor p β₁ := by
  unfold eulerFactor
  have hpow_lt1 : p ^ (-β₁) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : -β₁ < 0)
    simpa [Real.rpow_zero] using h
  have hpow_mono : p ^ (-β₂) < p ^ (-β₁) :=
    Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : -β₂ < -β₁)
  have hden₁_pos : 0 < 1 - p ^ (-β₁) := by linarith
  have hden_lt : 1 - p ^ (-β₁) < 1 - p ^ (-β₂) := by linarith
  exact inv_strictAnti₀ hden₁_pos hden_lt

/-- **Every prime mode lowers the free energy strictly (`log (1 - p ^ (-β)) < 0`).** -/
theorem prime_free_energy_strictly_negative {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    primeFreeEnergy p β < 0 := by
  unfold primeFreeEnergy
  have hpow_pos : 0 < p ^ (-β) := Real.rpow_pos_of_pos (by linarith) (-β)
  have hpow_lt : p ^ (-β) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith : -β < 0)
    simpa [Real.rpow_zero] using h
  exact Real.log_neg (by linarith) (by linarith)

/-- **Inserting an additional prime mode strictly increases any positive truncated Euler product.** -/
theorem truncated_euler_product_grows_on_insert {Z p β : ℝ}
    (hZ : 0 < Z) (hp : 1 < p) (hβ : 0 < β) :
    Z < Z * eulerFactor p β :=
  lt_mul_of_one_lt_right hZ (euler_factor_gt_one hp hβ)

/-- **Each dyadic harmonic block `(2^k, 2^(k+1)]` contributes at least `1/2`, driving the `β → 1⁺` pole.** -/
theorem harmonic_dyadic_lower_bound (k : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k + i + 1 : ℕ) : ℝ) := by
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hterm : ∀ i ∈ Finset.range (2 ^ k),
      (1 : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) ≤ (1 : ℝ) / ((2 ^ k + i + 1 : ℕ) : ℝ) := by
    intro i hi
    have hi_lt : i < 2 ^ k := Finset.mem_range.mp hi
    have hden_le : ((2 ^ k + i + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ k + i + 1 ≤ 2 * 2 ^ k)
    have hden_pos : (0 : ℝ) < ((2 ^ k + i + 1 : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le hden_pos hden_le
  calc
    (1 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ))) := by
      field_simp [hpow_pos.ne']
    _ = ∑ _i ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 ^ k + i + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum hterm

end DimensionalUnification.Hangs.BostConnesPhase

#print axioms DimensionalUnification.Hangs.BostConnesPhase.euler_factor_gt_one
#print axioms DimensionalUnification.Hangs.BostConnesPhase.euler_factor_strict_anti_beta
#print axioms DimensionalUnification.Hangs.BostConnesPhase.prime_free_energy_strictly_negative
#print axioms DimensionalUnification.Hangs.BostConnesPhase.truncated_euler_product_grows_on_insert
#print axioms DimensionalUnification.Hangs.BostConnesPhase.harmonic_dyadic_lower_bound
