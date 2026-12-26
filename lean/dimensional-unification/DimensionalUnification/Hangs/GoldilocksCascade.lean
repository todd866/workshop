import DimensionalUnification.Hangs.ProgrammableMetaTime

/-!
# Goldilocks translator dimension and the four-domain cascade

Formalizes why cross-domain translation between incompatible low-dimensional records sits at a
unique finite lifted dimension `k = m` (the Goldilocks V-curve minimum), rather than either
fixed low-D projection (`k < m`) or runaway high-D upkeep (`k > m`):

1. **Low-D compression deficit (`low_dim_compression_deficit_pos`):**
   whenever mediator dimension `d < m`, the lost-mode count `(m : ℝ) - (d : ℝ)` is strictly
   positive.
2. **Goldilocks V-curve unique minimum (`goldilocks_v_curve_unique_minimum`):**
   for `vCurve cLoss cUp m k = cLoss * max 0 (m - k) + cUp * k` with `0 < cUp < cLoss`,
   the unique global minimum over all `k : ℝ` occurs at `k = m` with value `cUp * m`.
3. **Cascade transfer product monotonicity (`cascade_transfer_product_strict_mono`):**
   end-to-end fidelity `η₁ * η₂ * η₃` across a 4-domain cascade is strictly positive and
   strictly increases with any intermediate stage's fidelity.
4. **Lifted mediator beats direct low-D (`lifted_mediator_beats_direct_low_d`):**
   whenever direct low-D incompatibility loss exceeds finite lifted upkeep, lifting yields a
   strictly positive net saving `lDirect - lUpkeep > 0`.
5. **Deeper SA bubble exponential advantage (`deeper_sa_bubble_exponential_advantage`):**
   for `dA < dB : ℕ`, the deeper hysteresis bubble holds at least a factor of `2` more
   addressable branches (`2 ≤ 2 ^ (dB - dA)` and `2 ^ dA < 2 ^ dB`).

**What is taken.** Piecewise-linear translation-loss plus upkeep objective `vCurve`.

**What is not shown.** Exact physical calibration of `cLoss / cUp` for specific biological or
cosmological interfaces.
-/

namespace DimensionalUnification.Hangs.GoldilocksCascade

/-- Goldilocks translation cost: projection loss below `m` plus upkeep above. -/
def vCurve (cLoss cUp m k : ℝ) : ℝ :=
  cLoss * max 0 (m - k) + cUp * k

/-- **Projecting an `m`-mode source into `d < m` dimensions leaves a strict mode deficit.** -/
theorem low_dim_compression_deficit_pos {d m : ℕ} (h : d < m) :
    0 < (m : ℝ) - (d : ℝ) := by
  have hc : (d : ℝ) < (m : ℝ) := by exact_mod_cast h
  linarith

/-- **The Goldilocks V-curve attains its unique global minimum at `k = m`.** -/
theorem goldilocks_v_curve_unique_minimum {cLoss cUp m : ℝ}
    (hup : 0 < cUp) (hlt : cUp < cLoss) :
    vCurve cLoss cUp m m = cUp * m ∧
    ∀ k : ℝ, k ≠ m → vCurve cLoss cUp m m < vCurve cLoss cUp m k := by
  have hval : vCurve cLoss cUp m m = cUp * m := by
    simp [vCurve]
  refine ⟨hval, ?_⟩
  intro k hne
  rw [hval]
  unfold vCurve
  rcases lt_or_gt_of_ne hne with hkm | hmk
  · have hm : max (0 : ℝ) (m - k) = m - k := max_eq_right (by linarith)
    rw [hm]
    nlinarith
  · have hm : max (0 : ℝ) (m - k) = 0 := max_eq_left (by linarith)
    rw [hm]
    nlinarith

/-- **End-to-end 4-domain cascade fidelity strictly increases with any stage improvement.** -/
theorem cascade_transfer_product_strict_mono {e1 e2 e2' e3 : ℝ}
    (h1 : 0 < e1) (h2 : 0 < e2) (h3 : 0 < e3) (hlt : e2 < e2') :
    0 < e1 * e2 * e3 ∧ e1 * e2 * e3 < e1 * e2' * e3 := by
  refine ⟨by positivity, ?_⟩
  have h12 : e1 * e2 < e1 * e2' := mul_lt_mul_of_pos_left hlt h1
  exact mul_lt_mul_of_pos_right h12 h3

/-- **A lifted mediator with lower upkeep than direct incompatibility loss yields strict saving.** -/
theorem lifted_mediator_beats_direct_low_d {lDirect lUpkeep : ℝ} (h : lUpkeep < lDirect) :
    0 < lDirect - lUpkeep := by
  linarith

/-- **Each extra hysteresis depth level doubles addressable branches (`dA < dB → 2 ≤ 2^(dB-dA)`).** -/
theorem deeper_sa_bubble_exponential_advantage {dA dB : ℕ} (h : dA < dB) :
    2 ≤ 2 ^ (dB - dA) ∧ 2 ^ dA < 2 ^ dB := by
  refine ⟨?_, Nat.pow_lt_pow_right (by norm_num) h⟩
  have h1 : 1 ≤ dB - dA := by omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (dB - dA) := Nat.pow_le_pow_right (by norm_num) h1

end DimensionalUnification.Hangs.GoldilocksCascade

#print axioms DimensionalUnification.Hangs.GoldilocksCascade.low_dim_compression_deficit_pos
#print axioms DimensionalUnification.Hangs.GoldilocksCascade.goldilocks_v_curve_unique_minimum
#print axioms DimensionalUnification.Hangs.GoldilocksCascade.cascade_transfer_product_strict_mono
#print axioms DimensionalUnification.Hangs.GoldilocksCascade.lifted_mediator_beats_direct_low_d
#print axioms DimensionalUnification.Hangs.GoldilocksCascade.deeper_sa_bubble_exponential_advantage
