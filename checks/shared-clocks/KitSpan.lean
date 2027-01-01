import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Tilted first moments for the turn ratios in KIT_SPAN.md.
    The enumeration of the physical rows is external (kit_span.py). -/

namespace KitSpan

theorem low_gap : 9842^100 * 10^15 < (10000:ℕ)^100 * 9^15 := by decide
theorem high_gap : 102688^100 * 20^19 < (100000:ℕ)^100 * 23^19 := by decide

-- T sends a vector of future weights to weighted expected offspring.
theorem iterate_bound {ι : Type} (T : (ι → ℝ) → ι → ℝ) (w : ι → ℝ)
    (mono : Monotone T)
    (scale : ∀ (a : ℝ) (x : ι → ℝ), T (a • x) = a • T x)
    {r : ℝ} (hr : 0 ≤ r) (row : T w ≤ r • w) (n : ℕ) :
    T^[n] w ≤ (r^n) • w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    apply (mono ih).trans
    rw [scale, mul_smul]
    exact fun i => mul_le_mul_of_nonneg_left (row i) (pow_nonneg hr n)

-- Fix a residue j. The factor c absorbs the rounding of the bad threshold.
theorem tail_sum (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) {r q c : ℝ} {m : ℕ}
    (hr : 0 ≤ r) (hq : 0 < q) (gap : r^m < q) (j : ℕ)
    (bound : ∀ k, p k * q^k ≤ r^(m*k+j) * c) : Summable p := by
  have geom := summable_geometric_of_lt_one
    (div_nonneg (pow_nonneg hr m) hq.le) ((div_lt_one hq).mpr gap)
  refine Summable.of_nonneg_of_le hp ?_ (geom.mul_right (r^j*c))
  intro k
  change p k ≤ (r^m / q)^k * (r^j*c)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq k)]
  have h := bound k
  rw [pow_add, pow_mul, mul_assoc] at h
  exact h

-- Aggregate bound for actual turns, even when some relative heights are negative.
theorem turn_sum {ι : Type} (s : Finset ι) (b : ι → ℤ) (k : ℤ) {z : ℝ}
    (hz : 1 < z) (h2 : z ≤ 2) (small : ∑ i ∈ s, z ^ b i ≤ z ^ k) :
    ∑ i ∈ s, (2:ℝ) ^ b i ≤ 2 ^ k := by
  have pos : 0 < z := lt_trans zero_lt_one hz
  have h (i) (hi : i ∈ s) : b i ≤ k := by
    apply (zpow_le_zpow_iff_right₀ hz).mp
    exact (Finset.single_le_sum (f := fun j => z ^ b j)
      (fun j _ => (zpow_pos pos (b j)).le) hi).trans small
  calc
    _ ≤ ∑ i ∈ s, (2/z)^k * z ^ b i := by
      apply Finset.sum_le_sum
      intro i hi
      have t := zpow_le_zpow_right₀ ((one_le_div pos).mpr h2) (h i hi)
      have u := mul_le_mul_of_nonneg_right t (zpow_pos pos (b i)).le
      rwa [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ pos.ne')] at u
    _ ≤ (2/z)^k * z ^ k := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left small (zpow_pos (div_pos zero_lt_two pos) k).le
    _ = _ := by rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ pos.ne')]

end KitSpan
