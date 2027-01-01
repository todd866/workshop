import Mathlib

namespace KitRules

theorem threshold (r : ℝ) :
    1/25 < (1-r)*(7644709/222090000) + r*(22635823/208230000) ↔
    781740221/10410097500 < r := by
  constructor <;> intro h <;> linarith

theorem margin (a b r : ℝ) (ha : 47/1000 ≤ (1-1/5)*a + (1/5)*b)
    (hb : 47/1000 ≤ b) (hr : 1/5 ≤ r) (hu : r ≤ 1) :
    7/1000 ≤ (1-r)*a + r*b - 1/25 := by
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr)]

theorem odds_step (h u q : ℝ) (hh : 0 < h) (hu : h ≤ 2)
    (hg : 7/1000 ≤ h-u) (hq : 0 ≤ q) :
    q*u/h ≤ q*(1993/2000) := by
  rw [div_le_iff₀ hh]
  have k : u ≤ (1993/2000)*h := by linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left k hq

theorem fixation (q : ℕ → ℝ) (hn : ∀ n, 0 ≤ q n)
    (step : ∀ n, q (n+1) ≤ q n * (1993/2000)) :
    Filter.Tendsto q Filter.atTop (nhds 0) := by
  have bound : ∀ n : ℕ, q n ≤ q 0 * (1993/2000)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1993/2000 by norm_num) (by norm_num)).const_mul (q 0)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn bound

theorem record_bound (a b c : ℕ) (h : a ≤ c+1) :
    min a b ≤ min b c + 1 := by omega

end KitRules
