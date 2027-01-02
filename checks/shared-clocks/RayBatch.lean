import Mathlib

namespace RayBatch

-- Discounted returns and costs here are normalised by 1-d.
theorem max_run (x a b c h w s : ℝ) (hx : 0 < x) (hu : x < 1)
    (hw : 0 < w) (hs : 0 < s)
    (hb : w = b*(1-x)-c+x*h)
    (ht : (h+s)*(1-x) ≤ (a+b)*(1-x)-2*c) :
    c*(1+x) < (b+x*a)*(1-x) := by
  have hh := mul_le_mul_of_nonneg_left ht hx.le
  have hp := mul_pos hw (sub_pos.mpr hu)
  have hq := mul_pos hx (mul_pos hs (sub_pos.mpr hu))
  nlinarith [congrArg (fun t : ℝ => t*(1-x)) hb]

theorem block_identity (x a b c w s : ℝ)
    (hw : w = b*(1-x)-c+x*s) (hs : s = a*(1-x)-c+x*w) :
    w*(1-x^2) = (b+x*a)*(1-x)-c*(1+x) := by
  linear_combination hw + x*hs

theorem strict_block (x a b c w s : ℝ) (hx : 0 < x) (hu : x < 1)
    (hw : w = b*(1-x)-c+x*s) (hs : s = a*(1-x)-c+x*w) :
    0 < w ↔ c*(1+x) < (b+x*a)*(1-x) := by
  have hi := block_identity x a b c w s hw hs
  have hp : 0 < 1-x^2 := by nlinarith
  constructor
  · intro h
    linarith [mul_pos h hp]
  · intro h
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hp.le]

theorem cutoff (x a b c : ℝ) (hx : 0 < x) (hu : x < 1)
    (hc : 0 ≤ c) (ha : b+x*a ≤ 0) :
    (b+x*a)*(1-x) ≤ c*(1+x) :=
  le_trans (mul_nonpos_of_nonpos_of_nonneg ha (by linarith))
    (mul_nonneg hc (by linarith))

theorem weighted (x a b : ℝ) (h : b+(5/7)*a ≤ 0) (ha : 0 < a) (hx : x ≤ 5/7) :
    b+x*a ≤ 0 := by nlinarith

theorem envelope (x a b : ℝ) (h : b+(5/7)*a ≤ 0) (ha : a ≤ 7) (hx : 5/7 ≤ x) :
    b+x*a ≤ 7*x-5 := by nlinarith

theorem cost_order :
    (7*(9/10:ℝ)^3-5)*(1-(9/10)^3)/(1+(9/10)^3) < 1/20 ∧
    (7*(9/10:ℝ)-5)*(1-9/10)/(1+9/10) < 69/1000 ∧
    (69/1000:ℝ) < (7*(9/10)^2-5)*(1-(9/10)^2)/(1+(9/10)^2) ∧
    (9/10:ℝ)^4 < 5/7 := by norm_num

theorem rotation (r : ℝ) (k : ℕ)
    (hk : 0 < k) (h : 2*r*k ≤ 1) (g : 1 ≤ 2*r*k) :
    r = 1/(2*k) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [eq_div_iff (by positivity : (2:ℝ)*k ≠ 0)]
  nlinarith

end RayBatch
