import Mathlib

namespace RayCanopy

theorem filter (s e b : ZMod 4) :
    (s+e)-(e+s-b) = b := by abel

theorem restore (s e b : ZMod 4) :
    ((s+e)-s, (s+e)-(e+s-b)) = (e,b) := by simp [filter]

theorem sector (x y : ℝ) :
    ((x+y)/2)^2 + ((x-y)/2)^2 = (x^2+y^2)/2 := by ring

theorem avgPow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((a+b)/2)^n ≤ (a^n+b^n)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    have h : 0 ≤ (a^n-b^n)*(a-b) := by
      rcases le_total a b with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha h n))
          (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h n)) (sub_nonneg.mpr h)
    nlinarith [mul_le_mul_of_nonneg_right ih (show 0 ≤ (a+b)/2 by positivity)]

theorem powSum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n) :
    a^n+b^n ≤ (a+b)^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ, pow_succ, pow_succ, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (by linarith) n) ha)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (by linarith) n) hb)

theorem evenBound (x y : ℝ) (n : ℕ) (hn : 0 < n) :
    ((((x+y)/2)^2)^n + (((x-y)/2)^2)^n)/2 ≤ ((x^2)^n+(y^2)^n)/4 := by
  have h := powSum (sq_nonneg ((x+y)/2)) (sq_nonneg ((x-y)/2)) hn
  rw [sector] at h
  linarith [avgPow (x^2) (y^2) (sq_nonneg x) (sq_nonneg y) n]

theorem gap (x y : ℝ) :
    (x^4+y^4)/4 - (((x+y)/2)^4+((x-y)/2)^4)/2 =
    (3/16)*(x^2-y^2)^2 := by ring

theorem selection (c : ℝ) :
    1/4 + c < (1+2*(1/2)^2)/4 ↔ c < 1/8 := by
  constructor <;> intro h <;> linarith

theorem moment (b m : ℝ) (hb : 0 < b) :
    (b*m/2+b*(b-1)/16)/(b/4)^2 = (8*m+b-1)/b := by
  field_simp
  ring

theorem ceiling (b m : ℝ) (hb : 8 < b) (h : m ≤ (b-1)/(b-8)) :
    (8*m+b-1)/b ≤ (b-1)/(b-8) := by
  rw [div_le_iff₀ (by linarith : 0 < b)]
  have h' := (le_div_iff₀ (by linarith : 0 < b-8)).mp h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < b-8)]
  nlinarith

end RayCanopy
