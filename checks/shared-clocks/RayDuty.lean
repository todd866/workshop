import Mathlib

namespace RayDuty

theorem restore {gap x y : ℝ} (h : gap^2 = x^2+2*y^2) (hy : y = 0) :
    |gap| = |x| := by
  rw [hy] at h
  nlinarith [sq_abs gap, sq_abs x, abs_nonneg gap, abs_nonneg x]

theorem loss {d s q u : ℝ} (hd : d ≤ q) (h : 0 ≤ s) (he : u = d-s) :
    u ≤ q := by linarith

theorem service {s x y z : ℝ} (hx : x ≤ 2/9) (hy : y ≤ 2/9) (hz : z ≤ 2/9) :
    (2/3)*(s-1) ≤ (2/3)*s-(x+y+z) := by linarith

theorem mass {b f : ℝ} (hb : 0 < b) (hf : 0 < f) :
    1/(1+b/f) = f/(b+f) := by
  field_simp
  ring

theorem efficiency {b f : ℝ} (hb : 0 ≤ b) (hf : 0 < f) :
    1/2 < 2/3*(b-1)/(b+f) ↔ 3*f+4 < b := by
  rw [lt_div_iff₀ (by positivity : 0 < b+f)]
  constructor <;> intro h <;> linarith

theorem inverse {b f : ℝ} (hb : 0 ≤ b) (hf : 0 < f) :
    2/3*(b-1)/(b+f) = 2/3 - (2/3)*(f+1)/(b+f) := by
  have h : 0 < b+f := by positivity
  field_simp
  ring

theorem search {m u : ℝ} (hm : 1 ≤ m) (hu : u ≤ m-1) :
    u/m ≤ 1-1/m := by
  have h : 0 < m := by linarith
  rw [div_le_iff₀ h, sub_mul, div_mul_cancel₀ _ h.ne']
  linarith

theorem gain {b f h c : ℝ} (hb : 0 ≤ b) (hf : 0 < f) (hh : 0 < h) :
    2/3*(b-1)/(b+f) + c < 2/3*(b+h-1)/(b+h+f) ↔
      c*(b+f)*(b+h+f) < 2/3*h*(f+1) := by
  have h1 : 0 < b+f := by positivity
  have h2 : 0 < b+h+f := by positivity
  rw [← lt_sub_iff_add_lt', div_sub_div _ _ h2.ne' h1.ne', lt_div_iff₀ (mul_pos h2 h1)]
  constructor <;> intro a <;> linarith

theorem warm {arc ideal actual : ℝ} (hl : 32*(13/10-1/128) ≤ arc)
    (hi : 27/100*arc-28/100 ≤ ideal)
    (ha : ideal/(13/10+1/128)-32/48 ≤ actual) :
    32*(2/9)+2/9 < actual := by
  norm_num at hl hi ha ⊢
  linarith

theorem cover {f b w t : ℝ} (h : f+w ≤ t) (h' : t ≤ b-w) :
    f+w ≤ f+b-t ∧ 2*(f+w) ≤ f+b := by
  constructor <;> linarith

end RayDuty
