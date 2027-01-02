import Mathlib

namespace RayRoles

noncomputable def score (a b r : ℝ) :=
  14 - max 0 (7-a+b) - 2*(1-r)*max 0 (7-b)

theorem anchor (r : ℝ) : score 12 5 r = 10+4*r := by
  unfold score
  norm_num
  ring

theorem tangent (a b : ℝ) (h : a^2+b^2=169) :
    24*(12-a) = 10*(b-5)+(12-a)^2+(b-5)^2 := by
  linear_combination -h

theorem optimum (a b r : ℝ) (h : a^2+b^2=169)
    (lo : 7/24 ≤ r) (hi : r ≤ 1) :
    score a b r + (1-r)*((12-a)^2+(b-5)^2)/17 ≤ 10+4*r := by
  have ht := tangent a b h
  have hh := le_max_right (0:ℝ) (7-a+b)
  have hp := le_max_left (0:ℝ) (7-a+b)
  have hl := le_max_right (0:ℝ) (7-b)
  unfold score
  nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (sub_nonneg.mpr hl),
    mul_nonneg (show 0 ≤ 1-r by linarith) (sub_nonneg.mpr hh),
    mul_nonneg (show 0 ≤ 24*r-7 by linarith) hp,
    congrArg (fun t : ℝ => (1-r)*t) ht]

theorem unique (a b r : ℝ) (h : a^2+b^2=169)
    (lo : 7/24 ≤ r) (hi : r < 1) (win : 10+4*r ≤ score a b r) :
    a=12 ∧ b=5 := by
  have hu := optimum a b r h lo hi.le
  have hz : (12-a)^2+(b-5)^2 ≤ 0 := by
    by_contra! hn
    linarith [mul_pos (sub_pos.mpr hi) hn]
  constructor <;> nlinarith [sq_nonneg (12-a), sq_nonneg (b-5)]

theorem ascending (a b r s : ℝ) (h : r ≤ s) : score a b r ≤ score a b s := by
  unfold score
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (le_max_left (0:ℝ) (7-b))]

theorem no_deal (a b r : ℝ) (h : a^2+b^2=169) (low : r ≤ 5/12) :
    score a b r ≤ 35/3 := by
  have hu := optimum a b (5/12) h (by norm_num) (by norm_num)
  nlinarith [ascending a b r (5/12) low, sq_nonneg (12-a), sq_nonneg (b-5)]

theorem deal (r : ℝ) : 35/3 < score 12 5 r ↔ 5/12 < r := by
  rw [anchor]
  constructor <;> intro h <;> linarith

theorem price (s : ℝ) : (1-2*(7/20:ℝ))*(3/32)*(s/14)-3/128 =
    (3*s-35)*3/4480 := by ring

theorem rotation (t : ℝ) :
    (12-10*t-12*t^2)^2+(5+24*t-5*t^2)^2=169*(1+t^2)^2 := by ring

theorem deviation (t r : ℝ) :
    (12-10*t-12*t^2) + (1-2*r)*(5+24*t-5*t^2) -
    (12+(1-2*r)*5)*(1+t^2) = t*(14-48*r-(34-20*r)*t) := by ring

theorem slope (a b r : ℝ) (ha : a ≤ 12) (hb : 5 < b)
    (hp : 0 ≤ a) (hr : 7/24 ≤ r) : a*(1-2*r) < b := by
  nlinarith

theorem joint_gain : ((3*(12:ℝ)-35)*3/4480) = 3/4480 := by norm_num

end RayRoles
