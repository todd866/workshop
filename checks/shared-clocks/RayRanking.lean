import Mathlib

namespace RayRanking

theorem coordinates (x y c : ℝ) :
    x^2+y^2+c*(x-y)^2 = ((x+y)^2+(1+2*c)*(x-y)^2)/2 := by ring

theorem stable (x y : ℝ) :
    x^2+y^2-7*x*y/4 = ((x+y)^2+15*(x-y)^2)/16 := by ring

theorem thin (x y : ℝ) (h : x^2+y^2-7*x*y/4 < 10) : |x| < 7 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (8*y-7*x)]

theorem single : (2:ℝ)*14/105 < 1 := by norm_num

theorem distortion (w t : ℝ) (lo : 13 ≤ w) (hi : w ≤ 17)
    (ht : 0 < t) (h : t^2=15/w) :
    t ≤ 27/25 ∧ t*w ≤ (27/25)*15 := by
  have hp : 0 < w := by linarith
  have hr := (eq_div_iff hp.ne').mp h
  have hu : t^2 ≤ 15/13 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr lo)]
  have hv : (t*w)^2 = 15*w := by linear_combination w*hr
  constructor <;> nlinarith

theorem density (t w u v : ℝ) (h : t ≤ 27/25) (g : t*w ≤ 27/25*15) :
    t*(u^2+w*v^2) ≤ (27/25)*(u^2+15*v^2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg u),
    mul_nonneg (sub_nonneg.mpr g) (sq_nonneg v)]

theorem moment (h r : ℝ) (hh : 1/170 < h)
    (hr : r^2 ≤ 1/(401*(27/25)*h)) : r < 63/100 := by
  have hp : 0 < h := by linarith
  have hu := (le_div_iff₀ (by positivity : 0 < 401*(27/25)*h)).mp hr
  nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ h-1/170 by linarith)]

theorem overlap (p r : ℝ) (hp : 25/8 < p) (hr : r < 63/100) :
    11/20 < (1-2*r/p)/(27/25) := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<27/25), lt_sub_comm,
      div_lt_iff₀ (by linarith : 0 < p)]
  linarith

theorem peak (h : ℝ) (hh : h < 589/100000) : 400*h ≤ 59/25 := by linarith

theorem growth (a m : ℝ) (ha : 11/20 < a) (hm : m < 3/100) :
    1 < (19/20)*(2-59/25*m)*a := by nlinarith

theorem founder (h : ℝ) (hh : 1/170 < h) : 1/1500 < 4*h*(3/100) := by linarith

end RayRanking
