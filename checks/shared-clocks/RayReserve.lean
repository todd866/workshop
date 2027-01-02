import Mathlib

namespace RayReserve

theorem combiner (x y z w : ℝ) :
    ((x+z)^2+(y+w)^2)/4 + ((x-z)^2+(y-w)^2)/4 =
      (x^2+y^2+z^2+w^2)/2 := by ring

theorem split (x y r : ℝ) (hr : r^2=3) :
    2/3*(x^2+((x+r*y)/2)^2+((-x+r*y)/2)^2) = x^2+y^2 := by
  linear_combination y^2/3*hr

theorem weakest (x y r : ℝ) (hr : r^2=3) (h : x^2+y^2 ≤ 1) :
    x^2 ≤ 1/4 ∨ ((x+r*y)/2)^2 ≤ 1/4 ∨ ((-x+r*y)/2)^2 ≤ 1/4 := by
  by_contra! ht
  have h1 : (r*y)^2 = 3*y^2 := by rw [mul_pow, hr]
  have h2 : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
  have h3 : (r*y)^2 ≤ (2-|x|)^2 := by
    nlinarith [sq_abs x, sq_nonneg (2*|x|-1)]
  have h4 : |r*y| ≤ 2-|x| := by
    have hx : |x| ≤ 1 := by nlinarith [sq_abs x]
    nlinarith [sq_abs (r*y), abs_nonneg (r*y)]
  have hxlo : 1/2 < |x| := by nlinarith [sq_abs x, abs_nonneg x]
  have hxhi : |x| ≤ 1 := by nlinarith [sq_abs x]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 (r*y) with hy|hy
  all_goals
    first | rw [abs_of_nonneg hx] at h4 hxlo hxhi | rw [abs_of_nonpos hx] at h4 hxlo hxhi
    first | rw [abs_of_nonneg hy] at h4 | rw [abs_of_nonpos hy] at h4
    first
    | have hm : |x+r*y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (x+r*y), abs_nonneg (x+r*y)]
    | have hm : |-x+r*y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [sq_abs (-x+r*y), abs_nonneg (-x+r*y)]

theorem detuned {t c d : ℝ} (_hd : 0 < d)
    (h : 2*t/3 ≤ 3*c+t/2+1/d) : t ≤ 18*c+6/d := by
  rw [show (6:ℝ)/d=6*(1/d) by ring]
  linarith

theorem tooFast {v : ℝ} (hv : 4 < v^2) : 1/(1+v^2/8) < (2:ℝ)/3 := by
  rw [div_lt_iff₀ (by positivity : 0 < 1+v^2/8)]
  linarith

theorem phase (x : ℝ) : 2/3 ≤ 8/9*((1+x)/2) ↔ 1/2 ≤ x := by
  constructor <;> intro h <;> linarith

theorem slow {v : ℝ} (hp : 0 < v) (hv : v ≤ 1/4) :
    (2:ℝ)/9 < Real.pi/(54*v) := by
  rw [lt_div_iff₀ (by positivity : 0 < 54*v)]
  linarith [Real.pi_gt_three]

theorem growth (b : ℝ) : 1 < b*(1/4)*(1/3) ↔ 12 < b := by
  constructor <;> intro h <;> linarith

end RayReserve
