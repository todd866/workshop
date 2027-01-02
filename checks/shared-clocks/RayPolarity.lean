import Mathlib

namespace RayPolarity

theorem shared (x y u v : ℝ) (h : x^2+y^2 = 1) (g : u^2+v^2 = 1) :
    ((x+u)^2+(y+v)^2)/2 = 1+x*u+y*v := by
  linear_combination h/2 + g/2

theorem start {r x y : ℝ} (hx : |x-r| ≤ 1/25000) (hy : |y-r| ≤ 1/25000)
    (hr : 9 ≤ 724*r+2) :
    ((x-r)^2+(y-r)^2)/2 < (724*r+2)/5000000000 := by
  nlinarith [sq_abs (x-r), sq_abs (y-r), abs_nonneg (x-r), abs_nonneg (y-r)]

theorem quiet {p c : ℝ} (hp : p < 1/5) (hc : c ≤ -7/10) :
    p+(1+c) < 1/2 := by linarith

theorem envelope {x y r : ℝ} (h : (x-r)^2+(y-r)^2 ≤ 44/1000000000) :
    |x-y| < 3/10000 := by
  nlinarith [sq_abs (x-y), sq_nonneg (x+y-2*r)]

theorem slow {x y a b p : ℝ} (h : |x-y| < 3/10000)
    (ha : 8 ≤ a) (hb : 8 ≤ b) (hp : 3 ≤ p) :
    2*|x-y|/(p*a*b) < 1/300000 := by
  have hab : 64 ≤ a*b := by nlinarith
  have hl : 192 ≤ p*a*b := by nlinarith
  rw [div_lt_iff₀ (by linarith : 0 < p*a*b)]
  linarith

theorem centre {x y : ℝ} (hx : |x| ≤ 6/2700) (hy : |x-y| ≤ 3210/300000) :
    |y| < 1/60 := by
  have h := abs_sub_le y x 0
  rw [abs_sub_comm y x, sub_zero, sub_zero] at h
  linarith

theorem starve {p q : ℝ} (hp : p ≤ (3/10)^2) (hq : q ≤ (3/10)^2) :
    6*(2/9)+3*(p+q) < 3*(2/3) := by linarith

theorem invade {p c a : ℝ} (hp : 1/4 ≤ p) (ha : 0 ≤ a) (hc : 4*c < a) :
    0 < a*p-c := by nlinarith

theorem majority {x y a p : ℝ} (h : y < x) (ha : a < 1) (hp : 0 < p) :
    (a+(1-a)*y)*p < (a+(1-a)*x)*p := by
  exact mul_lt_mul_of_pos_right (by nlinarith) hp

end RayPolarity
