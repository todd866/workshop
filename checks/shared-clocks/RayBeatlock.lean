import Mathlib

namespace RayBeatlock
noncomputable def act (a d : ℝ) := a*d^2/4+d
noncomputable def kin (d : ℝ) := d^2/4

theorem tangent (a d r : ℝ) :
    (a*r+2)*(kin d-kin r)-r*(act a d-act a r) = (d-r)^2/2 := by
  unfold kin act
  ring

theorem gap {a x y r : ℝ} (h : act a x + act a y = 2*act a r) :
    (a*r+2)*(kin x+kin y-2*kin r) = ((x-r)^2+(y-r)^2)/2 := by
  linear_combination tangent a x r + tangent a y r + r*h

theorem energy (u v force : ℝ) :
    u*force+v*(-force)-force*(u-v) = 0 := by ring

theorem distance {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p+q+(1+c)/100000000 < 1/200000000) : c < -1/2 := by linarith

theorem rateBand {d r z : ℝ} (hr : 99/10000 ≤ r) (hr' : r ≤ 101/10000)
    (hz : z ≤ 10) (hd : (d-r)^2 ≤ z/100000000) :
    9/1000 < d ∧ d < 11/1000 := by
  constructor <;> nlinarith [sq_nonneg (d-r+1/2000), sq_nonneg (d-r-1/2000)]

theorem window {a d : ℝ} (ha : 724 ≤ a) (hd : 9/1000 < d) :
    1/(a*d+2) < 1/8 := by
  have h : 8 < a*d+2 := by nlinarith
  rw [div_lt_div_iff₀ (by linarith : 0 < a*d+2) (by norm_num : (0:ℝ)<8)]
  linarith

theorem period {a d : ℝ} (ha : 724 ≤ a) (hd : 0 < d) (hd' : d ≤ 11/1000) :
    2700 < Real.pi*(a+2/d) := by
  have h : 180 < 2/d := by rw [lt_div_iff₀ hd]; linarith
  nlinarith [Real.pi_gt_three]

theorem safe {x y : ℝ} (hx : |x| ≤ 1/8+35/2700) (hy : |y| ≤ 1/8+35/2700) :
    |x-y| < 1/3 := by linarith [abs_sub_le x 0 y, show |x-0| = |x| by simp, show |0-y| = |y| by simp]

theorem settle {x : ℝ} (hx : x ≤ 1/500) :
    11/2000+2*x < 1/64 := by linarith

theorem initial {x y r z : ℝ} (hx : |x-r| ≤ 1/5000) (hy : |y-r| ≤ 1/5000)
    (hz : 9 ≤ z) :
    ((x-r)^2+(y-r)^2)/2 < z/200000000 := by
  nlinarith [sq_abs (x-r), sq_abs (y-r), abs_nonneg (x-r), abs_nonneg (y-r)]

end RayBeatlock
