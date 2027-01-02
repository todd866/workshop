import Mathlib

namespace RayShield

theorem mix_budget (x y : ℝ) : (x+y)^2/2 + (x-y)^2/2 = x^2+y^2 := by ring

theorem gate (x : ℝ) (hx : -1 ≤ x) :
    1/2 < (1+x)^2/2 ↔ 0 < x := by
  constructor <;> intro h <;> nlinarith

theorem residual (m r : ℝ) (hm : 0 < m) :
    ((m-2*r)/m)^2 + 4*r*(m-r)/m^2 = 1 := by
  field_simp
  ring

theorem best (a b t : ℝ) (h : b ≤ a) (ht : t ≤ 1) :
    t*a+(1-t)*b ≤ a := by nlinarith

theorem odd_gain (p l u : ℝ) (h : (1-p)*u = p*l) :
    u*(1-p)^2 - l*p^2 = l*p*(1-2*p) := by
  linear_combination (1-p)*h

theorem shrink (p x : ℝ) (hp : p < 1/2) (hx : 0 < x) :
    x*(4*p*(1-p)) < x := by
  have h : 4*p*(1-p) < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1-2*p by linarith)]
  nlinarith

def pay (q e c m : ℚ) := 1-q-(1-2*q)*e-c*m

theorem price (q e c m : ℚ) (hc : 0 < c) :
    pay q e c (m+1) < pay q e c m := by unfold pay; linarith

theorem step (q e c m g : ℚ) :
    pay q e c m < pay q (e-g) c (m+2) ↔ 2*c < (1-2*q)*g := by
  unfold pay
  constructor <;> intro h <;> linarith

theorem seven :
    pay 0 (53/512) (1/64) 5 < pay 0 (289/4096) (1/64) 7 ∧
    pay 0 (6413/131072) (1/64) 9 < pay 0 (289/4096) (1/64) 7 := by
  norm_num [pay]

theorem pooling (q : ℚ) :
    pay q (1/4) (1/64) 1 < pay q (1/4-39/512) (1/64) (5/2) ↔ q < 9/26 := by
  unfold pay
  constructor <;> intro h <;> linarith

theorem surplus :
    pay (1/3) (1/4-39/512) (1/64) (5/2) -
      pay (1/3) (1/4) (1/64) 1 = 1/512 := by
  norm_num [pay]

end RayShield
