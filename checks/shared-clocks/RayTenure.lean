import Mathlib

namespace RayTenure

theorem crossing (u v x y : ℝ) (h : u+v ≠ 0) :
    (x+u/(u+v)) + (y+v/(u+v)) = x+y+1 := by
  field_simp
  ring

theorem two_cuts (x y z : ℝ) (h : z-x < 1/2)
    (hy : x < y) (hz : y+1/2 ≤ z) : False := by linarith

theorem span (e n : ℝ) (he : |e| ≤ 1/100) (hn : 0 ≤ n) (hn' : n ≤ 49) :
    n*|e| < 1/2 := by nlinarith

theorem alternate (d A : ℝ) (ha : (1-d^2)*A = -5+7*d) :
    -5+d*(7+d*A)=A := by linarith

theorem doubleWeak (d A : ℝ) (ha : (1-d^2)*A = -5+7*d) :
    (1-d^2)*(-5+d*A)=12*d^2-5*d-5 := by
  linear_combination d*ha

theorem wait_cost (d A : ℝ)
    (ha : (1-d^2)*A = -5+7*d) :
    (1+d)*(A-(-5+d*A))=12*d := by linarith

theorem delayed (d A B z : ℝ) (hd : 0 ≤ d) (hz : z ≤ 1)
    (he : (1+d)*(A-B)=12*d) : B ≤ A+z*(B-A) := by
  have hp : 0 ≤ A-B := by
    by_contra! hn
    nlinarith
  nlinarith

theorem tail (d x y : ℝ) (hd : 0 ≤ d) (lo : -5 ≤ x) (hi : y ≤ 7) :
    -(12*d) ≤ d*x-d*y := by nlinarith

theorem patient : (0:ℝ) <
    (12*(9/10)^2-5*(9/10)-5)/(1-(9/10)^2) - 12*(9/10)^50/(1-9/10) := by
  norm_num

theorem impatient : (12*(17/20:ℝ)^2-5*(17/20)-5)/(1-(17/20)^2) +
    12*(17/20)^50/(1-17/20) < 0 := by norm_num

theorem fraction (r : ℝ) : 0 < -5*(1-r)+7*r ↔ 5/12 < r := by
  constructor <;> intro h <;> linarith

theorem sync (d : ℝ) (hl : 0 ≤ d) (hu : d < 1) :
    0 < (-5+7*d)/(1-d^2) ↔ 5/7 < d := by
  have hp : 0 < 1-d^2 := by nlinarith
  rw [lt_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem optimum_tail (l r e : ℝ) (h : l ≤ r) (he : |e| ≤ l) :
    0 ≤ r+e := by linarith [(abs_le.mp he).1]

theorem first_exit (now later factor : ℝ) (hp : 0 < factor) (h : 0 < later) :
    now-factor*later < now := by linarith [mul_pos hp h]

end RayTenure
