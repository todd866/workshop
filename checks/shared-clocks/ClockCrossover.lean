import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace ClockCrossover

-- k=1.  D=U^4-U^3-A U^2.
theorem elasticity (u a d : ℝ) (hu : 1 ≤ u) (ha : 0 ≤ a)
    (eq : d = u^4-u^3-a*u^2) :
    4*d < u*(4*u^3-3*u^2-2*a*u) := by
  have hp : 0 < u := by linarith
  have h3 : 0 < u^3 := pow_pos hp _
  nlinarith [mul_nonneg ha (sq_nonneg u)]

-- Equal increments in A(U), with h denoting the first increment.
theorem divided (x y z d h : ℝ)
    (left : h*x^2*y^2 = (y-x)*((x+y-1)*x^2*y^2+d*(x+y)))
    (right : h*y^2*z^2 = (z-y)*((y+z-1)*y^2*z^2+d*(y+z))) :
    h*(z-2*y+x)*(x*y*z)^2 =
      (y-x)*(z-y)*(z-x)*(d*(x*y+x*z+y*z)-(x*y*z)^2) := by
  calc
    _ = (z-y)*z^2*(h*x^2*y^2) - (y-x)*x^2*(h*y^2*z^2) := by ring
    _ = _ := by rw [left,right]; ring

theorem positiveFactor (x y z : ℝ) (p : x < y) (q : y < z) :
    0 < (y-x)*(z-y)*(z-x) :=
  mul_pos (mul_pos (sub_pos.mpr p) (sub_pos.mpr q)) (sub_pos.mpr (lt_trans p q))

theorem stable (u a wave kinetic : ℝ) (hu : 1 ≤ u) (ha : 8*a < 1)
    (hw : 0 ≤ wave) (ht : 0 ≤ kinetic) : 0 < u - 8*a + wave + kinetic := by
  linarith

theorem determinant (s t p b : ℝ) (h : b = 2*(3-p)*(t-s)) :
    (2+2*p)*(t+s)+b = 8*t-4*(1-p)*s := by rw [h]; ring

theorem cancel (u r d : ℝ)
    (h : (u-1)*((1+r)+(1+2*r)+(1+r)*(1+2*r)) = u*(1+r)^2*(1+2*r)^2)
    (e : d=u^3*(u-1)) :
    d*(u*(u*(1+r))+u*(u*(1+2*r))+u*(1+r)*(u*(1+2*r))) =
      (u*(u*(1+r))*(u*(1+2*r)))^2 := by
  rw [e]
  calc
    _ = u^5*((u-1)*((1+r)+(1+2*r)+(1+r)*(1+2*r))) := by ring
    _ = _ := by rw [h]; ring

end ClockCrossover

namespace ClockCrossover

-- Common positive denominator suppressed.
theorem signTest (h x y z r : ℝ) (ph : 0 < h) (p : x < y) (q : y < z)
    (id : h*(z-2*y+x) = (y-x)*(z-y)*(z-x)*(r-1)) :
    (0 < (z-y)-(y-x) ↔ 1 < r) := by
  have f := positiveFactor x y z p q
  constructor
  · intro g
    by_contra! bad
    have l := mul_nonpos_of_nonneg_of_nonpos f.le (sub_nonpos.mpr bad)
    have a : 0 < z-2*y+x := by linarith
    linarith [mul_pos ph a]
  · intro g
    have l := mul_pos f (sub_pos.mpr g)
    by_contra! bad
    have a : z-2*y+x ≤ 0 := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos ph.le a]

theorem ratio (x y z : ℝ) (p : x < y) :
    (1 < (z-y)/(y-x) ↔ 0 < (z-y)-(y-x)) := by
  rw [lt_div_iff₀ (sub_pos.mpr p), one_mul, sub_pos]

end ClockCrossover
