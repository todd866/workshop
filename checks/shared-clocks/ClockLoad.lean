import Mathlib

namespace ClockLoad

theorem gram (s v x y : ℝ) :
    (-s*v+x*y)^2-(-s^2+x^2)*(-v^2+y^2) = (s*y-v*x)^2 := by ring

theorem modes (s v f : ℝ) :
    (1-f*v^2)*s+f*s*v*v = s ∧
    f*s*v*s+(1-f*s^2)*v = v ∧
    (1-f*v^2)*v-f*s*v*s = (1-f*(s^2+v^2))*v ∧
    f*s*v*v-(1-f*s^2)*s = -(1-f*(s^2+v^2))*s := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem load (s v d : ℝ) (hs : 0 < s) :
    1-(d/s^2)*(s^2+v^2) < 0 ↔ (1-d)*s^2 < d*v^2 := by
  rw [sub_neg, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hs)]
  constructor <;> intro h <;> linarith

theorem scaled (s v a : ℝ) (hs : 0 < s) (ha : 0 < a) :
    (v/a^3)/(s/a^3) = v/s := by field_simp

theorem radial (x y m h : ℝ) :
    2*x*(m*y+3*h*x)+2*y*(-m*x) = 6*h*x^2 ∧
    y*(m*y+3*h*x)-x*(-m*x) = m*(x^2+y^2)+3*h*x*y := by
  constructor <;> ring

theorem angle (x y m h : ℝ) (hh : 0 ≤ h) (hm : 3*h ≤ m) :
    (m/2)*(x^2+y^2) ≤ m*(x^2+y^2)+3*h*x*y ∧
    m*(x^2+y^2)+3*h*x*y ≤ (3*m/2)*(x^2+y^2) := by
  constructor
  · nlinarith [mul_nonneg hh (sq_nonneg (x+y)),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ x^2+y^2 by positivity)]
  · nlinarith [mul_nonneg hh (sq_nonneg (x-y)),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ x^2+y^2 by positivity)]

theorem repair (s v d e : ℝ) (hs : 0 < s) (hd : 0 < d) (he : 0 ≤ e) :
    1-d ≤ 1-d/(e+s^2+v^2)*(s^2+v^2) ∧
    1-d/(e+s^2+v^2)*(s^2+v^2) < 1 := by
  have h : 0 < e+s^2+v^2 := by positivity
  constructor
  · rw [sub_le_sub_iff_left, div_mul_eq_mul_div, div_le_iff₀ h]
    nlinarith
  · exact sub_lt_self _ (by positivity)

theorem exampleBound (s y : ℝ) (hs : 0 < s) (hy : 4*s^2 ≤ y^2) :
    1-(1/2:ℝ)/s^2*(s^2+y^2) ≤ -3/2 := by
  rw [sub_le_comm, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs)]
  linarith

end ClockLoad
#print axioms ClockLoad.gram
#print axioms ClockLoad.modes
#print axioms ClockLoad.load
#print axioms ClockLoad.scaled
#print axioms ClockLoad.radial
#print axioms ClockLoad.angle
#print axioms ClockLoad.repair
#print axioms ClockLoad.exampleBound
