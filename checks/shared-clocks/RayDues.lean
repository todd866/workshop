import Mathlib

namespace RayDues

theorem baseline (x y z : ℝ) :
    (1+x)+(1+y)+(1+z)+(1-x)+(1-y)+(1-z) = 6 := by ring

theorem beat {a b t w : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (ht : 64 ≤ t) (hw : 3 ≤ |w|) :
    |(a-b)/(w*t)| ≤ 1/96 := by
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < t),
    div_le_iff₀ (by nlinarith : 0 < |w| * t)]
  nlinarith [abs_sub a b]

theorem recharges {x y z : ℝ} (hx : 1/2 ≤ x)
    (hy : |y| ≤ 1/96) (hz : |z| ≤ 1/96) :
    1/16 < (3+x+y+z)/2-3/2-1/8 := by
  linarith [(abs_le.mp hy).1,(abs_le.mp hz).1]

theorem misses {x y z : ℝ} (hx : |x| ≤ 1/96)
    (hy : |y| ≤ 1/96) (hz : |z| ≤ 1/96) :
    (3+x+y+z)/2-3/2 < 1/16 := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).2,(abs_le.mp hz).2]

theorem buffer {b r t : ℝ} (hb : 104 ≤ b) (hr : 0 ≤ r) (ht : t ≤ 64) :
    0 ≤ b+r-t*(3/2+1/8) := by linarith

theorem conflict (x g c : ℝ) :
    x^2*(g-c)+x*(1-x)*(-c) = x*(x*g-c) := by ring

theorem splitting (x g c : ℝ) :
    x^2*(1-x)*(g-c)+2*x*(1-x)*(1/2-x)*(-c/2) -
    2*x*(1-x)*c/4 = x*(1-x)*(x*g-c) := by ring

theorem threshold {x g c : ℝ} (hx : 0 < x) (hu : x < 1) (hg : 0 < g) :
    0 < x*(1-x)*(x*g-c) ↔ c/g < x := by
  rw [div_lt_iff₀ hg, mul_pos_iff_of_pos_left (mul_pos hx (sub_pos.mpr hu)), sub_pos]

theorem sharing {x r : ℝ} (hx : 0 < x) (hu : x < 1) :
    0 < x*(1-x)*(x*(r/2)-1/8) ↔ 1/4 < x*r := by
  rw [mul_pos_iff_of_pos_left (mul_pos hx (sub_pos.mpr hu))]
  constructor <;> intro h <;> nlinarith

end RayDues
