import Mathlib

namespace ClockUncut

theorem root_tail (x L : ℝ) (hx : 0 ≤ x) (hL : 0 < L) (h : L ≤ x) :
    (Real.sqrt x)^2 ≤ x^2/L := by
  rw [Real.sq_sqrt hx]
  exact (le_div_iff₀ hL).2 (by nlinarith)

theorem energy_tail (mass B E : ℝ) (hb : 0 < B) (h : B * mass ≤ E) :
    mass ≤ E/B := by
  exact (le_div_iff₀ hb).2 (by linarith)

theorem reference (a b e m : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (h : a ≤ e + 2 * Real.sqrt m) (ht : m ≤ b^2) :
    a ≤ e+2*b := by
  have hp := Real.sq_sqrt hm
  nlinarith

-- z_low = x+i*y and z_high = u+i*v
theorem quadrature (x y u v : ℝ)
    (hx : 1-1.49/100000 ≤ x) (hy : |y| ≤ 1.49/100000)
    (hu : |u| ≤ 1) (hv : v ≤ -1.816/100000) :
    0.00000325 ≤ y*u-x*v := by
  have h : |y*u| ≤ 1.49/100000 := by
    rw [abs_mul]
    nlinarith [abs_nonneg y]
  have hx' : 0 ≤ x := by linarith
  nlinarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hv hx']

theorem binary (s : ℝ) (hs : 0.00000325 ≤ s) :
    0.000001625 ≤ (1+s)/2 - 1/2 := by linarith

end ClockUncut
#print axioms ClockUncut.root_tail
#print axioms ClockUncut.energy_tail
#print axioms ClockUncut.reference
#print axioms ClockUncut.quadrature
#print axioms ClockUncut.binary
