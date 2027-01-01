import Mathlib

namespace ClockBudget

theorem pair (x q p : ℝ) :
    (p*Real.cos x)^2+(p*Real.sin x)^2 = p^2 ∧
    (p*Real.cos x)*(-q*Real.sin x)+(p*Real.sin x)*(q*Real.cos x) = 0 := by
  constructor
  · linear_combination p^2 * Real.sin_sq_add_cos_sq x
  · ring

theorem charge (v b k p : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    12*v*(p^2/(2*(v+2*k*b))) = 6*p^2/(1+2*k*b/v) := by
  have hw : 0 < v + 2*k*b := by positivity
  have h : 0 < 1+2*k*b/v := by positivity
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) h.ne']
  field_simp
  ring

theorem shifted (c d w : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    c^2-d*w ≤ c^2/(1+d*w/c^2) := by
  rw [le_div_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg (d*w)]

theorem rootMix (x c d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    ((1-d)*x+d*c)^2 ≤ (1-d)*x^2+d*c^2 := by
  have h := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hu)) (sq_nonneg (x-c))
  linarith

theorem slope (d w u x : ℝ) (hd : 0 ≤ d) (hu : d < 1)
    (hw : 0 ≤ w) (hp : 0 ≤ u) (hx : 0 ≤ x) :
    4*w + 2*d*w/(1+x)^2 ≤ ((4+2*d)/(1-d))*(u+(1-d)*w) := by
  have h : 2*d*w/(1+x)^2 ≤ 2*d*w := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ 2*d*w*(2*x+x^2) by positivity]
  apply le_trans (add_le_add_right h (4*w))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hd hp]

theorem closeStates (z : ℝ) : 1-z^2 ≤ 2*(1-z) := by nlinarith [sq_nonneg (1-z)]

theorem hubble (H K : ℝ) (hh : 0 < H) :
    6*H*(1/H^3)*(6*K*H^2) = 36*K := by field_simp; ring

end ClockBudget
#print axioms ClockBudget.pair
#print axioms ClockBudget.charge
#print axioms ClockBudget.shifted
#print axioms ClockBudget.rootMix
#print axioms ClockBudget.slope
#print axioms ClockBudget.closeStates
#print axioms ClockBudget.hubble
