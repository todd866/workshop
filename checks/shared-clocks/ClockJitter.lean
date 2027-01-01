import Mathlib
namespace ClockJitter

theorem derivative_gap (f g : ℝ) (hg : 1 ≤ g) (hf : g ≤ f) :
    (f - 1/f) - (g - 1/g) ≤ 2*(f-g) := by
  have hp : 0 < g*f := by nlinarith
  have h : (1/g - 1/f) * (g*f) = f-g := by
    have h1 : g ≠ 0 := by linarith
    have h2 : f ≠ 0 := by linarith
    field_simp
  have h3 : 1/g - 1/f ≤ f-g := by
    apply le_of_mul_le_mul_right _ hp
    rw [h]
    exact le_mul_of_one_le_right (by linarith) (by nlinarith)
  linarith

theorem band_weight (j n : ℝ) (hj : 0 ≤ j) (hn : 1 ≤ n) :
    (j+n+2) ≤ 3*(j+n) := by linarith

theorem ladder (k n s : ℝ) (hk : 0 ≤ k) (hn : 1 ≤ n)
    (hs : s ≤ 3*n/2) :
    (k+1)*(k+s) ≤ 2*(k+1)*(k+n) := by
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ k+1 by linarith)]

theorem phase_rate (b c f : ℝ) (hf : 0 < f) :
    (36*c*(b/2))/(2*f) = 9*c*b/f := by
  field_simp
  ring

theorem inverse_error (d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    0 ≤ z-z/(1+d*z) ∧ z-z/(1+d*z) ≤ d*z^2 := by
  have hp : 0 < 1+d*z := by positivity
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    nlinarith [mul_nonneg hd (sq_nonneg z)]
  · rw [sub_le_comm, le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ z^3 by positivity)]

theorem endpoint (w C g M e : ℝ) (hw : 0 < w) (hc : 0 < C)
    (hg : 0 < g) (h : C*g*M ≤ 2 + C*w*e) :
    M/w ≤ 2/(C*w*g)+e/g := by
  field_simp
  nlinarith
end ClockJitter
#print axioms ClockJitter.derivative_gap
#print axioms ClockJitter.band_weight
#print axioms ClockJitter.ladder
#print axioms ClockJitter.phase_rate
#print axioms ClockJitter.inverse_error
#print axioms ClockJitter.endpoint
