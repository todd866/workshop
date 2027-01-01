import Mathlib

/-! Principal-symbol checks for the clock and rods model of CLOCK_CONE.md.
Real components of probe doublets are treated separately. -/
namespace ClockCone
open Finset
noncomputable section

theorem undisturbed {x : ℝ → ℝ} {a dx : ℝ}
    (h : HasDerivAt x dx a) (zero : x a = 0) (γ : ℝ) :
    HasDerivAt (fun t => γ/2 * (x t)^2) 0 a := by
  simpa [zero] using (h.pow 2).const_mul (γ/2)

/-- Null symbol of one probe component, with the clock amplitude t and
rod amplitude r. Here v has the sign of its copy included. -/
def probe (a h t r v u c z : ℝ) :=
  ((t+v*r)*u+(a+v*h)*z)^2-c^2*(t*u-a*z)^2

theorem eliminate (a h t r v u c z : ℝ) :
    let A := a+v*h
    let δ := A^2-c^2*a^2
    δ*probe a h t r v u c z =
      (δ*z + (A*(t+v*r)+c^2*a*t)*u)^2 -
      c^2*u^2*(2*a*t+v*(a*r+h*t))^2 := by
  dsimp [probe]
  ring

theorem negative {a h v u c : ℝ}
    (ha : a ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0) (hc : c ≠ 0) (hd : a+v*h ≠ 0) :
    probe a h 0 1 v u c (-v*u/(a+v*h)) < 0 := by
  unfold probe
  rw [show (0+v*1)*u+(a+v*h)*(-v*u/(a+v*h)) = 0 by field_simp; ring]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_sub, neg_sq]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero (by exact mul_ne_zero ha (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv) hu) hd))))

theorem weighted (a b x y : ℝ) {D E : ℝ} (hd : 0 < D) (he : 0 < E) :
    (a*x+b*y)^2 ≤ (a^2/D + b^2/E)*(D*x^2+E*y^2) := by
  apply le_of_mul_le_mul_left _ (mul_pos hd he)
  field_simp
  nlinarith [sq_nonneg (a*E*y-b*D*x)]

theorem null_floor (a h t r v u c z : ℝ) {F γ : ℝ} (hf : 0 < F) (hg : 0 < γ)
    (ha : a ≠ 0) (gap : 0 < (a+v*h)^2-c^2*a^2) :
    -(c^2*u^2 / ((a+v*h)^2-c^2*a^2)) * (1/(2*F)+v^2/γ) *
        (8*F*a^2*t^2+γ*(a*r+h*t)^2) ≤ probe a h t r v u c z := by
  have w := weighted (2*a) v t (a*r+h*t)
    (by positivity : 0 < 8*F*a^2) hg
  rw [show (2*a)^2 / (8*F*a^2) = 1/(2*F) by field_simp; ring] at w
  have pos := mul_le_mul_of_nonneg_left w (mul_nonneg (sq_nonneg c) (sq_nonneg u))
  have e := eliminate a h t r v u c z
  dsimp only at e
  rw [← neg_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_iff₀ gap]
  linarith [sq_nonneg (((a+v*h)^2-c^2*a^2)*z +
    ((a+v*h)*(t+v*r)+c^2*a*t)*u)]

theorem spatial_cap {s d z : ℝ} (hs : 0 < s) :
    2*d*z-s*z^2 ≤ d^2/s := by
  apply (le_div_iff₀ hs).mpr
  nlinarith [sq_nonneg (d-s*z)]

theorem assembled {ι : Type*} (I : Finset ι) (term bound : ι → ℝ) {E : ℝ}
    (he : 0 < E) (ht : ∀ i ∈ I, -bound i*E ≤ term i)
    (hb : ∑ i ∈ I, bound i < 1) : 0 < E + ∑ i ∈ I, term i := by
  have h := Finset.sum_le_sum ht
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h
  linarith [mul_lt_mul_of_pos_right hb he]

theorem outside {A B C x : ℝ} (hc : 0 < C)
    (hp : 0 < A+B-C) (hm : 0 < A-B-C) (hx : 1 ≤ |x|) :
    0 < A*x^2+B*x-C := by
  have ha : 0 < A := by linarith
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    have e : 0 < A*x+C := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) e.le, mul_nonneg h hp.le]
  · rw [abs_of_nonpos h] at hx
    have e : 0 < A*(-x)+C := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) e.le, mul_nonneg (neg_nonneg.mpr h) hm.le]

end
end ClockCone
#print axioms ClockCone.undisturbed
#print axioms ClockCone.eliminate
#print axioms ClockCone.negative
#print axioms ClockCone.weighted
#print axioms ClockCone.null_floor
#print axioms ClockCone.spatial_cap
#print axioms ClockCone.assembled
#print axioms ClockCone.outside
