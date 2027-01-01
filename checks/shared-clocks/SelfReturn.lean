import Mathlib
namespace SelfReturn

theorem moment (kin grad pairing work : ℝ)
    (hp : pairing = grad-kin) (hw : work = -(kin+grad)/2) :
    -pairing-work=(3*kin-grad)/2 := by linarith

theorem duration (k v τ : ℝ) (hk : 0 < k) (hv : 0 < v) (ht : 0 < τ)
    (h : τ^2=3*k/v) :
    0 < 3*k/(τ/2)-v*(τ/2) ∧ 3*k/(2*τ)-v*(2*τ) < 0 := by
  have hh := (eq_div_iff hv.ne').mp h
  constructor
  · rw [sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [sub_neg, div_lt_iff₀ (by positivity)]
    nlinarith

theorem trim (m r : ℝ) (h : 0 < -m/r) :
    m+(Real.sqrt (-m/r))^2*r=0 := by
  have hr : r ≠ 0 := by intro he; simp [he] at h
  rw [Real.sq_sqrt h.le, div_mul_cancel₀ _ hr]
  ring

theorem tune_signed (e θ : ℝ) (ht : 0 < θ) (h : 0 ≤ 1+θ*4*e) :
    let s := 2*θ/(1+Real.sqrt (1+θ*4*e))
    0 < s ∧ s + e*s^2 = θ := by
  dsimp
  constructor
  · positivity
  · have hden : 0 < 1+Real.sqrt (1+θ*4*e) := by positivity
    have he := Real.sq_sqrt h
    field_simp
    nlinarith
end SelfReturn
