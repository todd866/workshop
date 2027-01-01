import Mathlib
namespace ClockGame

noncomputable def score (x : ℝ) := 1 / (1+x^2)

theorem loss (x : ℝ) : 1-score x = x^2/(1+x^2) := by
  unfold score
  field_simp
  ring

theorem strict (x : ℝ) (h : x ≠ 0) : score x < 1 := by
  unfold score
  have hp := sq_pos_of_ne_zero h
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem edge (x y : ℝ) :
    x*((x-y)/(1+(x-y)^2)^2) + y*((y-x)/(1+(y-x)^2)^2) =
    (x-y)^2/(1+(x-y)^2)^2 := by
  rw [show (y-x)^2=(x-y)^2 by ring]
  field_simp
  ring

theorem coercive (x D : ℝ) (h : x^2 ≤ D^2) :
    (1-score x)/(1+D^2) ≤ x^2/(1+x^2)^2 := by
  rw [loss]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

theorem split (p x : ℝ) :
    1-(p^2+(1-p)^2+2*p*(1-p)*score x)=2*p*(1-p)*(1-score x) := by ring

theorem divide (n c g : ℝ) (hn : 1<n) (hc : g<c) (hw : c<n*g) :
    (1-c)<(1-g) ∧ n*(1-g)<n-c ∧ c/n<g := by
  have h : 0<n := by linarith
  rw [div_lt_iff₀ h]
  constructor
  · linarith
  · constructor <;> nlinarith

end ClockGame
