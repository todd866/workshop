import Mathlib
namespace ClockBeat

abbrev V := ℝ × ℝ × ℝ
def plus : V := (0,1,1)
def minus : V := (0,1,-1)
noncomputable def act (l a b x y : ℝ) (v : V) : V :=
  (l*v.1+x*v.2.1+y*v.2.2, x*v.1+a*v.2.1, y*v.1+b*v.2.2)
noncomputable def dot (v w : V) : ℝ := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2

theorem equalMean (l a b x y : ℝ) :
    dot plus (act l a b x y plus) = a+b ∧
    dot minus (act l a b x y minus) = a+b := by
  simp [dot, act, plus, minus]

theorem second (l a b x y : ℝ) :
    dot plus (act l a b x y (act l a b x y plus)) -
    dot minus (act l a b x y (act l a b x y minus)) = 4*x*y := by
  simp [dot,act,plus,minus]
  ring

theorem dark (l a x : ℝ) : act l a a x x minus = (0,a,-a) := by
  simp [act,minus]

theorem bright (l a x : ℝ) (hx : x ≠ 0) (v : V)
    (h : act l a a x x v = (a*v.1,a*v.2.1,a*v.2.2)) :
    dot plus v = 0 := by
  simp [act] at h
  have hz : v.1 = 0 := by
    exact h.2.resolve_left hx
  simp [dot, plus]
  apply (mul_eq_zero.mp (show x*(v.2.1+v.2.2) = 0 by
    rw [hz] at h
    linarith [h.1])).resolve_left hx

theorem variance (a b x y r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (a-b)^2/4+(x^2+y^2)/2-r*x*y =
    (a-b)^2/4+(1-r)*(x^2+y^2)/2+r*(x-y)^2/2 ∧
    0 ≤ (a-b)^2/4+(x^2+y^2)/2-r*x*y := by
  have e : (a-b)^2/4+(x^2+y^2)/2-r*x*y =
    (a-b)^2/4+(1-r)*(x^2+y^2)/2+r*(x-y)^2/2 := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have := sub_nonneg.mpr hu
  positivity
end ClockBeat
