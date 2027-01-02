import Mathlib

noncomputable section
namespace ActionScale

structure Mode where
  x : ℝ
  y : ℝ

def turn (u : Mode) : Mode := ⟨-u.y,u.x⟩
def undo (u : Mode) : Mode := ⟨u.y,-u.x⟩
def dil (s : ℝ) (u : Mode) : Mode := ⟨s*u.x,s*u.y⟩
def J (u : Mode) := (u.x^2 + u.y^2)/2
def plus (u v : Mode) : Mode :=
  ⟨(u.x+v.x)/Real.sqrt 2,(u.y+v.y)/Real.sqrt 2⟩
def minus (u v : Mode) : Mode :=
  ⟨(u.x-v.x)/Real.sqrt 2,(u.y-v.y)/Real.sqrt 2⟩
def gain (u v : Mode) := J (plus u v) / (J u + J v)

theorem rotation (u : Mode) : undo (turn u) = u ∧ J (turn u) = J u := by
  cases u
  simp [turn,undo,J,add_comm]

theorem inverse (u v : Mode) :
    plus (plus u v) (minus u v) = u ∧ minus (plus u v) (minus u v) = v := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  cases u
  cases v
  simp only [plus,minus,Mode.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> rw [h] <;> ring

theorem sumRule (u v : Mode) :
    J (plus u v) + J (minus u v) = J u + J v := by
  simp only [J,plus,minus,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem full (u v : Mode) (hp : 0 < J u + J v) :
    gain u v = 1 ↔ u = v := by
  rw [gain, div_eq_iff hp.ne',one_mul]
  constructor
  · intro h
    have z : J (minus u v) = 0 := by linarith [sumRule u v]
    simp only [J,minus,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at z
    have a : u.x = v.x := by nlinarith [sq_nonneg (u.y-v.y)]
    have b : u.y = v.y := by nlinarith [sq_nonneg (u.x-v.x)]
    cases u; cases v; congr
  · rintro rfl
    simpa [J, minus] using sumRule u u

theorem scaleAction (s : ℝ) (u : Mode) : J (dil s u) = s^2 * J u := by
  unfold J dil
  ring

theorem invariant (s : ℝ) (hs : s ≠ 0) (u v : Mode) :
    gain (dil s u) (dil s v) = gain u v := by
  have e : plus (dil s u) (dil s v) = dil s (plus u v) := by
    simp only [plus,dil,Mode.mk.injEq]
    constructor <;> ring
  rw [gain,e,scaleAction,scaleAction,scaleAction,← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 hs)]
  rfl

theorem groupScore {ι : Type} (pairs : Finset ι) (u v : ι → Mode)
    (s : ℝ) (hs : s ≠ 0) :
    (∑ i ∈ pairs, gain (dil s (u i)) (dil s (v i))) =
    ∑ i ∈ pairs, gain (u i) (v i) := by
  simp_rw [invariant s hs]

theorem selection (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! he
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ x*y by positivity)]
  · intro h
    linarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

/-- Pathwise statement for a common random tape and equivariant updates. -/
theorem trajectory {S : Type} (step : ℕ → S → S) (scale : S → S)
    (comm : ∀ t x, step t (scale x) = scale (step t x))
    (x y : ℕ → S) (init : y 0 = scale (x 0))
    (hx : ∀ t, x (t+1) = step t (x t)) (hy : ∀ t, y (t+1) = step t (y t))
    (t : ℕ) : y t = scale (x t) := by
  induction t with
  | zero => exact init
  | succ t ih => rw [hy,ih,comm,hx]

open Filter Topology

theorem noCommonLimit (x y : ℕ → ℝ) (a c : ℝ) (hc : c ≠ 1)
    (e : ∀ t, y t = c * x t)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a)) : a = 0 := by
  have hm : Tendsto y atTop (𝓝 (c*a)) := by
    rw [show y = fun t => c*x t from funext e]
    exact hx.const_mul c
  have h := tendsto_nhds_unique hm hy
  exact (mul_eq_zero.mp (show (c-1)*a = 0 by linarith)).resolve_left (sub_ne_zero.mpr hc)

end ActionScale
