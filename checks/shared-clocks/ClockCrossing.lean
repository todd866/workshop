import Mathlib

namespace ClockCrossing
open Real

theorem cancellation (N v γ d : ℝ) (hN : 0 < N) (hv : 0 < v) :
    N / γ * (d / (N*v)) = d / (γ*v) := by
  by_cases h : γ = 0
  · simp [h]
  field_simp

theorem delay (L γ T j : ℝ) (h : 0 < γ) :
    L/γ - (L - j*(γ*T))/γ = j*T := by
  field_simp
  ring

noncomputable def hit (a b : ℝ) :=
  (3 + 2 * (cos a + cos b + cos (b-a))) / 9

theorem stability (a b u v : ℝ) :
    |hit (a+u) (b+v) - hit a b| ≤ 2/9 * (|u| + |v| + |v-u|) := by
  have bound (x y : ℝ) : |cos (x+y) - cos x| ≤ |y| := by
    simpa using Real.abs_cos_sub_cos_le (x+y) x
  have h := abs_le.mp (bound a u)
  have k := abs_le.mp (bound b v)
  have l := abs_le.mp (bound (b-a) (v-u))
  unfold hit
  rw [show b+v-(a+u)=b-a+(v-u) by ring]
  apply abs_le.mpr
  constructor <;> linarith

theorem margin (p q : ℝ) (hp : 9979/10000 - 1/15 ≤ p)
    (hq : q ≤ 1/2 + 1/15) : 364/1000 < p-q := by linarith

end ClockCrossing
