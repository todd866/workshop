import Mathlib

namespace ClockRecord

theorem mixture (a c : ℝ) : 4*((a+3*c)/4)-a-3*c = 0 := by ring

theorem swap (a b c : ℝ) (first : 4*b-a-3*c = 0) (second : 4*a-b-3*c = 0) :
    a = b ∧ b = c := by constructor <;> linarith

theorem pairLimit (a b c t : ℝ) :
    2*(-4*t/16)*b-2*(-t/16)*a+3*t/8*c = -t/8*(4*b-a-3*c) := by ring

variable {V : Type*} [NormedAddCommGroup V]

theorem edge (x y z : V) (t e : ℝ) (hx : ‖x‖ ≤ 4*t/16+e)
    (hy : ‖y‖ ≤ t/16+e) (hz : 6*t/16-e ≤ ‖z‖) (he : 96*e ≤ t) :
    t/32 ≤ ‖x-y-z‖ := by
  have h := norm_sub_le (x-y) (x-y-z)
  rw [show x-y-(x-y-z) = z by abel] at h
  linarith [norm_sub_le x y]

theorem hidden (full visible scale : ℝ) (hs : 0 ≤ scale)
    (hf : scale ≤ full) (hv : visible ≤ scale/2) (hp : 0 ≤ visible) :
    3*scale^2/4 ≤ full^2-visible^2 := by nlinarith

theorem count {ι : Type*} (s : Finset ι) (v : ι → V) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i ∈ s, c ≤ ‖v i‖) :
    (s.card : ℝ)*c^2 ≤ ∑ i ∈ s, ‖v i‖^2 := by
  calc
    _ = ∑ _i ∈ s, c^2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => by nlinarith [h i hi]

end ClockRecord
