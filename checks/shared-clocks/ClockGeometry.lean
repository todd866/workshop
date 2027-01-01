import Mathlib

/-! The scores here assume a fixed normalization, a unit cost per link and
a supplied preparation law. The integral giving 1/n! is derived in the note. -/
namespace ClockGeometry

open Finset Real
noncomputable section

def diskSuccess (n : ℕ) : ℝ := (1 - 1 / (n.factorial : ℝ)) / (n : ℝ)

theorem three : diskSuccess 3 = 5/18 := by
  norm_num [diskSuccess, Nat.factorial]

theorem unique_disk_winner {n : ℕ} (hp : 0 < n) (hne : n ≠ 3) :
    diskSuccess n < diskSuccess 3 := by
  rw [three]
  by_cases h : n ≤ 3
  · interval_cases n <;> norm_num [diskSuccess, Nat.factorial] at *
  have hl : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hn : 0 < (n:ℝ) := by positivity
  unfold diskSuccess
  apply (div_lt_iff₀ hn).mpr
  linarith [show 0 ≤ 1 / (n.factorial : ℝ) by positivity]

theorem surplus {s : ℝ} (hs : 0 ≤ s) : max 0 (√s - 1) ≤ s/4 := by
  apply max_le (by positivity)
  nlinarith [Real.sq_sqrt hs, sq_nonneg (Real.sqrt s - 2)]

theorem weighted {ι : Type*} (A : Finset ι) (w S : ι → ℝ)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hs : ∀ i ∈ A, 0 ≤ S i) :
    ∑ i ∈ A, w i * max 0 (√(S i) - 1) ≤ (∑ i ∈ A, w i * S i) / 4 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (surplus (hs i hi)) (hw i hi)

theorem tail {n m b R : ℝ} (hm : 0 < m) (hb : 0 < b) (hn : b ≤ n)
    (hr : R ≤ (n/m)/4) :
    R / (n*(n+1)^2) ≤ 1 / (4*m*(b+1)^2) := by
  have hp : 0 < n := lt_of_lt_of_le hb hn
  calc
    _ ≤ ((n/m)/4) / (n*(n+1)^2) :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = 1 / (4*m*(n+1)^2) := by field_simp
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end
end ClockGeometry
#print axioms ClockGeometry.three
#print axioms ClockGeometry.unique_disk_winner
#print axioms ClockGeometry.surplus
#print axioms ClockGeometry.weighted
#print axioms ClockGeometry.tail
