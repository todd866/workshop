import Mathlib

namespace RayEncounter
open Finset

theorem elapsed (a t : ℝ) (ht : t ≠ 0) : a/t*t - ((a-1)/t)*t=1 := by
  field_simp
  ring

theorem distinct (a t s : ℝ) (ht : 0 < t) (hs : 0 < s) (he : s < t) :
    0 < a/t*s - ((a-1)/t)*s ∧ a/t*s - ((a-1)/t)*s < 1 := by
  rw [show a/t*s - ((a-1)/t)*s = s/t by field_simp; ring]
  exact ⟨div_pos hs ht, (div_lt_one ht).mpr he⟩

theorem kick (x y : ℝ) : y+((y-x)-y/4)=7*y/4-x := by ring

theorem interval (e s z : ℝ) (he : 0 ≤ e) (hs : |s| ≤ 1) (hz : |z| ≤ 1) :
    1-e ≤ 1+s*e*z ∧ 1+s*e*z ≤ 1+e := by
  have hh : |s*e*z| ≤ e := by
    rw [abs_mul, abs_mul, abs_of_nonneg he]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hs he) hz (abs_nonneg _)
      (by positivity)).trans (by simp)
  constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]

theorem balance (s e z : ℝ) : ((1+s*e*z)+(1+s*e*(-z)))/2 = 1 := by ring

theorem readback (s e z : ℝ) (hs : s^2=1) :
    s*((1+s*e*z)-1) = e*z := by linear_combination e*z*hs

theorem orthogonal (z : ℂ) (n : ℕ) (h : z^n = 1) (hne : z ≠ 1) :
    ∑ k ∈ range n, z^k = 0 := by
  have hh := geom_sum_mul z n
  rw [h, sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

theorem extract {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (z c : ι → ℂ)
    (j : ι) (hn : ∀ i, z i ^ n = 1) (hz : ∀ i, z i ≠ 0) (inj : Function.Injective z) :
    ∑ k ∈ range n, (∑ i, c i * z i ^ k) / z j ^ k = n * c j := by
  simp_rw [Finset.sum_div, mul_div_assoc, ← div_pow]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · simp [div_self (hz j)]
  · intro i _ hi
    rw [← Finset.mul_sum, orthogonal _ n (by rw [div_pow, hn, hn, one_div, inv_one])
      (fun h => hi (inj ((div_eq_one_iff_eq (hz j)).mp h))), mul_zero]
  · simp

theorem identify {ι : Type} (z : ι → ℂ) (inj : Function.Injective z)
    (s : Finset ι) (c : ι → ℂ)
    (h : ∀ k : ℕ, k < s.card → ∑ i ∈ s, c i * z i ^ k = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at h
    have hh : ∀ k : ℕ, k < s.card → ∑ i ∈ s, (c i * (z i-z j)) * z i ^ k = 0 := by
      intro k hk
      have h1 := h (k+1) (by omega)
      have h0 := h k (by omega)
      rw [sum_insert hj] at h1 h0
      simp_rw [pow_succ] at h1
      calc
        _ = (∑ i ∈ s, c i*(z i^k*z i)) - z j * ∑ i ∈ s, c i*z i^k := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by linear_combination h1 - z j*h0
    have tail : ∀ i ∈ s, c i = 0 := by
      intro i hi
      exact (mul_eq_zero.mp (ih _ hh i hi)).resolve_right
        (sub_ne_zero.mpr (fun e => hj (inj e ▸ hi)))
    have first := h 0 (by omega)
    rw [sum_insert hj, sum_eq_zero (fun i hi => by rw [tail i hi, zero_mul])] at first
    simp at first
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact first
    · exact tail i hi

end RayEncounter
