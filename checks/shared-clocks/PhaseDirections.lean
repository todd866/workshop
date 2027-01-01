import Mathlib

/-! Independent phase relationships need not span independent translations.
We consider infinitesimal translations to avoid phase wraparound. -/
namespace PhaseDirections
open Finset
noncomputable section

variable {I V : Type*} [Fintype I]
def response (k : I → V → ℝ) (w : I → ℝ) (v : V) : ℝ :=
  ∑ i, (w i * k i v)^2

theorem blind_iff (k : I → V → ℝ) (w : I → ℝ) (v : V) :
    response k w v = 0 ↔ ∀ i, w i = 0 ∨ k i v = 0 := by
  unfold response
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp

abbrev Space := Fin 3 → ℝ
def axes (i : Fin 3) (v : Space) : ℝ := v i
def parallel (i : Fin 3) (v : Space) : ℝ := ((i.val:ℝ) + 1) * v 0

theorem axes_test (w : Fin 3 → ℝ) (hw : ∀ i, w i ≠ 0) (v : Space) :
    response axes w v = 0 ↔ v = 0 := by
  rw [blind_iff, funext_iff]
  simp [hw, axes]

theorem parallel_test (w : Fin 3 → ℝ) (hw : ∀ i, w i ≠ 0) (v : Space) :
    response parallel w v = 0 ↔ v 0 = 0 := by
  rw [blind_iff]
  constructor
  · intro h
    have h₀ := (h 0).resolve_left (hw 0)
    simpa [parallel] using h₀
  · exact fun h i => Or.inr (by simp [parallel, h])

theorem fixed_strength (v : Space) :
    response axes (fun _ => 1) v = ∑ i, (v i)^2 ∧
    response parallel (fun _ => 1) v = 14*(v 0)^2 := by
  constructor
  · simp [response, axes]
  · norm_num [response, parallel, Fin.sum_univ_succ]
    ring

/-- The effective translation space can be finite even for unrestricted V. -/
theorem translation_dim {W : Type*} [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (K : W →ₗ[ℝ] (Fin n → ℝ)) (hK : Function.Surjective K) :
    Module.finrank ℝ (W ⧸ LinearMap.ker K) = n := by
  rw [(K.quotKerEquivOfSurjective hK).finrank_eq]
  simp

end
end PhaseDirections
#print axioms PhaseDirections.blind_iff
#print axioms PhaseDirections.axes_test
#print axioms PhaseDirections.parallel_test
#print axioms PhaseDirections.fixed_strength
#print axioms PhaseDirections.translation_dim
