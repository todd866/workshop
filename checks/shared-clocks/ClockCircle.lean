import Mathlib

namespace ClockCircle
variable {ι : Type} [Fintype ι]

noncomputable def form (w : ι → ℝ) (t : ℝ) (z : ι → ℝ) : ℝ :=
  t^2 + ∑ i, (z i ^ 2 + 2*t*w i*z i)

theorem square (w : ι → ℝ) (t : ℝ) (z : ι → ℝ) :
    form w t z =
    (1 - ∑ i, w i ^ 2)*t^2 + ∑ i, (z i + t*w i)^2 := by
  have h : (∑ i, (z i+t*w i)^2) =
      (∑ i, (z i ^ 2 + 2*t*w i*z i)) + (∑ i, w i ^ 2)*t^2 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold form
  rw [h]
  ring

theorem boundary (w : ι → ℝ) :
    (∀ t z, 0 ≤ form w t z) ↔ (∑ i, w i ^ 2) ≤ 1 := by
  constructor
  · intro h
    have e := h 1 (fun i => -w i)
    rw [square] at e
    simpa [sub_nonneg] using e
  · intro h t z
    rw [square]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem equal_strength (n : ℕ) (a : ℝ) :
    (∀ t z, 0 ≤ form (fun _ : Fin n => a) t z) ↔ (n:ℝ)*a^2 ≤ 1 := by
  rw [boundary]
  simp

/-- Energies deposited in two stores when the comparison label is i+j. -/
theorem deposits (i j : ℝ) :
    i^2-i*(i+j) = -(i*j) ∧ j^3-j*(i+j)^2 = -(i*j)*(i+2*j) := by
  constructor <;> ring

theorem separate (i j k l : ℝ) (s : i+j=k+l) (first : i*j=k*l)
    (second : (i*j)*(i+2*j)=(k*l)*(k+2*l)) :
    (i=k ∧ j=l) ∨ (i*j=0 ∧ k*l=0) := by
  by_cases h : i*j=0
  · exact Or.inr ⟨h, first.symm.trans h⟩
  rw [← first] at second
  have e := mul_left_cancel₀ h second
  left
  constructor <;> linarith

/-- A classical transparent crossing that writes a sum to u leaves a
second output proportional to the initial outgoing mass. -/
theorem companion {r a b u : ℝ} (hr : 0 < r)
    (dtr : r*(r-2*(a+b))=(r-2*a)*(r-2*u)) :
    a+b-u = a*(1-2*u/r) := by
  field_simp
  linarith

theorem distinct {r a c u : ℝ} (hr : 0 < r) (hu : 2*u < r)
    (h : a < c) : a*(1-2*u/r) < c*(1-2*u/r) :=
  mul_lt_mul_of_pos_right h (sub_pos.mpr ((div_lt_one hr).mpr hu))

end ClockCircle
#print axioms ClockCircle.square
#print axioms ClockCircle.boundary
#print axioms ClockCircle.equal_strength
#print axioms ClockCircle.deposits
#print axioms ClockCircle.separate
#print axioms ClockCircle.companion
#print axioms ClockCircle.distinct
