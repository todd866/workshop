import Mathlib
namespace ClockRecoil

theorem phase_split (p I u : ℝ) (hu : u^2=u) :
    (p+u*I)^2-p^2 = 2*p*u*I + u*I^2 := by
  linear_combination I^2*hu

theorem free_action {ι : Type*} [Fintype ι] (w I : ι → ℝ) (p : ℝ)
    (h : ∑ i, w i * I i = 0) :
    ∑ i, w i * ((p+I i)^2-p^2) = ∑ i, w i * I i^2 := by
  have hs (i : ι) : w i * ((p+I i)^2-p^2) = 2*p*(w i*I i)+w i*I i^2 := by ring
  simp_rw [hs]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, zero_add]

theorem momentum_gap (x y z d e : ℝ) (h : x+y+z=0) :
    d*x^2 + e*(x+y)^2 = d*x^2 + e*z^2 := by
  rw [show x+y= -z by linarith]
  ring

theorem dilation (M L t I : ℝ) (hl : 0 < L) :
    -(L*t)*(I/L)^2/(2*M) = (-t*I^2/(2*M))/L := by
  by_cases h : M=0
  · simp [h]
  field_simp

theorem branch_cost (a b c : ℝ) :
    (a+b+c)^2-a^2-b^2 = c^2 + 2*(a*b+a*c+b*c) := by ring

theorem cancellation (c : ℝ) :
    (-c/2+0+c)^2-(-c/2)^2-(0:ℝ)^2=0 := by ring

theorem tune (E θ : ℝ) (he : 0 < E) (ht : 0 < θ) :
    let s := 2*θ/(1+Real.sqrt (1+4*E*θ))
    0 < s ∧ s + E*s^2 = θ := by
  dsimp
  constructor
  · positivity
  · field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+θ*4*E by positivity)]
end ClockRecoil
