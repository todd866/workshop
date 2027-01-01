import Mathlib
namespace ClockOptimum
open Real

theorem compare (y v : ℝ → ℝ) (k b : ℝ) (hk : 0 < k) (hb : 0 ≤ b)
    (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, ∃ a, HasDerivAt v a t ∧ a ≤ k^2*y t) :
    y b ≤ y 0*cosh (k*b) + v 0/k*sinh (k*b) := by
  let g := fun t : ℝ => k*(b-t)
  let F := fun t : ℝ => y t*cosh (g t) + v t/k*sinh (g t)
  have hd : ∀ t, ∃ a, HasDerivAt F a t ∧ (t ≤ b → a ≤ 0) := by
    intro t
    obtain ⟨a,da,ha⟩ := hv t
    have dg : HasDerivAt g (k*(0-1)) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul k
    refine ⟨_, ((hy t).mul dg.cosh).add ((da.div_const k).mul dg.sinh), ?_⟩
    intro ht
    have hs : 0 ≤ sinh (g t) := Real.sinh_nonneg_iff.mpr
      (mul_nonneg hk.le (sub_nonneg.mpr ht))
    field_simp
    linarith [mul_le_mul_of_nonneg_right ha hs]
  have hm : AntitoneOn F (Set.Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    · exact fun t _ => (hd t).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨a,da,ha⟩ := hd t
      rw [da.deriv]
      exact ha ht.2.le
  simpa [F,g] using hm (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb

theorem profile (k s : ℝ) :
    (k*tanh s)^2 + k^2/(cosh s)^2 = k^2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos s
  field_simp
  linarith [congrArg (k^2 * ·) (Real.cosh_sq_sub_sinh_sq s)]
end ClockOptimum
#print axioms ClockOptimum.compare
#print axioms ClockOptimum.profile
