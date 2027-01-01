import Mathlib
namespace ClockTexture

theorem compensated (M b r : ℝ) (hb : 0 < b) :
    let I := M*b/(b+r^2)
    let J := M*r^2/(b*(b+r^2))
    I+b*J=M ∧ b^2*J=r^2*I := by
  dsimp
  have h : 0 < b+r^2 := by positivity
  constructor <;> field_simp

-- Cross products for arg of (1+r cos d, r sin d) in the bright frame.
theorem phase (b r c s : ℝ) (h : c^2+s^2=1) :
    (1+r*c)^2+(r*s)^2+(1+r*c)*(r*c*(b-1))-r*s*(-r*s*(b-1))
      = 1+b*r^2+(1+b)*r*c ∧
    (1+r*c)*s-r*s*c=s := by
  constructor
  · linear_combination b*r^2*h
  · ring

theorem bound (A B c s : ℝ) (h : c^2+s^2=1) :
    (A+B*c)^2-(A^2-B^2)*s^2=(A*c+B)^2 := by
  linear_combination (B^2-A^2)*h

theorem all_phases (A B g : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (h : B < A) :
    (∀ c s : ℝ, c^2+s^2=1 → g^2*s^2 < (A+B*c)^2) ↔ g^2 < A^2-B^2 := by
  have hp : 0 < A^2-B^2 := by nlinarith
  constructor
  · intro test
    have hc : (-B/A)^2+(Real.sqrt (A^2-B^2)/A)^2=1 := by
      rw [div_pow, div_pow, Real.sq_sqrt hp.le]
      field_simp
      ring
    have hi := test _ _ hc
    have eq := bound A B _ _ hc
    have hz : A*(-B/A)+B=0 := by field_simp; ring
    rw [hz] at eq
    have hs : 0 < (Real.sqrt (A^2-B^2)/A)^2 := by positivity
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith
  · intro hg c s hc
    have eq := bound A B c s hc
    by_cases hz : s = 0
    · have h1 : -1 ≤ c := by nlinarith
      have hh : 0 < A+B*c := by nlinarith
      simpa [hz] using sq_pos_of_pos hh
    · nlinarith [mul_lt_mul_of_pos_right hg (sq_pos_of_ne_zero hz), sq_nonneg (A*c+B)]

theorem margin (r b : ℝ) :
    (1+b*r^2)^2-((1+b)*r)^2=(1-r^2)*(1-b^2*r^2) := by ring
theorem aligned (t a g r b c : ℝ) (ht : 0 < t) (ha : 0 < a)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hb : 0 < b) (hs : b < 1)
    (hc : -1 ≤ c) (he : g < (1-r)*(1-b*r))
    (hex : min t 1 ≤ a) :
    g*|Real.sin ((b-1)*t)| < a*(1+b*r^2+(1+b)*r*c) := by
  have hsin : |Real.sin ((b-1)*t)| ≤ a := by
    apply le_trans _ hex
    apply le_min _ (Real.abs_sin_le_one _)
    apply le_trans Real.abs_sin_le_abs
    rw [abs_mul, abs_of_neg (sub_neg.mpr hs), abs_of_pos ht]
    nlinarith
  have hm : g < 1+b*r^2+(1+b)*r*c := by
    nlinarith [mul_nonneg (show 0 ≤ (1+b)*r by positivity) (show 0 ≤ 1+c by linarith)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsin hg)
    (by simpa [mul_comm] using mul_lt_mul_of_pos_left hm ha)

open Filter Topology
theorem origin (g A B d : ℝ) (hg : 0 < g) (a p : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 d))
    (h : ∀ n, g*|Real.sin (p n)| ≤ a n*(A+B*Real.cos (p n))) :
    Real.sin d = 0 := by
  have hl := ((tendsto_const_nhds (x := g)).mul ((Real.continuous_sin.tendsto d).comp hp).abs)
  have hr := ha.mul ((tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul ((Real.continuous_cos.tendsto d).comp hp)))
  have hn := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall h)
  rw [zero_mul] at hn
  by_contra hz
  exact (not_lt_of_ge hn) (mul_pos hg (abs_pos.mpr hz))

end ClockTexture
