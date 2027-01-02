import Mathlib
namespace ActionRecoil
open Real Finset

noncomputable def mass (R U : ℝ) := U-U^2/(2*R)

theorem split (R U e : ℝ) (hR : 0 < R) :
    mass R (U+e) = mass R U + (1-U/R)*e-e^2/(2*R) := by
  unfold mass
  field_simp
  ring

theorem phase (R U V e : ℝ) (hR : 0 < R) (h : U+V < 2*R) :
    mass R (U+e)-mass R (V+e) =
      (1-2*e/(2*R-U-V))*(mass R U-mass R V) := by
  have p : 0 < 2*R-U-V := by linarith
  unfold mass
  field_simp
  ring

theorem separation (R U e : ℝ) (hR : 0 < R) :
    mass R (U+e)-mass R (U-e) = 2*e*(1-U/R) := by
  unfold mass
  field_simp
  ring

theorem slopes (R U V e : ℝ) (hR : 0 < R) (he : 0 < e) (hu : e ≤ U)
    (hv : e ≤ V) (up : U+e < R) (vp : V+e < R) :
    e/R ≤ 2*e/(2*R-U-V) ∧ 2*e/(2*R-U-V) < 1 := by
  have p : 0 < 2*R-U-V := by linarith
  rw [div_le_div_iff₀ hR p, div_lt_iff₀ p]
  constructor
  · nlinarith
  · linarith

noncomputable def tent (x : ℝ) := max 0 (1-x)

theorem convex (x l : ℝ) :
    0 ≤ (tent ((1-l)*x)+tent ((1+l)*x))/2-tent x := by
  unfold tent
  have a := le_max_left 0 (1-(1-l)*x)
  have b := le_max_left 0 (1-(1+l)*x)
  have c := le_max_right 0 (1-(1-l)*x)
  have d := le_max_right 0 (1-(1+l)*x)
  rw [sub_nonneg, max_le_iff]
  constructor <;> linarith

theorem gain (η x l : ℝ) (hη : 0 < η) (hl : η ≤ l)
    (lo : 1 ≤ x) (hi : x ≤ 1+η/2) :
    η/4 ≤ (tent ((1-l)*x)+tent ((1+l)*x))/2-tent x := by
  unfold tent
  rw [max_eq_left (show 1-x ≤ 0 by linarith)]
  nlinarith [le_max_right 0 (1-(1-l)*x), le_max_left 0 (1-(1+l)*x)]

theorem unwrapped (A δ x : ℝ) (gap : 2*δ ≤ 2*π-A)
    (hx : x ≤ A) : 2*δ ≤ 2*π-x := by linarith

theorem kernelFloor (r c : ℝ) (hr : 0 ≤ r) (ht : r < 1) (hc : -1 ≤ c) (hd : c ≤ 1) :
    (1-r)/2 ≤ (1-r^2)/(1-2*r*c+r^2) := by
  have h : 0 < 1-2*r*c+r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hd hr, sq_pos_of_pos (sub_pos.mpr ht)]
  rw [le_div_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left (show 1-2*r*c+r^2 ≤ (1+r)^2 by nlinarith)
    (sub_nonneg.mpr ht.le), mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ 1+r by linarith)]

theorem finiteWitness (n : ℕ) (w f : ℕ → ℝ) (B T : ℝ) (small : T < B)
    (hw : ∀ i ∈ range n, 0 ≤ w i) (total : ∑ i ∈ range n, w i ≤ 1)
    (gain : B ≤ (∑ i ∈ range n, w i*f i)+T) :
    ∃ i ∈ range n, B-T ≤ f i := by
  by_contra! h
  by_cases hn : n = 0
  · simp [hn] at gain
    linarith
  have bound : ∀ i ∈ range n, w i*f i ≤ w i*(B-T) :=
    fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i hi)
  by_cases z : ∃ i ∈ range n, 0 < w i
  · obtain ⟨i, hi, hp⟩ := z
    have a := sum_lt_sum bound ⟨i, hi, mul_lt_mul_of_pos_left (h i hi) hp⟩
    rw [← sum_mul] at a
    nlinarith [mul_le_mul_of_nonneg_right total (sub_nonneg.mpr small.le)]
  · push Not at z
    have a : (∑ i ∈ range n, w i*f i) = 0 := sum_eq_zero fun i hi => by
      rw [le_antisymm (z i hi) (hw i hi), zero_mul]
    linarith

theorem purity (x l η δ : ℝ) (he : 0 < η) (hd : 0 < δ) (hb : δ ≤ π/2)
    (hl : η ≤ l) (hu : l ≤ 1) (hx : δ/2 ≤ x) (ht : x ≤ δ) :
    (η*δ/π)^2 ≤ sin (l*x)^2 := by
  have hp : 0 < x := by linarith
  have hq : 0 < l := by linarith
  have p := Real.mul_le_sin (mul_pos hq hp).le
    (show l*x ≤ π/2 by nlinarith)
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply le_trans _ p
  field_simp
  nlinarith

theorem edge (b η r : ℝ) (ht : η ≤ 1)
    (hr : 0 < r) (small : r ≤ b*η^2/32) :
    b*η^2*r/16 ≤ η/4*(b*η*r/2-r^2)-r^2 := by
  have bound := mul_le_mul_of_nonneg_right small hr.le
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg r)]

theorem purityEdge (b η r : ℝ) (hb : 0 < b) (he : 0 < η) (ht : η ≤ 1)
    (hr : 0 < r) (small : r ≤ b*η^2/32) :
    b*r/4 ≤ b*r/2-r^2 := by
  have e : η^2 ≤ 1 := by nlinarith
  have h : r ≤ b/32 := by nlinarith [mul_le_mul_of_nonneg_left e hb.le]
  nlinarith

theorem branchAngle (u v x y : ℝ) :
    (cos (u-v+(x-y))+cos (u-v-(x-y)))/2=cos (u-v)*cos (x-y) := by
  rw [cos_add (u-v) (x-y), cos_sub (u-v) (x-y)]
  ring

end ActionRecoil
