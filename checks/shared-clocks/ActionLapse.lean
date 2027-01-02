import ActionWork

namespace ActionLapse
open ActionWork Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def reverseAll : Equiv.Perm (I → Bool) where
  toFun s i := !s i
  invFun s i := !s i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem oddSum (f : (I → Bool) → ℝ) (h : ∀ s, f (reverseAll s) = -f s) :
    ∑ s, f s = 0 := by
  have eq := Equiv.sum_comp reverseAll f
  simp only [h, sum_neg_distrib] at eq
  linarith

omit [Fintype I] [DecidableEq I] in
theorem reverseSign (s : I → Bool) (i : I) : sign (reverseAll s) i = -sign s i := by
  cases h : s i <;> simp [reverseAll, sign, h]

omit [DecidableEq I] in
theorem reverseField (q : I → ℝ) (s : I → Bool) : field q (reverseAll s) = -field q s := by
  simp [field, reverseSign, sum_neg_distrib]

noncomputable def mean (q : I → ℝ) (D : ℝ) (f : (I → Bool) → ℝ) :=
  (∑ s, (D-field q s)*f s) / (D*Fintype.card (I → Bool))

theorem normal (q : I → ℝ) (D : ℝ) (hd : 0 < D) :
    mean q D (fun _ => 1) = 1 := by
  unfold mean
  simp only [mul_one, sum_sub_distrib, oddSum _ (reverseField q), sub_zero,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem first (q : I → ℝ) (D : ℝ) (hd : 0 < D) (i : I) :
    mean q D (fun s => sign s i) = -(q i/D) := by
  have hz := oddSum (fun s => sign s i) (fun s => reverseSign s i)
  have hp : ∑ s, field q s * sign s i = q i * Fintype.card (I → Bool) := by
    unfold field
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, ortho]
    simp [mul_ite]
  unfold mean
  simp only [sub_mul, sum_sub_distrib, hp, ← mul_sum, hz]
  field_simp
  ring

theorem pair (q : I → ℝ) (D : ℝ) (i j : I) (hne : i ≠ j) :
    mean q D (fun s => sign s i * sign s j) = 0 := by
  have hz := oddSum (fun s => field q s * (sign s i * sign s j)) (by
    intro s
    simp [reverseField, reverseSign])
  unfold mean
  simp only [sub_mul, sum_sub_distrib, hz, ← mul_sum, ortho, hne, ↓reduceIte]
  simp

theorem partitionTest (b c t : ℝ) (hb : 0 < b) (hc : 0 < c)
    (same : Prop) [Decidable same] (h : t = if same then 0 else b*c) :
    t = 0 ↔ same := by
  by_cases hs : same <;> simp [h, hs, hb.ne', hc.ne']

theorem relative (N M a D : ℝ) (hm : 0 < M) (ha : 0 < a) (hd : 0 < D) :
    (a*N/D)/(a*M/D) = N/M := by field_simp

noncomputable def shape (l b r : ℝ) := (l+r)/(2*b)

theorem flat (a b h : ℝ) (hb : 0 < b) :
    shape (b-a*h) b (b+a*h) = 1 := by unfold shape; field_simp; ring

theorem negative (a b t : ℝ) (hb : 0 < b) :
    shape (b*Real.cosh t-a*Real.sinh t) b
      (b*Real.cosh t+a*Real.sinh t) = Real.cosh t := by
  unfold shape
  field_simp
  ring

theorem positive (a b t : ℝ) (hb : 0 < b) :
    shape (b*Real.cos t-a*Real.sin t) b
      (b*Real.cos t+a*Real.sin t) = Real.cos t := by
  unfold shape
  field_simp
  ring

theorem exampleShape : shape (2/16) (4/16) (8/16) = 5/4 ∧
    shape 2 4 6 = 1 ∧ (6:ℝ)/12 = 8/16 ∧ Real.cosh (Real.log 2) = 5/4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num [shape]

noncomputable def single (b : ℝ) := ((1+b)/2)^2 + ((1-b)/2)^2

noncomputable def joint (b c t : ℝ) :=
  ((1+b+c+t)/4)^2 + ((1+b-c-t)/4)^2 +
  ((1-b+c-t)/4)^2 + ((1-b-c+t)/4)^2

theorem recover (b : ℝ) (hb : 0 ≤ b) : Real.sqrt (2*single b-1) = b := by
  rw [show 2*single b-1 = b^2 by unfold single; ring, Real.sqrt_sq hb]

theorem deficit (b c t : ℝ) :
    4*(single b * single c - joint b c t) = (b*c)^2-t^2 := by
  unfold single joint
  ring

theorem identify (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (same : Prop) [Decidable same] :
    joint b c (if same then 0 else b*c) < single b * single c ↔ same := by
  by_cases hs : same
  · rw [show (if same then 0 else b*c) = 0 by simp [hs]]
    exact iff_of_true (by nlinarith [deficit b c 0, sq_pos_of_pos (mul_pos hb hc)]) hs
  · rw [show (if same then 0 else b*c) = b*c by simp [hs]]
    exact iff_of_false (by nlinarith [deficit b c (b*c)]) hs

theorem fromShell (q : I → ℝ) (D : ℝ) (hd : 0 < D) (i : I) (hi : 0 < q i) :
    Real.sqrt (2*single (-(mean q D (fun s => sign s i)))-1) = q i/D := by
  rw [first q D hd, neg_neg, recover _ (by positivity)]

-- The same diagonal statistics can come from classically correlated states.
theorem pairCheck : single (1/8) * single (1/4) - joint (1/8) (1/4) 0 = 1/4096 ∧
    single (1/4) * single (1/2) - joint (1/4) (1/2) 0 = 1/256 := by
  norm_num [single, joint]

-- Under ds² = -N²dt² + dr² and R = -2 N''/N.
theorem exponentialCurvature (k r : ℝ) :
    -2 * deriv (deriv (fun t => Real.exp (k*t))) r / Real.exp (k*r) = -2*k^2 := by
  have h (t : ℝ) : HasDerivAt (fun u => Real.exp (k*u)) (Real.exp (k*t)*k) t := by
    simpa using ((hasDerivAt_id' t).const_mul k).exp
  rw [show deriv (fun t => Real.exp (k*t)) = (fun t => Real.exp (k*t)*k)
    from funext (fun t => (h t).deriv), ((h r).mul_const k).deriv]
  field_simp

theorem ratioFromPurity (N M a D : ℝ) (hn : 0 < N) (hm : 0 < M)
    (ha : 0 < a) (hd : 0 < D) :
    Real.sqrt (2*single (a*N/D)-1) / Real.sqrt (2*single (a*M/D)-1) = N/M := by
  rw [recover _ (by positivity), recover _ (by positivity), relative N M a D hm ha hd]

theorem equalSamples (r : ℝ) (hr : r = -1 ∨ r = 0 ∨ r = 1) :
    r^2*(1-r^2) = 0 := by
  rcases hr with h|h|h <;> subst r <;> norm_num

theorem invisibleSecond :
    deriv (deriv (fun r : ℝ => r^2*(1-r^2))) 0 = 2 := by
  have h (t : ℝ) : HasDerivAt (fun r => r^2*(1-r^2)) (2*t-4*t^3) t := by
    have h₁ := (hasDerivAt_id' t).pow 2
    convert h₁.mul (h₁.const_sub 1) using 1
    simp only [Pi.pow_apply]
    ring
  rw [show deriv (fun r : ℝ => r^2*(1-r^2)) = (fun t => 2*t-4*t^3)
    from funext (fun t => (h t).deriv)]
  simpa [Pi.sub_def] using (((hasDerivAt_id' (0:ℝ)).const_mul 2).sub
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul 4)).deriv
end ActionLapse
