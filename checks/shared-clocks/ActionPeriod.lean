import ActionResponse

namespace ActionPeriod
open ActionResponse

-- m response intervals, energy E available per interval, reset fraction r.
noncomputable def credit (m E w r : ℝ) (n : ℕ) :=
  ActionBudget.score n (m*E/n) (gain (n/(m/w)*(1/w))) (r*E)

noncomputable def selected (m n E w : ℝ) := action (m*E) (m/w) n

theorem schedule (m E w r : ℝ) (n : ℕ) (he : 0 < E) (hw : 0 < w) :
    credit m E w r n = ActionBudget.score n (m/n) (gain (n/m)) r := by
  unfold credit
  rw [show (n:ℝ)/(m/w)*(1/w) = n/m by field_simp,
    show m*E/(n:ℝ) = E*(m/n) by ring, mul_comm r E]
  exact ActionBudget.rescale _ _ _ _ _ he

theorem five (E w : ℝ) (he : 0 < E) (hw : 0 < w) (n : ℕ) (hn : n ≠ 5) :
    credit 10 E w (12/25) n < credit 10 E w (12/25) 5 := by
  have eq (j : ℕ) : credit 10 E w (12/25) j =
      ActionBudget.score j (125/j) (gain (j/10*1)) 6 := by
    rw [schedule _ _ _ _ _ he hw, mul_one,
      ← ActionBudget.rescale j (10/j) (gain (j/10)) (12/25) (25/2) (by norm_num)]
    congr 1 <;> ring
  rw [eq, eq]
  exact integerWinner n hn

theorem factor (m n E w : ℝ) :
    selected m n E w = (m^2/(2*n^2))*(E/w) := by
  unfold selected action
  simp only [div_eq_mul_inv]
  ring

theorem redshift (m n E w N : ℝ) (h : 0 < N) :
    selected m n (E/N) (w/N) = selected m n E w := by
  rw [factor, factor, div_div_div_cancel_right₀ h.ne']

-- An interval of constant selected action forces an exponential Hamiltonian.
theorem band (H w : ℝ → ℝ) (a b m n J : ℝ) (hab : a < b)
    (hc : ContinuousOn H (Set.Icc a b))
    (hd : ∀ i ∈ Set.Ioo a b, HasDerivAt H (w i) i)
    (hw : ∀ i ∈ Set.Ioo a b, 0 < w i) (hj : 0 < J)
    (fixed : ∀ i ∈ Set.Ioo a b, selected m n (H i) (w i) = J) :
    H b = H a * Real.exp ((m^2/(2*n^2)/J)*(b-a)) := by
  let k := m^2/(2*n^2)/J
  let f := fun i => H i * Real.exp (-k*i)
  have cont : ContinuousOn f (Set.Icc a b) := hc.mul (by fun_prop)
  have der : ∀ i ∈ Set.Ioo a b, HasDerivAt f 0 i := by
    intro i hi
    have eq := fixed i hi
    rw [factor, ← mul_div_assoc, div_eq_iff (hw i hi).ne'] at eq
    have d : w i = k*H i := by
      unfold k
      rw [div_mul_eq_mul_div, eq]
      field_simp
    have t := (hd i hi).mul (((hasDerivAt_id' i).const_mul (-k)).exp)
    convert t using 1
    rw [d]
    ring
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab cont der
  have h := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  change H b * Real.exp (-k*b) = H a * Real.exp (-k*a) at h
  apply mul_right_cancel₀ (Real.exp_pos (-k*b)).ne'
  rw [h, mul_assoc, ← Real.exp_add]
  change _ = H a * Real.exp (k*(b-a)+ -k*b)
  ring_nf

-- No uniform positive lower bound near a finite zero of available energy.
theorem small (H w : ℝ → ℝ) (b m n : ℝ) (hb : 0 < b) (h0 : H 0 = 0)
    (hc : ContinuousOn H (Set.Icc 0 b)) (hm : MonotoneOn H (Set.Icc 0 b))
    (hd : ∀ i ∈ Set.Ioo 0 b, HasDerivAt H (w i) i)
    (hw : ∀ i ∈ Set.Ioo 0 b, 0 < w i) :
    ∃ i ∈ Set.Ioo 0 b, selected m n (H i) (w i) ≤ (m^2/(2*n^2))*b := by
  obtain ⟨i,hi,e⟩ := exists_hasDerivAt_eq_slope H w hb hc hd
  rw [h0, sub_zero, sub_zero, eq_div_iff hb.ne'] at e
  refine ⟨i,hi,?_⟩
  rw [factor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (hw i hi), mul_comm, e]
  exact hm (Set.Ioo_subset_Icc_self hi) ⟨hb.le,le_rfl⟩ hi.2.le

theorem exponential (A k i : ℝ) (ha : 0 < A) (hk : 0 < k) :
    HasDerivAt (fun z => A * Real.exp (k*z)) (k*(A*Real.exp (k*i))) i ∧
    selected 10 5 (A*Real.exp (k*i)) (k*(A*Real.exp (k*i))) = 2/k := by
  constructor
  · convert (((hasDerivAt_id' i).const_mul k).exp.const_mul A) using 1
    ring
  · rw [factor]
    field_simp
    ring

-- A positive floor forces at most exponential growth. This uses no
-- monotonicity beyond the positive derivative inside the interval.
theorem floorBound (H w : ℝ → ℝ) (a b m n J : ℝ) (hab : a < b)
    (hc : ContinuousOn H (Set.Icc a b))
    (hd : ∀ i ∈ Set.Ioo a b, HasDerivAt H (w i) i)
    (hw : ∀ i ∈ Set.Ioo a b, 0 < w i) (hj : 0 < J)
    (floorJ : ∀ i ∈ Set.Ioo a b, J ≤ selected m n (H i) (w i)) :
    H b ≤ H a * Real.exp ((m^2/(2*n^2)/J)*(b-a)) := by
  let k := m^2/(2*n^2)/J
  let f := fun i => H i * Real.exp (-k*i)
  let df := fun i => w i * Real.exp (-k*i) + H i * (Real.exp (-k*i) * -k)
  have cont : ContinuousOn f (Set.Icc a b) := hc.mul (by fun_prop)
  have der : ∀ i ∈ Set.Ioo a b, HasDerivAt f (df i) i := by
    intro i hi
    have z := ((hasDerivAt_id' i).const_mul (-k)).exp
    rw [mul_one] at z
    exact (hd i hi).mul z
  obtain ⟨i,hi,e⟩ := exists_hasDerivAt_eq_slope f df hab cont der
  have h := floorJ i hi
  rw [factor, ← mul_div_assoc, le_div_iff₀ (hw i hi)] at h
  have d : w i ≤ k*H i := by
    unfold k
    rw [div_mul_eq_mul_div, le_div_iff₀ hj, mul_comm (w i)]
    exact h
  have hn : df i ≤ 0 := by
    unfold df
    nlinarith [mul_le_mul_of_nonneg_right d (Real.exp_pos (-k*i)).le]
  rw [e, div_nonpos_iff] at hn
  have hba := sub_pos.mpr hab
  have diff : f b ≤ f a := sub_nonpos.mp (by rcases hn with h|h <;> linarith)
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-k*b))).mp
  rw [mul_assoc (H a), ← Real.exp_add]
  change H b * Real.exp (-k*b) ≤ H a * Real.exp (k*(b-a)+ -k*b)
  rw [show k*(b-a)+ -k*b = -k*a by ring]
  exact diff

theorem noFloor (H w : ℝ → ℝ) (b m n J : ℝ) (hb : 0 < b) (h0 : H 0 = 0)
    (hc : ContinuousOn H (Set.Icc 0 b)) (he : 0 < H b)
    (hd : ∀ i ∈ Set.Ioo 0 b, HasDerivAt H (w i) i)
    (hw : ∀ i ∈ Set.Ioo 0 b, 0 < w i) (hj : 0 < J) :
    ∃ i ∈ Set.Ioo 0 b, selected m n (H i) (w i) < J := by
  by_contra! h
  have bound := floorBound H w 0 b m n J hb hc hd hw hj h
  rw [h0, zero_mul] at bound
  exact he.not_ge bound

-- A fixed absolute fee may turn off the contest near the ground.
theorem fundedFloor (m E w L : ℝ) (n : ℕ) (hm : 0 < m) (he : 0 < E)
    (hw : 0 < w) (hl : 0 < L) (hn : 0 < (n:ℝ))
    (funded : 0 < credit m E w (L/E) n) :
    L/w < selected m n E w := by
  rw [schedule _ _ _ _ _ he hw] at funded
  unfold ActionBudget.score at funded
  have hp := pos_of_mul_pos_right funded hn.le
  rw [lt_max_iff, sub_pos] at hp
  have h := hp.resolve_left (lt_irrefl _)
  unfold gain at h
  field_simp at h
  rw [factor]
  field_simp
  apply lt_of_mul_lt_mul_left _ hm.le
  nlinarith [mul_nonneg (mul_nonneg hl.le hn.le) (sq_nonneg (m-(n:ℝ)))]
end ActionPeriod
