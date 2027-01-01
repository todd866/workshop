import Mathlib

/- Work envelope and rigidity for CLOCK_RAY_HOIST.md. The mechanical model
   and the weighted ordering construction are specified in the note. -/
namespace RayHoist
open Set Topology

noncomputable def best (E t : ℝ) := E - E*(1-t)^2
noncomputable def gap (E t y r : ℝ) := E + E*(1-t)^2 - (1-t)*r - y
noncomputable def ratio (E : ℝ) (f : ℝ → ℝ) (t : ℝ) := (best E t-f t)/(1-t)

theorem squares {ι : Type} (I : Finset ι) (v b : ι → ℝ) (t : ℝ) :
    (∑ i ∈ I, (v i-(1-t)*b i)^2/2) =
    (∑ i ∈ I, v i^2/2) + (1-t)^2*(∑ i ∈ I, b i^2/2) -
      (1-t)*(∑ i ∈ I, b i*v i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ledger {E K V D Z C y r M t : ℝ}
    (energy : E = K+V+D+Z) (square : M = K+(1-t)^2*C-(1-t)*r) :
    gap E t y r = M+V+D+(Z-y)+(1-t)^2*(E-C) := by
  unfold gap
  rw [square, energy]
  ring

theorem certify {ι : Type} (I : Finset ι) (v b : ι → ℝ)
    {E V D Z t y : ℝ} (energy : E = (∑ i ∈ I, v i^2/2)+V+D+Z)
    (support : y ≤ Z)
    (budget : (∑ i ∈ I, b i^2/2) ≤ E) :
    V+D ≤ gap E t y (∑ i ∈ I, b i*v i) := by
  rw [ledger energy (squares I v b t)]
  have h : 0 ≤ (∑ i ∈ I, (v i-(1-t)*b i)^2/2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith [mul_nonneg (sq_nonneg (1-t)) (sub_nonneg.mpr budget)]

theorem slope {E t r : ℝ} {f : ℝ → ℝ} (ht : t < 1) (hf : HasDerivAt f r t) :
    HasDerivAt (ratio E f) (gap E t (f t) r/(1-t)^2) t := by
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hb := (((hd.pow 2).const_mul E).const_sub E).sub hf
  have hx := hb.fun_div hd (show (1:ℝ)-t ≠ 0 by linarith)
  unfold ratio best gap
  convert hx using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

theorem increasing {E T : ℝ} {f r : ℝ → ℝ} (ht : T < 1)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (r t) t)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ gap E t (f t) (r t)) :
    MonotoneOn (ratio E f) (Icc 0 T) := by
  have hs := fun t (h : t ∈ Icc (0:ℝ) T) =>
    slope (E := E) (lt_of_le_of_lt h.2 ht) (hf t h)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
  · exact fun x h => (hs x h).continuousAt.continuousWithinAt
  · exact fun x h => (hs x (interior_subset h)).differentiableAt.differentiableWithinAt
  · intro x h
    rw [(hs x (interior_subset h)).deriv]
    exact div_nonneg (hg x (interior_subset h)) (sq_nonneg _)

theorem ceiling {E T : ℝ} {f r : ℝ → ℝ} (h0 : 0 ≤ T) (ht : T < 1)
    (start : f 0 = 0) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (r t) t)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ gap E t (f t) (r t)) :
    f T ≤ best E T := by
  have h := increasing ht hf hg (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0
  have z : ratio E f 0 = 0 := by simp [ratio, best, start]
  rw [z, ratio] at h
  exact sub_nonneg.mp ((le_div_iff₀ (by linarith : 0 < 1-T)).mp h |>.trans' (by simp))

theorem rigidity {E T : ℝ} {f r : ℝ → ℝ} (ht : T < 1)
    (start : f 0 = 0) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (r t) t)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ gap E t (f t) (r t))
    (attains : f T = best E T) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    gap E x (f x) (r x) = 0 := by
  have mono := increasing ht hf hg
  have h0 := le_trans hx.1.le hx.2.le
  have z : ratio E f 0 = 0 := by simp [ratio, best, start]
  have w : ratio E f T = 0 := by simp [ratio, attains]
  have he : ratio E f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t h
    have h' : t ∈ Icc (0:ℝ) T := ⟨h.1.le, h.2.le⟩
    exact le_antisymm ((mono h' (right_mem_Icc.mpr h0) h'.2).trans w.le)
      (z.ge.trans (mono (left_mem_Icc.mpr h0) h' h'.1))
  have h := slope (E := E) (hx.2.trans ht) (hf x ⟨hx.1.le,hx.2.le⟩)
  have hd := h.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he)
  exact (div_eq_zero_iff.mp hd).resolve_right (by exact pow_ne_zero _ (sub_ne_zero.mpr (hx.2.trans ht).ne'))

theorem majority {A B W : ℝ} (filled : W = A+B) (win : B < A) :
    W/2 < A := by linarith

theorem rankSum (n : ℕ) :
    ∑ i ∈ Finset.range n, (2*(i:ℝ)+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rankSquare (n : ℕ) :
    ∑ i ∈ Finset.range n, (2*(i:ℝ)+1)^2 = ((n:ℝ)*(4*(n:ℝ)^2-1))/3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rankNorm (n : ℕ) :
    ∑ i ∈ Finset.range n, (2*(i:ℝ)+1-n)^2 = (n:ℝ)*((n:ℝ)^2-1)/3 := by
  calc
    _ = ∑ i ∈ Finset.range n,
        ((2*(i:ℝ)+1)^2 - 2*n*(2*(i:ℝ)+1)+(n:ℝ)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        rankSum, rankSquare, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem parity (k s : ℤ) : 2*s ≠ (2*k+1)*(4*k+3) := by
  intro h
  have he : 2*(s-4*k^2-5*k-1)=1 := by nlinarith
  omega

theorem paired (n i : ℝ) : (2*i-n-1)+(2*(n+1-i)-n-1) = 0 := by ring

theorem lift (E t : ℝ) : 2*E*(t-t^2/2) = best E t := by unfold best; ring

theorem matchCost (u v a : ℝ) :
    (u-a)^2+(v+a)^2 = u^2+v^2+2*a*(v-u)+2*a^2 := by ring

end RayHoist
