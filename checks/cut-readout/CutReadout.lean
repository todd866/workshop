import Mathlib

/-! Conditional scalar and finite-channel results for CUT_READOUT.md.
The source PDEs and the interpretations of the channels are external. -/
namespace CutReadout
open Finset Filter Topology
noncomputable section

/-- A ball of radius c*r contains at least m*c*r terminal mass.
Use the trace error squared ≤ A²*r and ball volume V*c³*r³. -/
theorem peak_from_trace {r c V m A U terminal err localMass : ℝ}
    (hr : 0 < r) (scale : 4*A^2 = m*c)
    (hm : m*(c*r) ≤ terminal) (he : err ≤ A^2*r)
    (ht : terminal ≤ 2*err + 2*localMass)
    (hu : localMass ≤ V*(c*r)^3*U^2) :
    A^2 ≤ V*c^3*(r*U)^2 := by
  apply le_of_mul_le_mul_right _ hr
  linarith only [congrArg (fun x : ℝ => x*r) scale, hm, he, ht, hu]

theorem positive_peak {r A b U : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hU : 0 ≤ U) (hA : 0 < A) (h : A^2 ≤ b^2*(r*U)^2) :
    (A/b)/r ≤ U := by
  rw [div_le_iff₀ hr, div_le_iff₀ hb]
  have hp : 0 ≤ U*r*b := by positivity
  nlinarith [show A^2 ≤ (U*r*b)^2 by convert h using 1; ring]

theorem local_box {c U r B ν : ℝ} (hc : 0 < c) (hn : 0 < ν)
    (h : r*U ≤ B) : (c*r*U/ν)^3 ≤ (c*B/ν)^3 := by
  apply Odd.strictMono_pow (by decide : Odd 3) |>.monotone
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) hn.le

/-- The accuracy bound charges the common mass only once.
q is the common part of all the rows of p. d is a randomized guess. -/
theorem common_part {I B : Type} [Fintype I] [Fintype B] (p d : I → B → ℝ) (q : B → ℝ)
    (row : ∀ i, ∑ b, p i b = 1) (shared : ∀ i b, q b ≤ p i b)
    (rule : ∀ b, ∑ i, d i b = 1) (cap : ∀ i b, d i b ≤ 1) :
    ∑ i, ∑ b, p i b*d i b ≤
      (∑ b, q b) + Fintype.card I * (1 - ∑ b, q b) := by
  have h (i : I) : ∑ b, p i b*d i b ≤ (∑ b, q b*d i b) + (1 - ∑ b, q b) := by
    conv_rhs => rhs; lhs; rw [← row i]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    nlinarith [shared i b, cap i b]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul]
  simp_rw [← mul_sum, rule, mul_one]
  exact le_rfl

/-- Any two codewords which look identical to a given noise channel
cannot both have reliable individual decoders. -/
theorem indistinguishable {I : Type} [Fintype I] (p : I → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {i j : I} (hij : i ≠ j) :
    p i ≤ 1/2 ∨ p j ≤ 1/2 := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
    (fun k _ _ => hn k)
  rw [sum_pair hij, hs] at h
  by_contra! he
  linarith

/-- An arbitrary fixed cap causes chance performance as the row error shrinks. -/
theorem finite_cap {n : ℕ} (hn : 0 < n) {z e : ℝ}
    (h : z ≤ (1-e) + n*(1-(1-e))) :
    z/n ≤ 1/(n:ℝ) + e*(1 - 1/(n:ℝ)) := by
  have hp : (0:ℝ) < n := by positivity
  field_simp
  linarith

/-- Binwise closeness suffices even if the code depends on all the rows. -/
theorem prefix_mass {B : Type} [Fintype B] (q : B → ℝ) (e : ℝ) :
    ∑ b, (q b - e) = ∑ b, q b - Fintype.card B * e := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

theorem overlap_ceiling {n : ℕ} (hn : 0 < n) {s e z q : ℝ}
    (he : 0 ≤ e) (hq : s-e ≤ q) (hz : z ≤ q + n*(1-q)) :
    z/n ≤ 1 - s + s/n + e := by
  have hp : (0:ℝ) < n := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hq)]

/-- Even exact global recovery can coexist with a constant restricted observation. -/
theorem global_recovery {X Y : Type} (f : X ≃ X) (g : X → Y)
    {x y : X} (h : x ≠ y) (same : g (f x) = g (f y)) :
    f.symm (f x) = x ∧ f.symm (f y) = y ∧
      ¬ ∃ d : Y → X, d (g (f x)) = x ∧ d (g (f y)) = y := by
  refine ⟨f.symm_apply_apply x, f.symm_apply_apply y, ?_⟩
  rintro ⟨d, hx, hy⟩
  exact h (hx.symm.trans ((congrArg d same).trans hy))

def prepend (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => f i

/-- Index smaller launch parameters by increasing natural numbers.
Each selected row puts nearly the escaping fraction in its own radial interval.
Both the starting index and the first radius can be arbitrarily large. -/
theorem windows (F : ℕ → ℕ → ℝ) (C : ℕ → ℝ) (s e : ℝ) (he : 0 < e)
    (finite : ∀ r, Tendsto (fun j => F j r) atTop (𝓝 (C r)))
    (bound : ∀ r, C r ≤ s) (full : ∀ j, Tendsto (F j) atTop (𝓝 1))
    (n start base : ℕ) :
    ∃ j r : ℕ → ℕ, r 0 = base ∧ start ≤ j 0 ∧
      ∀ i < n, j i < j (i+1) ∧ r i < r (i+1) ∧
        1-s-2*e ≤ F (j i) (r (i+1)) - F (j i) (r i) := by
  induction n generalizing start base with
  | zero => exact ⟨fun _ => start, fun _ => base, rfl, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, fa⟩ := ((eventually_ge_atTop start).and
      ((finite base).eventually (gt_mem_nhds (show C base < s+e by linarith [bound base])))).exists
    obtain ⟨b, hb, fb⟩ := ((eventually_gt_atTop base).and
      ((full a).eventually (lt_mem_nhds (show 1-e < (1:ℝ) by linarith)))).exists
    obtain ⟨j, r, rb, ja, h⟩ := ih (a+1) b
    refine ⟨prepend a j, prepend base r, rfl, ha, ?_⟩
    rintro (_|i) hi
    · simp only [prepend, rb]
      exact ⟨ja, hb, by linarith only [fa, fb]⟩
    · simpa only [prepend] using h i (Nat.lt_of_succ_lt_succ hi)

/-- Include the surviving core once in the sum of correct classifications. -/
theorem attain {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) {s e core z : ℝ} (he : 0 ≤ e)
    (hc : s-e ≤ core) (hw : ∀ i, 1-s-2*e ≤ w i)
    (hz : core + ∑ i, w i ≤ z) :
    1 - s + s/n - 3*e ≤ z/n := by
  have hp : (0:ℝ) < n := by positivity
  have hs := sum_le_sum (s := univ) (fun i _ => hw i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  nlinarith

end
end CutReadout
