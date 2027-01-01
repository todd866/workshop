import Mathlib

/-! A conditional readout consequence of the jet and local separation
assumptions in TIDAL_BRANCH.md. No field equations are assumed by Lean. -/
namespace TidalBranch
open Set Filter Topology
noncomputable section

def Fits (f y e : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 w, |f t - y t| ≤ e t

/-- The time interval may depend on the branch. Countably many standard
windows suffice to obtain a single interval for uncountably many branches. -/
theorem common_trace {ι : Type*} [Uncountable ι] (f : ι → ℝ → ℝ) (y e : ℝ → ℝ)
    (h : ∀ i, ∃ w > 0, Fits (f i) y e w) :
    ∃ w > 0, ¬ {i | Fits (f i) y e w}.Countable := by
  by_contra! hall
  let s (n : ℕ) := {i | Fits (f i) y e (1 / ((n : ℝ) + 1))}
  have hc : (⋃ n, s n).Countable :=
    countable_iUnion fun n => hall _ (by positivity)
  apply (not_countable_univ (α := ι))
  apply hc.mono
  intro i _
  obtain ⟨w, hw, hi⟩ := h i
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw
  exact mem_iUnion.mpr ⟨n, fun t ht => hi t ⟨ht.1, ht.2.trans hn⟩⟩

/-- The jets are computed on a common open neighbourhood of the crossing. -/
theorem same_polynomial (f g : ℝ → ℝ) (s : Set ℝ)
    (jet : ∀ n, iteratedDerivWithin n f s 0 = iteratedDerivWithin n g s 0)
    (m : ℕ) (t : ℝ) :
    taylorWithinEval f m s 0 t = taylorWithinEval g m s 0 t := by
  induction m with
  | zero => simpa using jet 0
  | succ m ih => rw [taylorWithinEval_succ, taylorWithinEval_succ, ih, jet]

/-- The same Taylor polynomial is an admissible record for uncountably
many futures. Only smoothness through the chosen finite order is used. -/
theorem uncountable_ambiguity {ι : Type*} [Uncountable ι] (f : ι → ℝ → ℝ)
    (ref : ι) (m : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (smooth : ∀ i, ContDiffOn ℝ m (f i) (Ioo (-r) r))
    (jet : ∀ i n, iteratedDerivWithin n (f i) (Ioo (-r) r) 0 =
        iteratedDerivWithin n (f ref) (Ioo (-r) r) 0) :
    ∃ d > 0, ¬ {i | Fits (f i) (taylorWithinEval (f ref) m (Ioo (-r) r) 0)
      (fun t => c * t^m) d}.Countable := by
  apply common_trace
  intro i
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have h := (taylor_isLittleO (convex_Ioo _ _) h0 (smooth i)).def hc
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0)] at h
  obtain ⟨d, hd, hsub⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d, hd, ?_⟩
  intro t ht
  have hdist : dist t 0 < d := by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have htay := hsub hdist
  rw [← same_polynomial _ _ _ (jet i) m t]
  simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le m)] using htay

/-- Even a decoder that reads the whole continuous trace cannot guarantee
the right branch on a common ambiguous record. -/
theorem no_decoder {ι : Type*} (f : ι → ℝ → ℝ) (y e : ℝ → ℝ) (w : ℝ)
    (h : ¬ {i | Fits (f i) y e w}.Countable) (decode : (ℝ → ℝ) → ι) :
    ∃ i, Fits (f i) y e w ∧ decode y ≠ i := by
  by_contra! hfail
  apply h
  exact (countable_singleton (decode y)).mono fun i hi => (hfail i hi).symm

/-- Exact readings have the opposite property for any finite shortlist.
Only local separation in a punctured neighbourhood of each positive time
is needed. No uniform gap is claimed. -/
theorem exact_shortlist {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) {d : ℝ}
    (hd : 0 < d)
    (h : ∀ i j, i ≠ j → ∀ t ∈ Ioo 0 d, ∀ᶠ s in 𝓝[≠] t, f i s ≠ f j s) :
    ∃ s ∈ Ioo 0 d, Function.Injective (fun i => f i s) := by
  obtain ⟨t, ht, ht'⟩ := exists_between hd
  have hsep : ∀ᶠ s in 𝓝[≠] t, ∀ i j, i ≠ j → f i s ≠ f j s := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => False.elim (hn he)
    · exact (h i j he t ⟨ht,ht'⟩).mono fun _ hs _ => hs
  have hi : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo 0 d :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht ht')
  obtain ⟨s, hs, hs'⟩ := (hi.and hsep).exists
  exact ⟨s, hs, fun i j he => by_contra fun hn => hs' i j hn he⟩

end
end TidalBranch
