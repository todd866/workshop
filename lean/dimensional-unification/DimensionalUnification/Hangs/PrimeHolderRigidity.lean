import DimensionalUnification.Hangs.FieldCutAreaBound
import DimensionalUnification.Hangs.PrimeMixtures

/-!
# Prime-mode holder rigidity and record-axis rank

Advances Roadmap Win #2 (`PrimeMixtures`): quantifies why competitive coherence favors pure
single-prime holders over multi-prime mixtures, and why a record needs one independent direction
per index of its job.

1. **Parseval purity bound and uniqueness (`parseval_coherence_le_one_and_eq_iff_pure`):**
   for nonnegative weights `w` summing to `1` on a finite support `M`, the time-averaged
   coherence `∑ p ∈ M, (w p)^2` is at most `1`, with equality **iff** a single mode carries
   weight `1` and all others carry weight `0`.
2. **Uniform mixture dephasing floor (`uniform_mixture_dephasing_floor`):**
   a uniform mixture of `k ≥ 2` modes retains coherence `1 / k ≤ 1 / 2`.
3. **Strict purity gap for split holders (`strict_purity_gap_for_split_holder`):**
   if two distinct modes `p, q ∈ M` both hold positive weight, the coherence drops by at least
   `2 * w p * w q`, so `∑ r ∈ M, (w r)^2 ≤ 1 - 2 * w p * w q < 1`.
4. **Additive phase-torus rank (`additive_phase_torus_rank`):**
   for `m` independent phase coordinates with strictly positive variances `v : Fin m → ℝ`,
   total variance is strictly positive and removing any coordinate `j` strictly reduces it.
5. **Pure prime pair returns are disjoint (`pure_prime_pair_return_disjoint`):**
   connecting directly to `PrimeMixtures.no_two_return`, two distinct pure prime holders never
   simultaneously return to the fold phase at `t ≠ 0`.

**What is taken.** Parseval time-average purity `∑ w_p²` of incommensurate log-prime modes and
independent coordinate variances.

**What is not shown.** Dynamical derivation of the selection gain from microscopic substrate
Hamiltonians beyond the abstract coherence-selection model.
-/

namespace DimensionalUnification.Hangs.PrimeHolderRigidity

open DimensionalUnification.PrimePairs DimensionalUnification.PrimeMixtures

/-- Parseval time-averaged self-coherence (purity) of a mode-weight distribution. -/
def purity (M : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ M, (w p) ^ 2

/-- **Purity is at most 1, achieving 1 if and only if the holder is a pure single mode.** -/
theorem parseval_coherence_le_one_and_eq_iff_pure
    (M : Finset ℕ) (w : ℕ → ℝ)
    (hnn : ∀ p ∈ M, 0 ≤ w p) (hsum : ∑ p ∈ M, w p = 1) :
    purity M w ≤ 1 ∧
    (purity M w = 1 ↔ ∃ p ∈ M, w p = 1 ∧ ∀ q ∈ M, q ≠ p → w q = 0) := by
  have hle_one : ∀ p ∈ M, w p ≤ 1 := by
    intro p hp
    calc w p ≤ ∑ q ∈ M, w q := Finset.single_le_sum hnn hp
      _ = 1 := hsum
  have hterm_nonneg : ∀ p ∈ M, 0 ≤ w p - (w p) ^ 2 := by
    intro p hp
    have h0 := hnn p hp
    have h1 := hle_one p hp
    nlinarith
  have hdiff : 1 - purity M w = ∑ p ∈ M, (w p - (w p) ^ 2) := by
    unfold purity
    rw [Finset.sum_sub_distrib, hsum]
  have hle : purity M w ≤ 1 := by
    have : 0 ≤ ∑ p ∈ M, (w p - (w p) ^ 2) := Finset.sum_nonneg hterm_nonneg
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hz : ∑ p ∈ M, (w p - (w p) ^ 2) = 0 := by linarith
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hz
    have hbin : ∀ p ∈ M, w p = 0 ∨ w p = 1 := by
      intro p hp
      have := hpt p hp
      have hfac : w p * (1 - w p) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hex : ∃ p ∈ M, w p ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ p ∈ M, w p = 0 := Finset.sum_eq_zero hall
      linarith
    obtain ⟨p, hpM, hpnz⟩ := hex
    have hp1 : w p = 1 := (hbin p hpM).resolve_left hpnz
    refine ⟨p, hpM, hp1, ?_⟩
    intro q hqM hqp
    have hpair : w p + w q ≤ ∑ r ∈ M, w r := by
      have hsub : ({p, q} : Finset ℕ) ⊆ M := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      calc w p + w q = ∑ r ∈ ({p, q} : Finset ℕ), w r := by rw [Finset.sum_pair hqp.symm]
        _ ≤ ∑ r ∈ M, w r := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => hnn r hr
    linarith [hnn q hqM]
  · rintro ⟨p, hpM, hp1, hother⟩
    unfold purity
    rw [Finset.sum_eq_single p]
    · simp [hp1]
    · intro q hqM hqp
      simp [hother q hqM hqp]
    · intro hnp
      exact absurd hpM hnp

/-- **A uniform mixture of `k ≥ 2` modes loses at least half its time-averaged coherence.** -/
theorem uniform_mixture_dephasing_floor (M : Finset ℕ) (hk : 2 ≤ M.card) :
    let w : ℕ → ℝ := fun _ => (1 : ℝ) / (M.card : ℝ)
    purity M w = 1 / (M.card : ℝ) ∧ purity M w ≤ 1 / 2 := by
  intro w
  have hc_pos : (0 : ℝ) < (M.card : ℝ) := by positivity
  have hc_ge : (2 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hk
  have heq : purity M w = 1 / (M.card : ℝ) := by
    unfold purity
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp [hc_pos.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact one_div_le_one_div_of_le (by norm_num) hc_ge

/-- **Any split holder with two positively weighted modes suffers a strict `2 * w p * w q` gap.** -/
theorem strict_purity_gap_for_split_holder
    (M : Finset ℕ) (w : ℕ → ℝ)
    (hnn : ∀ r ∈ M, 0 ≤ w r) (hsum : ∑ r ∈ M, w r = 1)
    {p q : ℕ} (hp : p ∈ M) (hq : q ∈ M) (hpq : p ≠ q)
    (hwp : 0 < w p) (hwq : 0 < w q) :
    purity M w ≤ 1 - 2 * w p * w q ∧ purity M w < 1 := by
  have hsub : ({p, q} : Finset ℕ) ⊆ M := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hsq_sum : (∑ r ∈ M, w r) ^ 2 =
      purity M w + ∑ r ∈ M, ∑ s ∈ M.erase r, w r * w s := by
    unfold purity
    rw [pow_two, Finset.sum_mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.add_sum_erase M (fun s => w r * w s) hr, pow_two]
  have hoff_ge : 2 * w p * w q ≤ ∑ r ∈ M, ∑ s ∈ M.erase r, w r * w s := by
    have hinner_nn : ∀ r ∈ M, 0 ≤ ∑ s ∈ M.erase r, w r * w s := fun r hr =>
      Finset.sum_nonneg fun s hs => mul_nonneg (hnn r hr) (hnn s (Finset.mem_of_mem_erase hs))
    have hpair_sum :
        (∑ s ∈ M.erase p, w p * w s) + (∑ s ∈ M.erase q, w q * w s) ≤
        ∑ r ∈ M, ∑ s ∈ M.erase r, w r * w s := by
      calc (∑ s ∈ M.erase p, w p * w s) + (∑ s ∈ M.erase q, w q * w s)
          = ∑ r ∈ ({p, q} : Finset ℕ), ∑ s ∈ M.erase r, w r * w s := by
              rw [Finset.sum_pair hpq]
        _ ≤ ∑ r ∈ M, ∑ s ∈ M.erase r, w r * w s :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => hinner_nn r hr
    have h1 : w p * w q ≤ ∑ s ∈ M.erase p, w p * w s :=
      Finset.single_le_sum (fun s hs => mul_nonneg (hnn p hp) (hnn s (Finset.mem_of_mem_erase hs)))
        (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩)
    have h2 : w q * w p ≤ ∑ s ∈ M.erase q, w q * w s :=
      Finset.single_le_sum (fun s hs => mul_nonneg (hnn q hq) (hnn s (Finset.mem_of_mem_erase hs)))
        (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    linarith
  have hbound : purity M w ≤ 1 - 2 * w p * w q := by
    rw [hsum] at hsq_sum
    linarith
  exact ⟨hbound, by nlinarith⟩

/-- **Dropping any independent axis of an `m`-coordinate phase torus strictly lowers variance.** -/
theorem additive_phase_torus_rank {m : ℕ} (v : Fin m → ℝ)
    (hpos : ∀ i : Fin m, 0 < v i) (j : Fin m) :
    0 < ∑ i : Fin m, v i ∧ ∑ i ∈ Finset.univ.erase j, v i < ∑ i : Fin m, v i := by
  have hsplit : v j + ∑ i ∈ Finset.univ.erase j, v i = ∑ i : Fin m, v i :=
    Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, v i :=
    Finset.sum_nonneg fun i _ => (hpos i).le
  exact ⟨by linarith [hpos j], by linarith [hpos j]⟩

/-- **Two distinct pure prime holders never simultaneously return to the fold phase at `t ≠ 0`.** -/
theorem pure_prime_pair_return_disjoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (ht : t ≠ 0)
    (h1 : signal p t = signal 1 t) (h2 : signal q t = signal 1 t) : False :=
  no_two_return hp hq hpq ht h1 h2

end DimensionalUnification.Hangs.PrimeHolderRigidity

#print axioms DimensionalUnification.Hangs.PrimeHolderRigidity.parseval_coherence_le_one_and_eq_iff_pure
#print axioms DimensionalUnification.Hangs.PrimeHolderRigidity.uniform_mixture_dephasing_floor
#print axioms DimensionalUnification.Hangs.PrimeHolderRigidity.strict_purity_gap_for_split_holder
#print axioms DimensionalUnification.Hangs.PrimeHolderRigidity.additive_phase_torus_rank
#print axioms DimensionalUnification.Hangs.PrimeHolderRigidity.pure_prime_pair_return_disjoint
