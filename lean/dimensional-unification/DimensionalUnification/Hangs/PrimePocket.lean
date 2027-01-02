import DimensionalUnification.Hangs.Hysteresis
import Mathlib.NumberTheory.SiegelsLemma

/-!
# Pockets in the prime whole, and what defends them

The whole is a phase for every prime, as in `Whole`. A pocket is a finite set of those modes with some relations held between them. Some of its modes
are lost: their phases could now be anything. The question is whether the modes that are left, with the relations, bring them back. This is
`FixedPrice` for phases that vary continuously, with the locks as the defence.

## Theorems

* `settles`, `settles_finite`: **`m` relations defend a pocket of any size against the loss of any `m` of its modes**, up to finitely many readings.
  The relations are the modes' phases weighted by powers of their own primes (`check`).
* `too_few`: fewer than `m` relations never do, whatever they are. Infinitely many readings are left. So the price is exactly `m`, as in `FixedPrice`.
* `lock_restores`: one lock that takes each mode once brings back any one lost mode **exactly**, whichever it is, however many modes it relates.
  The register it swaps with must have started at a known reading.
* `slow_and_safe`: and there are such locks that drift as slowly as we like, so they need resetting as rarely as we like.
* `slow_is_large`: a slow lock needs reach. The primes on one of its sides multiply to at least one over its rate. That takes many modes or high
  ones, so it says a pocket must be large in this sense, not that it must have many modes.
* `check_drifts`: the relations in `settles` all drift, so each has to be reset.

## Assumed

The prime whole as in `Whole`, that the relations are held when the modes are lost, and that which modes were lost is known.

## Not shown

* That locks can hold the relations `check S j` for `j ≥ 1`. A `Lock` needs a mode with coefficient one, and those have none. So for `m ≥ 2` the
  defence exists as relations, and building it from locks is open. For `m = 1` it is built.
* How many readings are left is bounded (`ways`), and isn't shown to be least.
* How such pockets come about.
-/

namespace DimensionalUnification.PrimePocket

open DimensionalUnification.Whole DimensionalUnification.Hysteresis
open Finsupp

noncomputable section

/-- The `j`-th relation of a pocket: each mode weighted by the `j`-th power of its own prime. -/
def check (S : Finset Nat.Primes) (j : ℕ) : Relation := ∑ p ∈ S, single p ((p.val : ℤ) ^ j)

theorem relPhase_check (S : Finset Nat.Primes) (j : ℕ) (θ : State) :
    relPhase θ (check S j) = ∑ p ∈ S, ((p.val : ℤ) ^ j) • θ p := by
  simp [check, map_sum]

/-- **Every relation of a pocket drifts**, so each has to be reset. -/
theorem check_drifts {S : Finset Nat.Primes} (hS : S.Nonempty) (j : ℕ) : 0 < frequency (check S j) := by
  have h : frequency (check S j) = ∑ p ∈ S, ((p.val : ℤ) ^ j : ℤ) * Real.log (p.val : ℝ) := by
    simp [frequency_eq, check, map_sum, linearCombination_single, zsmul_eq_mul]
  rw [h]
  refine Finset.sum_pos (fun p _ => mul_pos ?_ (Real.log_pos (by exact_mod_cast p.2.one_lt))) hS
  exact_mod_cast pow_pos p.2.pos j

/-- How many ways a lost phase can be read. -/
def ways (L : Finset Nat.Primes) (p : Nat.Primes) : ℤ := ∏ q ∈ L.erase p, ((p.val : ℤ) - q.val)

theorem ways_ne_zero (L : Finset Nat.Primes) (p : Nat.Primes) : ways L p ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun q hq => sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hq ?_
  exact (Subtype.ext (by exact_mod_cast h)).symm

open Polynomial in
/-- **`m` relations bring back any `m` lost phases**, up to a whole number of even steps round the circle. -/
theorem settles {S L : Finset Nat.Primes} (hL : L ⊆ S) {m : ℕ} (hm : L.card ≤ m) {θ φ : State} (hout : ∀ p ∈ S, p ∉ L → θ p = φ p)
    (h : ∀ j < m, relPhase θ (check S j) = relPhase φ (check S j)) {p : Nat.Primes} (hp : p ∈ L) : ways L p • (θ p - φ p) = 0 := by
  have h1 : ∀ j < m, ∑ q ∈ L, ((q.val : ℤ) ^ j) • (θ q - φ q) = 0 := by
    intro j hj
    have h2 := sub_eq_zero.2 (h j hj)
    rw [relPhase_check, relPhase_check, ← Finset.sum_sub_distrib] at h2
    simp_rw [← smul_sub] at h2
    rw [← h2]
    exact Finset.sum_subset hL fun q hq hqL => by rw [hout q hq hqL, sub_self, smul_zero]
  have h3 : ∀ P : ℤ[X], P.natDegree < m → ∑ q ∈ L, P.eval (q.val : ℤ) • (θ q - φ q) = 0 := by
    intro P hP
    simp_rw [Polynomial.eval_eq_sum_range' hP, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.smul_sum, h1 j (Finset.mem_range.1 hj), smul_zero]
  have h4 := h3 (∏ q ∈ L.erase p, (X - C (q.val : ℤ))) (by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hp]
    have := Finset.card_pos.2 ⟨p, hp⟩
    omega)
  rw [Finset.sum_eq_single p] at h4
  · simpa [Polynomial.eval_prod, ways] using h4
  · intro q hq hqp
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hqp, hq⟩) (by simp), zero_smul]
  · exact fun hn => absurd hp hn

/-- **One lost phase comes back exactly**, from the one relation that joins all the modes evenly. -/
theorem one_lost {S : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∈ S) {θ φ : State} (hout : ∀ q ∈ S, q ≠ p → θ q = φ q)
    (h : relPhase θ (check S 0) = relPhase φ (check S 0)) : θ p = φ p := by
  have := settles (L := {p}) (Finset.singleton_subset_iff.2 hp) (m := 1) (by simp) (fun q hq hn => hout q hq (by simpa using hn))
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact h) (Finset.mem_singleton_self p)
  exact sub_eq_zero.1 (by simpa [ways] using this)

/-- What the lost phases could have been: every state that agrees outside `L` and in the relations `k`, seen on `L`. -/
def readings {r : ℕ} (k : Fin r → Relation) (S L : Finset Nat.Primes) (θ : State) : Set (L → ModePhase) :=
  {x | ∃ φ : State, (∀ p ∈ S, p ∉ L → φ p = θ p) ∧ (∀ j, relPhase φ (k j) = relPhase θ (k j)) ∧ ∀ p : L, φ p = x p}

/-- So only finitely many readings are left. -/
theorem settles_finite {S L : Finset Nat.Primes} (hL : L ⊆ S) {m : ℕ} (hm : L.card ≤ m) (θ : State) :
    (readings (fun j : Fin m => check S j) S L θ).Finite := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 : ∀ p : L, {x : ModePhase | ways L p • (x - θ p) = 0}.Finite := by
    intro p
    have h := AddCircle.finite_torsion (2 * Real.pi) (Int.natAbs_pos.2 (ways_ne_zero L p))
    refine (h.image fun u => u + θ p).subset fun x hx => ⟨x - θ p, ?_, by simp⟩
    change (ways L p).natAbs • (x - θ p) = 0
    rcases Int.natAbs_eq (ways L p) with h' | h'
    · have hx' : ways L p • (x - θ p) = 0 := hx
      rw [h', natCast_zsmul] at hx'
      exact hx'
    · have hx' : ways L p • (x - θ p) = 0 := hx
      rw [h', neg_smul, neg_eq_zero, natCast_zsmul] at hx'
      exact hx'
  refine (Set.Finite.pi fun p => h1 p).subset ?_
  rintro x ⟨φ, hout, h, hx⟩ p -
  change ways L p • (x p - θ p) = 0
  rw [← hx p]
  exact settles hL hm hout (fun j hj => h ⟨j, hj⟩) p.2

/-- **Fewer relations never do.** With `r < m` relations, of any kind, some of the phases in any `m` lost modes stay open: there are infinitely many
readings. -/
theorem too_few {r : ℕ} (k : Fin r → Relation) (S : Finset Nat.Primes) {L : Finset Nat.Primes} (hr : r < L.card) (θ : State) :
    (readings k S L θ).Infinite := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨v, hv0, hv⟩ : ∃ v : L → ℤ, v ≠ 0 ∧ ∀ j, ∑ p : L, k j p * v p = 0 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · obtain ⟨p, hp⟩ := Finset.card_pos.1 hr
      exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨p, hp⟩), fun j => j.elim0⟩
    · obtain ⟨v, h0, h1, -⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of fun (j : Fin r) (p : L) => k j p) (by simpa using hr) (by simpa using hr0)
      exact ⟨v, h0, fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun h1 j⟩
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hv0
  have hp₀' : (v p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀
  let δ : ℝ → State := fun s p => if hp : p ∈ L then ((s / v p₀ * v ⟨p, hp⟩ : ℝ) : ModePhase) else 0
  have hδ : ∀ s j, relPhase (δ s) (k j) = 0 := by
    intro s j
    have h1 : relPhase (δ s) (k j) = ∑ p : L, k j p • ((s / v p₀ * v p : ℝ) : ModePhase) := by
      rw [relPhase, linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_union_left : _ ⊆ (k j).support ∪ L) _ (by simp),
        ← Finset.sum_subset (Finset.subset_union_right : L ⊆ (k j).support ∪ L) fun p _ hp => by simp [δ, hp], ← Finset.sum_coe_sort L]
      exact Finset.sum_congr rfl fun p _ => by simp [δ]
    have h2 : ∑ p : L, k j p • ((s / v p₀ * v p : ℝ) : ModePhase) = ((s / v p₀ * ((∑ p : L, k j p * v p : ℤ) : ℝ) : ℝ) : ModePhase) := by
      have h3 : ∀ p : L, k j p • ((s / v p₀ * v p : ℝ) : ModePhase) = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) (s / v p₀ * (k j p * v p)) := by
        intro p
        rw [show s / v p₀ * ((k j p : ℝ) * v p) = k j p • (s / v p₀ * v p) by rw [zsmul_eq_mul]; ring, map_zsmul]
        rfl
      simp_rw [h3]
      rw [← map_sum, ← Finset.mul_sum]
      push_cast
      rfl
    rw [h1, h2, hv j]
    simp
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) (f := fun s p => (θ + δ s) p) ?_ ?_ (Set.Ico_infinite (by linarith [Real.two_pi_pos]))
  · intro s hs t ht h
    have h1 := congrFun h p₀
    simp only [Pi.add_apply, δ, p₀.2, dite_true, Subtype.coe_eta, div_mul_cancel₀ _ hp₀', add_right_inj] at h1
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).1 h1
  · intro s _
    exact ⟨θ + δ s, fun p _ hp => by simp [δ, hp], fun j => by rw [relPhase_add, hδ, add_zero], fun p => rfl⟩

/-! ## One lock -/

theorem back_of_unit {k : Relation} {p : Nat.Primes} (hp : k p = 1 ∨ k p = -1) {θ φ : State}
    (hout : ∀ q ∈ k.support, q ≠ p → θ q = φ q) (h : relPhase θ k = relPhase φ k) : θ p = φ p := by
  have hs : p ∈ k.support := by
    rw [Finsupp.mem_support_iff]; rcases hp with h | h <;> rw [h] <;> decide
  rw [relPhase_eq, relPhase_eq, ← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hs,
    Finset.sum_congr rfl fun q hq => by rw [hout q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)], add_left_inj] at h
  rcases hp with h' | h' <;> simpa [h'] using h

/-- **One lock defends the modes it relates, however many, against the loss of any one.** A lock swaps its relation with a register `L.r`. Start
two states with the same reading in the register. If after the lock all the related modes but one agree, then so does that one. -/
theorem lock_restores (L : Lock) (hk : ∃ A B, L.k = against A B) {θ φ : State} (hr : θ L.r = φ L.r) {p : Nat.Primes} (hp : p ∈ L.k.support)
    (hout : ∀ q ∈ L.k.support, q ≠ p → L.act θ q = L.act φ q) : L.act θ p = L.act φ p := by
  obtain ⟨A, B, hk⟩ := hk
  have h1 : L.k p = 1 ∨ L.k p = -1 := by
    have h0 := Finsupp.mem_support_iff.1 hp
    rw [hk, against_apply] at h0 ⊢
    split_ifs at h0 ⊢ <;> simp_all
  exact back_of_unit h1 hout (by rw [L.held, L.held, hr])

/-- **Defence can be as slow to fade as we like.** For any rate there is one lock that drifts no faster and brings back any one lost mode. -/
theorem slow_and_safe {δ : ℝ} (hδ : 0 < δ) : ∃ L : Lock, |frequency L.k| ≤ δ ∧ ∀ θ φ : State, θ L.r = φ L.r → ∀ p ∈ L.k.support,
    (∀ q ∈ L.k.support, q ≠ p → L.act θ q = L.act φ q) → L.act θ p = L.act φ p := by
  obtain ⟨L, hk, h⟩ := slow_relation hδ
  exact ⟨L, h, fun _ _ hr _ hp hout => lock_restores L hk hr hp hout⟩

/-- The price of a slow lock is reach: to drift no faster than `δ`, the primes on one of its sides must multiply to at least `1 / δ`. -/
theorem slow_is_large {A B : Finset Nat.Primes} {N : ℕ} (hA : ∏ p ∈ A, p.val ≤ N) (hB : ∏ p ∈ B, p.val ≤ N) (h : against A B ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hs : |frequency (against A B)| ≤ δ) : 1 / δ ≤ N := by
  rw [div_le_iff₀ hδ]
  have h1 := drift_lower_bound hA hB h
  have h2 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N)
  linarith [mul_comm δ (N : ℝ)]

end

end DimensionalUnification.PrimePocket

#print axioms DimensionalUnification.PrimePocket.check_drifts
#print axioms DimensionalUnification.PrimePocket.settles
#print axioms DimensionalUnification.PrimePocket.one_lost
#print axioms DimensionalUnification.PrimePocket.settles_finite
#print axioms DimensionalUnification.PrimePocket.too_few
#print axioms DimensionalUnification.PrimePocket.lock_restores
#print axioms DimensionalUnification.PrimePocket.slow_and_safe
#print axioms DimensionalUnification.PrimePocket.slow_is_large
