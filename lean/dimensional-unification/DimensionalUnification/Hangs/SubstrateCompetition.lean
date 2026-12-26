import DimensionalUnification.Hangs.Hysteresis
import DimensionalUnification.Hangs.ReversibleCycleUpkeep

/-!
# Competition among programs for reversible substrate (Premise 29)

Premise 29 (author, 22 December 2026) highlights "the evolutionary dynamics of oscillatory programs
trying to get as much reversible substrate, infinite dimensional substrate as they can."

This file formalises the exact scarcity and advantage theorems for programs sharing the prime whole:

* `reused_storage_corrupts`: if a second writer shifts a lock's storage mode `L.r` by any `b ≠ 0`,
  releasing `L` fails to recover the stored relation (`relPhase (L.act (D (L.act θ))) L.k ≠ relPhase θ L.k`).
  Storage modes are therefore exclusive resources inside any finite pool.
* `finite_pool_zero_sum`: pairwise-disjoint storage allocations `R : Fin k → Finset Nat.Primes`
  inside a finite pool `U` satisfy `∑ i, (R i).card ≤ U.card`. If `U` is saturated and one program
  expands its allocation strictly, the remaining programs strictly lose modes.
* `collective_lock_beats_any_upkeep_rate`: for any positive rate `ρ > 0` and tolerance `w > 0`,
  there exists a collective prime-mode lock `against A B` whose drift-induced re-lock rate is at
  most `ρ`; in particular, every bounded-size low-dimensional lock is strictly beaten by a larger
  collective lock (`ReversibleCycleUpkeep.anchor_relock_rate_lower_bound` vs `Hysteresis.slow_relation`).
* `infinite_whole_escapes_zero_sum`: for any finite claimed pool `U`, the infinite prime whole
  supplies infinitely many fresh unclaimed modes (`Hysteresis.always_room`), so zero-sum crowding
  is strictly local to a finite pool.

**What is taken.** Exclusive use of storage mode `L.r` per active lock, and drift-induced re-lock
rate `|frequency L.k| / w` for tolerance window `w > 0`.

**What is not shown.** Payoff functions or replicator dynamics over competing programs; how a
program discovers and acquires fresh unclaimed prime modes.
-/

namespace DimensionalUnification.Hangs.SubstrateCompetition

open DimensionalUnification.Whole DimensionalUnification.Hysteresis
open DimensionalUnification.Hangs.ReversibleCycleUpkeep

noncomputable section

/-- **Shared storage corrupts an active lock.** Any intermediate map `D` shifting `L.r` by a
nonzero phase `b ≠ 0` prevents `L` from recovering the original relation value. -/
theorem reused_storage_corrupts (L : Lock) {D : State → State} {b : ModePhase}
    (hb : b ≠ 0) (hD : ∀ θ, D θ L.r = θ L.r + b) (θ : State) :
    relPhase (L.act (D (L.act θ))) L.k ≠ relPhase θ L.k := by
  rw [L.reused_mode_fails hD θ]
  intro heq
  exact hb (by simpa using congrArg (fun x => x - relPhase θ L.k) heq)

/-- **Zero-sum crowding inside any finite pool.** Pairwise-disjoint storage allocations `R i ⊆ U`
sum to at most `U.card`; if `U` is saturated and program `i₀` gains modes, all other programs
collectively lose strictly many modes. -/
theorem finite_pool_zero_sum {k : ℕ} (U : Finset Nat.Primes)
    (R R' : Fin k → Finset Nat.Primes)
    (hsub : ∀ i, R i ⊆ U)
    (hdisj : Pairwise fun i j => Disjoint (R i) (R j))
    (hsub' : ∀ i, R' i ⊆ U)
    (hdisj' : Pairwise fun i j => Disjoint (R' i) (R' j)) :
    (∑ i : Fin k, (R i).card ≤ U.card) ∧
    (∀ (i₀ : Fin k), ∑ i : Fin k, (R i).card = U.card →
      (R i₀).card < (R' i₀).card →
      ∑ i ∈ Finset.univ.erase i₀, (R' i).card < ∑ i ∈ Finset.univ.erase i₀, (R i).card) := by
  have hle : ∀ (Q : Fin k → Finset Nat.Primes),
      (∀ i, Q i ⊆ U) → (Pairwise fun i j => Disjoint (Q i) (Q j)) →
      ∑ i : Fin k, (Q i).card ≤ U.card := by
    intro Q hQsub hQdisj
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) Q := by
      intro i _ j _ hij
      exact hQdisj hij
    calc
      ∑ i : Fin k, (Q i).card = ((Finset.univ : Finset (Fin k)).biUnion Q).card :=
          (Finset.card_biUnion hpd).symm
      _ ≤ U.card := Finset.card_le_card fun x hx => by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
          exact hQsub i hi
  refine ⟨hle R hsub hdisj, fun i₀ hsat hgain => ?_⟩
  have htot' : ∑ i : Fin k, (R' i).card ≤ U.card := hle R' hsub' hdisj'
  have hs1 := Finset.add_sum_erase Finset.univ (fun i => (R i).card) (Finset.mem_univ i₀)
  have hs2 := Finset.add_sum_erase Finset.univ (fun i => (R' i).card) (Finset.mem_univ i₀)
  omega

/-- **Collective locks beat any finite upkeep rate.** For any positive target rate `ρ` and window
`w`, some collective prime lock `against A B` runs at re-lock rate `≤ ρ`; hence every bounded-size
low-dimensional lock is strictly outperformed by a collective lock. -/
theorem collective_lock_beats_any_upkeep_rate {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) :
    (∃ L : Lock, (∃ A B, L.k = against A B) ∧ |frequency L.k| / w ≤ ρ) ∧
    (∀ {A₀ B₀ : Finset Nat.Primes} {N : ℕ}, 0 < N →
      ∏ p ∈ A₀, p.val ≤ N → ∏ p ∈ B₀, p.val ≤ N → against A₀ B₀ ≠ 0 →
      ∃ L : Lock, (∃ A B, L.k = against A B) ∧
        |frequency L.k| / w < |frequency (against A₀ B₀)| / w) := by
  have htarget : ∀ ε : ℝ, 0 < ε → ∃ L : Lock, (∃ A B, L.k = against A B) ∧
      |frequency L.k| / w ≤ ε := by
    intro ε hε
    obtain ⟨L, hAB, hfreq⟩ := slow_relation (mul_pos hε hw)
    refine ⟨L, hAB, ?_⟩
    exact (div_le_iff₀ hw).mpr hfreq
  refine ⟨htarget ρ hρ, fun {A₀ B₀ N} hN hA hB hne => ?_⟩
  have hlb := anchor_relock_rate_lower_bound hN hw hA hB hne
  have hhalf : 0 < 1 / (2 * ((N : ℝ) * w)) := by
    have hpos : 0 < (N : ℝ) * w := mul_pos (Nat.cast_pos.mpr hN) hw
    positivity
  obtain ⟨L, hAB, hrate⟩ := htarget (1 / (2 * ((N : ℝ) * w))) hhalf
  refine ⟨L, hAB, ?_⟩
  have hlt : 1 / (2 * ((N : ℝ) * w)) < 1 / ((N : ℝ) * w) := by
    have hpos : 0 < (N : ℝ) * w := mul_pos (Nat.cast_pos.mpr hN) hw
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  exact lt_of_le_of_lt hrate (lt_of_lt_of_le hlt hlb.2)

/-- **The infinite whole escapes finite zero-sum crowding.** Past any finite pool `U` claimed by
competing programs, infinitely many distinct unclaimed prime modes remain available. -/
theorem infinite_whole_escapes_zero_sum (U : Finset Nat.Primes) :
    ∃ f : ℕ → Nat.Primes, Function.Injective f ∧ ∀ n, f n ∉ U :=
  always_room U

end

end DimensionalUnification.Hangs.SubstrateCompetition

#print axioms DimensionalUnification.Hangs.SubstrateCompetition.reused_storage_corrupts
#print axioms DimensionalUnification.Hangs.SubstrateCompetition.finite_pool_zero_sum
#print axioms DimensionalUnification.Hangs.SubstrateCompetition.collective_lock_beats_any_upkeep_rate
#print axioms DimensionalUnification.Hangs.SubstrateCompetition.infinite_whole_escapes_zero_sum
