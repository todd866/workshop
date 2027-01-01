import Unification.Signalling.TransferCongestion

/-! Two distinct cues before recovery. Certificates for congestion and diversity. -/
namespace Unification.Signalling.TransferRecovery
open TransferCongestion

theorem necessary (hits : List Int) (n : hits.length = 6670)
    (s : hits.sum = 115*1653) (nonneg : ∀ a ∈ hits, 0 ≤ a) :
    ∃ a ∈ hits, 29 ≤ a := by
  apply Classical.byContradiction
  intro no
  have b := bounds hits 0 28 (by
    intro a ha
    have := nonneg a ha
    have neg : ¬ 29 ≤ a := fun h => no ⟨a, ha, h⟩
    omega)
  rw [n,s] at b
  omega

theorem fresh (choices used : List Nat) (n : choices.length = 58)
    (d : choices.Nodup) (few : used.length < 57) :
    ∃ i ∈ choices, i ∉ used := witness choices used d (by omega)

-- Retained users are a subset of the original cue. Count those outside the anchor.
theorem partition (xs anchor : List Nat) :
    (xs.filter fun i => decide (i ∈ anchor)).length +
    (xs.filter fun i => decide (i ∉ anchor)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp at ih
    by_cases h : x ∈ anchor <;> simp [h] <;> omega

theorem outside (kept original anchor : List Nat) (sub : kept ⊆ original)
    (d : kept.Nodup) (n : original.length = 58)
    (common : 29 ≤ (original.filter fun i => decide (i ∈ anchor)).length) :
    (kept.filter fun i => decide (i ∉ anchor)).length ≤ 29 := by
  have z := partition original anchor
  have sz : (original.filter fun i => decide (i ∉ anchor)).length ≤ 29 := by omega
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,hi,no⟩ := witness (kept.filter fun i => decide (i ∉ anchor))
    (original.filter fun i => decide (i ∉ anchor)) (d.filter _) (by omega)
  simp only [List.mem_filter] at hi no
  exact no ⟨sub hi.1, hi.2⟩

-- For one schedule's 58 cues, x counts how many each other user attends.
-- A user with that exact schedule contributes 58*57 to doubled collisions.
theorem tangent (xs : List Int) :
    56*xs.sum ≤ potential xs + 812*(xs.length : Int) := by
  induction xs with
  | nil => simp [potential]
  | cons x xs ih =>
    have a : 56*x ≤ pairs x + 812 := by
      unfold pairs
      by_cases h : x ≤ 28
      · have := Int.mul_nonneg (show 0 ≤ 28-x by omega) (show 0 ≤ 29-x by omega)
        grind
      · have := Int.mul_nonneg (show 0 ≤ x-28 by omega) (show 0 ≤ x-29 by omega)
        grind
    unfold potential at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    omega

theorem copies (k : Int) (others : List Int)
    (population : k + (others.length : Int) = 115)
    (busy : 58*k + others.sum ≥ 58*57)
    (cap : 58*57*k + potential others ≤ 58*57*29) : k ≤ 4 := by
  have := tangent others
  omega

-- Equal counts ordered user pairs with identical schedules, including self.
theorem equalBound (equal : Int) (other : List Int)
    (population : equal + (other.length : Int) = 115*115)
    (busy : 58*equal + other.sum = 58*(57*57+58*58))
    (cap : 58*57*equal + potential other ≤ 115*58*57*29) : equal ≤ 327 := by
  have := tangent other
  omega

theorem classes (counts : List Int) (n : counts.sum = 115)
    (eqBound : potential counts + counts.sum ≤ 327) : 42 ≤ counts.length := by
  suffices 4*counts.sum ≤ potential counts + 6*(counts.length : Int) by omega
  clear n eqBound
  induction counts with
  | nil => simp [potential]
  | cons x xs ih =>
    have a : 4*x ≤ pairs x + 6 := by
      unfold pairs
      by_cases h : x ≤ 2
      · have := Int.mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 3-x by omega)
        grind
      · have := Int.mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x-3 by omega)
        grind
    unfold potential at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    omega

end Unification.Signalling.TransferRecovery
