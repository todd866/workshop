import Unification.Signalling.TransferRecovery

/-! A private change in waiting and backup delays gives an exact potential. -/
namespace Unification.Signalling.TransferIncentives
open TransferCongestion

-- Each entry counts OTHER users of a pair that this family might request.
def alarms (b : Nat) (xs : List Nat) : Nat :=
  (xs.filter fun x => decide (b ≤ x)).length

def excess (b : Nat) (xs : List Nat) : Nat :=
  (xs.map fun x => x-b).sum

theorem joinCost (b : Nat) (xs : List Nat) :
    excess b (xs.map Nat.succ) = excess b xs + alarms b xs := by
  induction xs with
  | nil => simp [alarms, excess]
  | cons x xs ih =>
    unfold alarms excess at *
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : b ≤ x
    · rw [List.filter_cons_of_pos (by simp [h]), List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simp [h])]
      omega

-- The two sets of changed pairs are disjoint. Unchanged terms cancel.
theorem swap (b : Nat) (old new : List Nat) (a c price : Int) (rest : List Int) :
    potential (a :: c :: rest) +
      2*price*((excess b (old.map Nat.succ) : Int) + excess b new) =
    potential ((a-1) :: (c+1) :: rest) +
      2*price*((excess b old : Int) + excess b (new.map Nat.succ)) +
      2*((a-1 + price*alarms b old) - (c + price*alarms b new)) := by
  rw [saving, joinCost, joinCost]
  simp only [Int.natCast_add]
  grind

theorem optimum (xs : List Int) (n : xs.length = 116) (s : xs.sum = 6670)
    (price spill : Int) (hp : 0 < price) (hs : 0 ≤ spill) :
    potential xs + 2*price*spill ≤ 2*188442 ↔
    potential xs = 2*188442 ∧ spill = 0 := by
  have h := lower xs
  rw [n,s] at h
  constructor
  · intro a
    by_cases hz : spill = 0
    · exact ⟨by simp [hz] at a; omega, hz⟩
    · have := Int.mul_pos (show 0 < 2*price by omega) (show 0 < spill by omega)
      omega
  · rintro ⟨p,rfl⟩
    simp [p]

-- An uphill proposal of size d is accepted with probability 1/q^d.
-- With weights 1/q^score, clear denominators in the two directed flows.
theorem balance (q low high d : Nat) (h : high = low+d) :
    q^high = q^low * q^d := by rw [h, Nat.pow_add]

-- A unit score gap costs a factor of at least q.
theorem gap (q best other : Nat) (hq : 1 ≤ q) (h : best < other) :
    q^best * q ≤ q^other := by
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right hq h

end Unification.Signalling.TransferIncentives
