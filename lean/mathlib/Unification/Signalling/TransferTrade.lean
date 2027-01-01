import Unification.Signalling.TransferIncentives

/-! Two users exchange one exclusive cue each. -/
namespace Unification.Signalling.TransferTrade
open TransferIncentives

-- Other-user counts for pairs involving the mover's exclusive retained cues.
def change (b : Nat) (old new : List Nat) : Int :=
  (alarms b new : Int) - alarms b old

def spillChange (b : Nat) (old new : List Nat) : Int :=
  (excess b (new.map Nat.succ) : Int) + excess b old -
  excess b (old.map Nat.succ) - excess b new

theorem marginal (b : Nat) (old new : List Nat) :
    change b old new = spillChange b old new := by
  unfold change spillChange
  rw [joinCost, joinCost]
  omega

-- shift includes ordinary wait and the alarms on retained common cues.
-- The two traders exchange these costs exactly.
theorem joint (b : Nat) (ua ub vb va : List Nat) (price shift : Int) :
    (shift + price * change b ua ub) + (-shift + price * change b vb va) =
    price * (spillChange b ua ub + spillChange b vb va) := by
  rw [marginal, marginal, Int.mul_add]
  omega

-- The extra unilateral alarm arises precisely at capacity.
theorem cliff (b : Nat) (xs : List Nat) :
    alarms b (xs.map Nat.succ) = alarms b xs +
      (xs.filter fun x => decide (x+1 = b)).length := by
  induction xs with
  | nil => simp [alarms]
  | cons x xs ih =>
    unfold alarms at *
    simp only [List.map_cons, List.filter_cons]
    split <;> split <;> split <;> simp_all <;> omega

-- d and e are cost changes. Positive t is paid by the first participant.
theorem compensate (d e : Int) :
    (∃ t : Int, d+t ≤ 0 ∧ e-t ≤ 0 ∧ (d+t < 0 ∨ e-t < 0)) ↔ d+e < 0 := by
  constructor
  · rintro ⟨t,h,k,s⟩
    omega
  · intro h
    exact ⟨e, by omega⟩

theorem bothGain (d e : Int) :
    (∃ t : Int, d+t < 0 ∧ e-t < 0) ↔ d+e ≤ -2 := by
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨e+1, by omega⟩

theorem fee (d e f : Int) :
    (∃ t : Int, d+t+f ≤ 0 ∧ e-t ≤ 0) ↔ d+e+f ≤ 0 := by
  constructor
  · rintro ⟨t,h,k⟩
    omega
  · intro h
    exact ⟨e, by omega⟩

-- Actual delay charges all users of an overloaded cue pair.
def charged (b : Nat) (xs : List Nat) :=
  (xs.map fun x => if b < x then x else 0).sum

theorem social (b : Nat) (xs : List Nat) :
    charged b xs = excess b xs + b * alarms (b+1) xs := by
  induction xs with
  | nil => simp [charged,excess,alarms]
  | cons x xs ih =>
    unfold charged excess alarms at *
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : b < x
    · rw [ite_eq_left h, List.filter_cons_of_pos (by simp [show b+1 ≤ x by omega]),
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · rw [ite_eq_right h, List.filter_cons_of_neg (by simp [show ¬ b+1 ≤ x by omega])]
      omega

end Unification.Signalling.TransferTrade
