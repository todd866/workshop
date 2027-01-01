import Unification.Signalling.TransferTrade

/-! A local test for the backup delay imposed on other users. -/
namespace Unification.Signalling.TransferPivotal
open TransferIncentives TransferTrade

-- x is the number of other users on a pair before joining.
def pivotal (b : Nat) (xs : List Nat) :=
  (xs.filter fun x => decide (x = b)).length

theorem newlyBusy (b : Nat) (xs : List Nat) :
    alarms (b+1) (xs.map Nat.succ) = alarms (b+1) xs + pivotal b xs := by
  rw [cliff]
  simp [pivotal]

theorem join (b : Nat) (xs : List Nat) :
    charged b (xs.map Nat.succ) =
    charged b xs + alarms b xs + b * pivotal b xs := by
  rw [social, social, joinCost, newlyBusy, Nat.mul_add]
  omega

-- The local delay plus a fee for each crossed threshold.
def difference (b : Nat) (old new : List Nat) : Int :=
  (pivotal b new : Int) - pivotal b old

theorem price (b : Nat) (old new : List Nat) :
    (charged b (new.map Nat.succ) : Int) + charged b old -
      charged b (old.map Nat.succ) - charged b new =
    change b old new + b * difference b old new := by
  rw [join, join]
  unfold change difference
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_sub]
  omega

-- Costs on retained common cues exchange owners without changing the loads.
theorem exchange (b : Nat) (ua ub vb va : List Nat) (shift : Int) :
    (charged b (ub.map Nat.succ) : Int) + charged b ua -
      charged b (ua.map Nat.succ) - charged b ub +
    ((charged b (va.map Nat.succ) : Int) + charged b vb -
      charged b (vb.map Nat.succ) - charged b va) =
    (shift + change b ua ub) + (-shift + change b vb va) +
      b * (difference b ua ub + difference b vb va) := by
  rw [price, price, Int.mul_add]
  omega

-- The exact price is forced even for a single saturated pair.
theorem forced (b fee : Nat)
    (all : ∀ xs, charged b (xs.map Nat.succ) =
      charged b xs + alarms b xs + fee * pivotal b xs) : fee = b := by
  have h := all [b]
  rw [join] at h
  simpa [pivotal] using h.symm

-- An ordinary alarm alone cannot tell saturation from pre-existing overload.
theorem blind (b : Nat) (pos : 0 < b) :
    alarms b [b] = alarms b [b+1] ∧
    charged b [b+1] - charged b [b] ≠ charged b [b+2] - charged b [b+1] := by
  simp [alarms, charged]
  omega

end Unification.Signalling.TransferPivotal
