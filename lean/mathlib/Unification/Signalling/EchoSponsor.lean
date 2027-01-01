import Unification.Signalling.EchoGates

/-! A unilateral second slot. Either participant can supply it. Both pay
their own commitments, including duplicates. Lower loss is better. -/
namespace Unification.Signalling.EchoSponsor
open EchoGates

-- Scale by a common population denominator d. x is the mass offering
-- the upgrade. c is the fee times d in the same error units.
def copy (d x : Int) := (d-x)*copyLoss 1 0 + x*copyLoss 1 5
def reset (d x : Int) := (d-x)*resetLoss 1 0 + x*resetLoss 1 5
def offer (d c : Int) := d*resetLoss 1 5 + c
def payCopy (d c : Int) := d*copyLoss 1 5 + c

theorem dominance (d c : Int) (hd : 0 < d) : offer d c < payCopy d c := by
  unfold offer payCopy resetLoss copyLoss
  omega

-- Starting with all nonpaying copiers, can a joint change help even
-- when neither edit alone is strictly favoured?
theorem barrier (d c : Int) (hd : 0 < d) :
    (copy d 0 ≤ payCopy d c ∧ copy d 0 ≤ reset d 0 ∧ offer d c < copy d 0) ↔
      778567680*d ≤ c ∧ c < 1022633676*d := by
  unfold copy payCopy reset offer copyLoss resetLoss
  omega

theorem no_monopoly (d c : Int) (hc : 0 < c) : reset d d < offer d c := by
  unfold reset offer
  simp
  omega

theorem change (d x : Int) :
    reset d x < copy d x ↔ 225605619*d < 469671615*x := by
  unfold reset copy resetLoss copyLoss
  omega

def passive (d x : Int) := min (copy d x) (reset d x)

-- One crossing of the lower envelope. The sign points towards it
-- for any mass adjustment favouring the cheaper class.
theorem restoring (d c x y : Int) (tie : passive d x = offer d c) :
    (y < x → offer d c < passive d y) ∧
    (x < y → passive d y < offer d c) := by
  unfold passive at *
  unfold copy reset copyLoss resetLoss at *
  omega

private theorem left (a b c : Int) :
    (min a b = c ∧ min a b = a) ↔ (a = c ∧ a ≤ b) := by omega

private theorem right (a b c : Int) :
    (min a b = c ∧ min a b = b) ↔ (b = c ∧ b ≤ a) := by omega

theorem copy_branch (d c x : Int) :
    (passive d x = offer d c ∧ passive d x = copy d x) ↔
    (778567680*x = 1022633676*d-c ∧ 469671615*x ≤ 225605619*d) := by
  unfold passive
  rw [left]
  unfold copy reset offer copyLoss resetLoss
  omega

theorem reset_branch (d c x : Int) :
    (passive d x = offer d c ∧ passive d x = reset d x) ↔
    (1248239295*x = 1248239295*d-c ∧ 225605619*d ≤ 469671615*x) := by
  unfold passive
  rw [right]
  unfold copy reset offer copyLoss resetLoss
  omega

-- Pooling the two savings can cover a cost nobody pays alone.
theorem surplus (d c : Int) :
    (copy d 0 ≤ offer d c ∧ offer d c + reset d d < 2*copy d 0) ↔
      1022633676*d ≤ c ∧ c < 2045267352*d := by
  unfold copy reset offer copyLoss resetLoss
  omega

end Unification.Signalling.EchoSponsor
