import Unification.Signalling.TransferRewire

/-! Turnover when nine maintenance claims compete for one stock. -/
namespace Unification.Signalling.TransferMaintenance

-- Pay gross obligations before serving one claim per contact in random order.
def available (b g d : Nat) := b + 12*g - 24*d
def missing (b g d : Nat) := 9 - available b g d
def draw (b g d : Nat) := 24*d + 9 - (b + 12*g)
def keep (C b g d : Nat) := min C (b + 12*g - (24*d+9))

theorem balance (b g d : Nat) :
    draw b g d = (24*d - (b+12*g)) + missing b g d ∧
    (0 < missing b g d ↔ b+12*g < 24*d+9) := by
  unfold draw missing available
  omega

theorem rotation (offset paid : Nat) (h : paid < 9) :
    (offset + paid) % 9 < 9 ∧ ((offset+paid)%9 + (9-paid))%9 = offset%9 := by
  omega

theorem exhausted (C b g d : Nat) (h : 0 < missing b g d) :
    keep C b g d = 0 := by
  have := (balance b g d).2.mp h
  unfold keep
  omega

theorem small (C b g d : Nat) (hb : b ≤ C) (hc : C < 9) :
    (0 < missing b g d ↔ 12*g < 24*d+9) ∧
    (0 < missing b g d → draw b g d + b = draw 0 g d) := by
  unfold missing available draw
  omega

theorem shield (b g d : Nat) (h : b ≤ 9) :
    (12*g < 24*d+9 ∧ missing b g d = 0) ↔ b = 9 ∧ g = 2*d := by
  unfold missing available
  omega

theorem monotone (C D b a g d : Nat) (hc : C ≤ D) (hb : b ≤ a) :
    keep C b g d ≤ keep D a g d ∧ missing a g d ≤ missing b g d := by
  unfold keep missing available
  omega

-- A run of losses spends at least nine credits per fully serviced round.
theorem dry (C b g d : Nat) (hb : b ≤ C) (loss : 12*g < 24*d+9)
    (paid : missing b g d = 0) :
    keep C b g d + 9 ≤ b := by
  unfold keep
  unfold missing available at paid
  omega

-- A +15 round, then a -9 round, then a -21 round.
theorem costlier :
    keep 6 0 4 1 = 6 ∧ keep 9 0 4 1 = 9 ∧
    draw 6 4 2 = 3 ∧ draw 9 4 2 = 0 ∧ keep 9 9 4 2 = 0 ∧ draw 0 3 2 = 21 := by decide

end Unification.Signalling.TransferMaintenance
