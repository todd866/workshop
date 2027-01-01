import Unification.Signalling.EchoCollision

/-! Compare the same phase tag before and after a controlled exchange. -/
namespace Unification.Signalling.EchoWarning
open Lean.Grind Std EchoReference EchoCollision

def alarm (tag : Phase → Bool) (active : Bool) (x bath : Phase) :=
  tag x != tag (exchange active (x,bath)).1

theorem quiet (tag : Phase → Bool) (x bath : Phase) :
    alarm tag false x bath = false := by simp [alarm, exchange]

theorem detects (tag : Phase → Bool) (x bath : Phase) :
    alarm tag true x bath = true ↔ tag x ≠ tag bath := by simp [alarm, exchange]

-- Ordered pairs in opposite classes, for a binary tag with k positive labels.
theorem cut : ∀ k : Fin 6,
    2*k.val*(5-k.val) ≤ 12 ∧
    (2*k.val*(5-k.val) = 12 ↔ k.val = 2 ∨ k.val = 3) := by decide

-- The stored tag itself can become the warning, reversibly given the new phase.
theorem undo (tag : Phase → Bool) (x : Phase) (b : Bool) :
    ((b != tag x) != tag x) = b := by
  cases b <;> cases h : tag x <;> decide

variable {R : Type} [CommRing R]

-- Five equiprobable bath outcomes. The old phase survives one outcome.
theorem contact (unchanged allFive restart detect : R) :
    unchanged + (1-detect)*(allFive-unchanged) + 4*detect*restart =
    (1-detect)*allFive + detect*(unchanged+4*restart) := by grind

end Unification.Signalling.EchoWarning
