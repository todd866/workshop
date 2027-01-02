import Unification.Signalling.TransferMemoryBudget

namespace Unification.Signalling.TransferMemoryCarry

open Unification.Signalling.TransferMemoryBudget

/-- Reaching the pooled cap forces both private proceeds to clear
the access threshold when even the richest has a bounded return. -/
theorem saturated (i j cap threshold peak : Int)
    (hi : i ≤ peak) (hj : j ≤ peak)
    (gap : peak + threshold ≤ 2*cap)
    (spill : 2*cap ≤ i+j) : threshold ≤ i ∧ threshold ≤ j := by
  omega

/-- A balance where every candidate is identified supplies no gain. -/
theorem redundant (t h l : Int) :
    remembered t 0 0 h l = blindValue t 0 0 h l := by
  have := split t 0 0 h l h l
  simp at this
  omega

/-- Among d equally weighted outcomes, r renew and s of those refill.
Count paths ending charged, starting empty. -/
def charged (d r s : Int) : Nat → Int
  | 0 => 0
  | n+1 => s*d^n + (d-r)*charged d r s n

theorem transient (d r s : Int) (n : Nat) :
    r * charged d r s n = s*(d^n-(d-r)^n) := by
  induction n with
  | zero => simp [charged]
  | succ n ih =>
    rw [charged, Int.pow_succ, Int.pow_succ]
    have h := congrArg (fun x : Int => (d-r)*x) ih
    grind

/-- Swapping only on strict gains gives the opposite premium. -/
theorem opposite (t u v h l : Int) :
    (t*(t+u)*h + t*v*l + (t+u+v)*(u*h+v*l)) - blindValue t u v h l =
      -(remembered t u v h l - blindValue t u v h l) := by
  unfold remembered blindValue
  grind

theorem policy (gain : Int) (hg : 0 < gain) (strict tie : Bool) :
    (0 < (if tie then gain else 0) - (if strict then gain else 0)) ↔
      strict = false ∧ tie = true := by
  cases strict <;> cases tie <;> simp <;> omega

end Unification.Signalling.TransferMemoryCarry
