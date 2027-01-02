import Unification.Signalling.TransferMemoryValue

namespace Unification.Signalling.TransferMemoryBudget

open Unification.Signalling.TransferMemoryValue

/-- At one common balance t marks a tie, u and v mark strict gains
by W and S respectively. The first label wins equal histories. -/
def remembered (t u v h l : Int) :=
  (t+u+v)*(t+u)*h + v*t*h + v*(u+v)*l

def blindValue (t u v h l : Int) :=
  (t+u+v)*((t+u)*h+v*l)

theorem split (t u v h l h₀ l₀ : Int) :
    remembered t u v h l - blindValue t u v h₀ l₀ =
    t*v*(h-l) + (t+u+v)*((t+u)*(h-h₀)+v*(l-l₀)) := by
  unfold remembered blindValue
  grind

/-- This is the earlier two-history premium after pooling both
strict-gain types and clearing the conditional denominator. -/
theorem reduction (t u v h l : Int) :
    (u+v)*(remembered t u v h l - blindValue t u v h l) =
    select t (u+v) ((u+v)*h) (u*h+v*l) -
    fixed t (u+v) ((u+v)*h) (u*h+v*l) := by
  rw [premium, split]
  grind

theorem schedule (matched outside : Int) :
    (0 < matched ∧ matched + outside < 0) ↔
    (0 < matched ∧ matched < -outside) := by omega

end Unification.Signalling.TransferMemoryBudget
