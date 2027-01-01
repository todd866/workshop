import Unification.Signalling.EchoHiddenGroups

/-! Local comparisons of phase signs and propagation of the inherited edge signs. -/
namespace Unification.Signalling.EchoLoop

def contact (x y polarity : Bool) := (x ^^ y) ^^ polarity

theorem closed (x y z a b c : Bool) :
    (contact x y a ^^ contact y z b ^^ contact z x c) = (a ^^ b ^^ c) := by
  revert x y z a b c
  decide

-- Choose the first phase freely. The first two contact values fix the rest.
theorem reconstruct (x y z a b i j : Bool) :
    (contact x y a = i ∧ contact y z b = j) ↔
      (y = contact x i a ∧ z = contact y j b) := by
  revert x y z a b i j
  decide

theorem toggle (x y a stock : Bool) :
    (stock ^^ contact x y a) ^^ contact x y a = stock := by
  revert x y a stock
  decide

open Lean.Grind Std EchoHiddenGroups
variable {R : Type} [CommRing R]

theorem parityNoise (e : R) :
    let z := totals (List.replicate 3 (1-e,e))
    z.1-z.2 = (1-2*e)^3 := by
  dsimp only
  rw [contrast]
  simp [List.replicate_succ]
  grind

-- The columns are offspring from the two sign classes.
def det (m d u x : R) :=
  (x-(1-u)*(m+d))*(x-(1-u)*(m-d))-u*(m+d)*u*(m-d)

theorem characteristic (m d u x : R) :
    det m d u x = (x-(1-u)*m)^2 - (u*m)^2 - (1-2*u)*d^2 := by
  unfold det
  grind

theorem atOpen (m d u : R) :
    det m d u m = -(1-2*u)*d^2 := by unfold det; grind

theorem afterSelection (m d u x : R) :
    (1-u)*(m+d)*x+u*(m-d)*(1-x) -
      x*((m+d)*x+(m-d)*(1-x)) =
    2*d*x*(1-x)+u*(m-d-2*m*x) := by grind

end Unification.Signalling.EchoLoop
#print axioms Unification.Signalling.EchoLoop.closed
#print axioms Unification.Signalling.EchoLoop.characteristic
