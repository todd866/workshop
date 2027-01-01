import Unification.Signalling.EchoSwitch

/-! Recover expected target agreement from internal pair counts. -/
namespace Unification.Signalling.EchoDisagreement
open Lean.Grind Std
variable {R : Type} [CommRing R]

def adjust (a b u c norm : R) := c - a^2*norm - 2*u*a - 5*u^2 + b^2

-- x is the mass of the hidden target in the internal proposal.
theorem calibration {x y z w v : R} (a b u : R) (sum : x+y+z+w+v = 1) :
    adjust a b u ((a*x+b+u)^2+(a*y+u)^2+(a*z+u)^2+(a*w+u)^2+(a*v+u)^2)
      (x^2+y^2+z^2+w^2+v^2) = 2*b*(a*x+b+u) := by
  unfold adjust
  grind

theorem comparison (a b u c d m n : R) :
    adjust a b u c m - adjust a b u d n = c-d-a^2*(m-n) := by
  unfold adjust
  grind

theorem blind (a u c m : R) :
    adjust a 0 u c m = c-a^2*m-2*u*a-5*u^2 := by unfold adjust; grind

end Unification.Signalling.EchoDisagreement
#print axioms Unification.Signalling.EchoDisagreement.calibration
