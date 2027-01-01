import Unification.Signalling.EchoTranslation

/-! Symmetric costly correction in two interacting populations. -/
namespace Unification.Signalling.EchoRoles
open Lean.Grind Std EchoTranslation
variable {R : Type} [CommRing R]

-- At perfect feedback, gain g covers cost k on each failed forecast.
theorem invasion {s u v p g r k : R}
    (hp : 2*p = 1-s+2*advance s 1 0 u v p)
    (hg : 2*g = 2*EchoContact.hit p u v - (u+v))
    (hr : r = 1-EchoContact.hit p u v) :
    2*denom s 1 0 u v*(g-k*r) =
      s*(u-v)^2-2*denom s 1 0 u v*k*r := by
  have h := gain hp
  grind

-- N times the potential. A is the advantage facing a holder,
-- B the disadvantage facing another corrector.
def potential (N A B i j : R) := N*A*(i+j)-(A+B)*i*j

theorem step (N A B i j : R) :
    potential N A B (i+1) j - potential N A B i j = (N-j)*A-j*B := by
  unfold potential
  grind

theorem symmetry (N A B i j : R) :
    potential N A B i j = potential N A B j i := by
  unfold potential
  grind

theorem split (N A B m d : R) :
    potential N A B (m+d) (m-d) - potential N A B m m = (A+B)*d^2 := by
  unfold potential
  grind

theorem corners (N A B i j : R) :
    potential N A B N 0 - potential N A B i j =
      A*(N-i)*(N-j)+B*i*j := by
  unfold potential
  grind

end Unification.Signalling.EchoRoles
#print axioms Unification.Signalling.EchoRoles.invasion
#print axioms Unification.Signalling.EchoRoles.corners
