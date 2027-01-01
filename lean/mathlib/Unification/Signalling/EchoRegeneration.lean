import Unification.Signalling.EchoReference

/-! Recovery after uniform replacement of a fraction of independent phase readings. -/
namespace Unification.Signalling.EchoRegeneration
open Lean.Grind Std EchoReference
variable {R : Type} [CommRing R]

def advance (r b : R) := r*b*(6+3*b-4*b^2)

theorem fromVote {p q b : R} (r : R) (hp : 5*p = 1+4*b) (hq : 5*q = 1-b) :
    5*r*(5*win p q-1) = 4*advance r b := by
  rw [show 5*r*(5*win p q-1) = r*(5*(5*win p q-1)) by grind, bias hp hq]
  unfold advance
  grind

theorem blank (r : R) : advance r 0 = 0 := by unfold advance; grind

-- h is the upper nonzero equilibrium. The next bias is advance / 5.
theorem resetDrift {r h : R} (s : R) (he : r*(6+3*h-4*h^2) = 5) :
    advance r (s*h) - 5*(s*h) = r*s*h^2*(1-s)*(4*(1+s)*h-3) := by
  unfold advance
  grind

def margin (r s : R) := r*(24*(1+s)^2+9*s)-20*(1+s)^2

theorem factor {r h : R} (s : R) (he : r*(6+3*h-4*h^2) = 5) :
    margin r s = r*(4*(1+s)*h-3)*(4*(1+s)*h-3*s) := by
  unfold margin
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem criterion {r h s : R} (he : r*(6+3*h-4*h^2) = 5)
    (hr : 0 < r) (hh : 3 ≤ 8*h) (hs : 0 < s) (lt : s < 1) :
    5*(s*h) < advance r (s*h) ↔ 0 < margin r s := by
  have hp : 0 < h := by grind
  have a := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hr hs)
    (OrderedRing.mul_pos hp hp)) (show 0 < 1-s by grind)
  have b := OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) (show 0 ≤ 8*h-3 by grind)
  have d : 0 < 4*(1+s)*h-3*s := by grind
  have f := factor s he
  have g := resetDrift s he
  by_cases k : 0 < 4*(1+s)*h-3
  · have x := OrderedRing.mul_pos a k
    have y := OrderedRing.mul_pos (OrderedRing.mul_pos hr k) d
    grind
  · have l : 0 ≤ -(4*(1+s)*h-3) := by grind
    have x := OrderedRing.mul_nonneg (le_of_lt a) l
    have y := OrderedRing.mul_nonneg (le_of_lt (OrderedRing.mul_pos hr d)) l
    grind

end Unification.Signalling.EchoRegeneration
#print axioms Unification.Signalling.EchoRegeneration.criterion
