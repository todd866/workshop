import Unification.Signalling.EchoReference

/-! Agreement induced by two local swaps with a common address. -/
namespace Unification.Signalling.EchoDrive
open Lean.Grind Std EchoReference

def kick (i j : Phase) (z : Phase × Bool) : Phase × Bool :=
  if z.1 = i then (if z.2 then i else j, true)
  else if z.1 = j then (if z.2 then i else j, false)
  else z

theorem undoKick (i j : Phase) (h : i ≠ j) (x : Phase) (b : Bool) :
    kick i j (kick i j (x,b)) = (x,b) := by
  cases b <;> unfold kick <;> grind

variable {R : Type} [CommRing R]

theorem collision (p : R) :
    2*(p^2+(1-p)^2) = 1+(2*p-1)^2 := by grind

-- 10 times next equality probability, conditional on the previous equality mass u.
def ten (u c : R) := u*(6+4*c)+(1-u)*c

theorem update {u v b d c l : R} (hu : 5*u = 1+4*b) (hv : 5*v = 1+4*d)
    (hc : 2*c = 1+l) (hs : 10*v = ten u c) :
    40*d = 4*l+(30+6*l)*b := by
  unfold ten at hs
  grind

theorem fixed {l b d : R} (h : 40*d = 4*l+(30+6*l)*b) :
    40*(d-b) = 4*l-(10-6*l)*b := by grind

theorem voteMargin {p q b : R} (hp : 5*p = 1+4*b) (hq : 5*q = 1-b) :
    5*(5*win p q-1)-25*b = b*(12*b-16*b^2-1) := by
  rw [bias hp hq]
  grind

end Unification.Signalling.EchoDrive
#print axioms Unification.Signalling.EchoDrive.undoKick
#print axioms Unification.Signalling.EchoDrive.update
