import Unification.Signalling.ReaderLoss

/-! Conditional reports of two independent histories ending in the same
environment. A flag is cleared independently before each new transfer. -/
namespace Unification.Signalling.SwitchingReader
open Lean.Grind Std
variable {R : Type} [CommRing R]

def past (p q h : R) := (1-2*h)*(1-p)*(1-q)
def hit (p q h : R) := p*q+h*(p*(1-q)+q*(1-p))
def denom (a c L : R) := a+(1-a-c)*L+c*L*L

/-- x and y are conditional probabilities of an empty flag. -/
theorem eliminate {a b c d x y u v : R}
    (first : a*x+b*y = u) (second : c*x+d*y = v) :
    (a*d-b*c)*(x-y) = (d+c)*u-(a+b)*v := by
  rw [← first, ← second]
  grind

theorem response {p q h L x y : R}
    (first : L*x = (1-p)*(1+(L-1)*((1-h)*x+h*y)))
    (second : L*y = (1-q)*(1+(L-1)*(h*x+(1-h)*y))) :
    denom (past p q h) (hit p q h) L * (x-y) = L*(q-p) := by
  have r := eliminate (x:=x) (y:=y) (u:=1-p) (v:=1-q)
    (a:=L-(1-p)*(L-1)*(1-h)) (b:=-(1-p)*(L-1)*h)
    (c:=-(1-q)*(L-1)*h) (d:=L-(1-q)*(L-1)*(1-h))
    (by grind) (by grind)
  unfold denom past hit
  grind

/-- With c*s² = a, the comparison against any other length is a square. -/
theorem gap {a c s : R} (L : R) (optimal : c*s*s = a) :
    s*denom a c L - L*denom a c s = s*c*(L-s)*(L-s) := by
  unfold denom
  rw [← optimal]
  grind

theorem edge (a c L : R) :
    denom a c L - L*denom a c 1 = (L-1)*(c*L-a) := by
  unfold denom
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem interior {a c s : R} (L : R) (optimal : c*s*s = a)
    (hs : 0 < s) (hc : 0 < c) (other : L ≠ s) :
    L*denom a c s < s*denom a c L := by
  have h := gap L optimal
  have hp : 0 < (L-s)*(L-s) := by
    by_cases lt : L < s
    · have := OrderedRing.mul_pos (show 0 < s-L by grind) (show 0 < s-L by grind)
      grind
    exact OrderedRing.mul_pos (by grind) (by grind)
  have := OrderedRing.mul_pos (OrderedRing.mul_pos hs hc) hp
  grind

theorem boundary {a c L : R} (h : a ≤ c) (hc : 0 < c) (hl : 1 < L) :
    L*denom a c 1 < denom a c L := by
  have := edge a c L
  have := OrderedRing.mul_pos hc (show 0 < L-1 by grind)
  have := OrderedRing.mul_pos (show 0 < L-1 by grind) (show 0 < c*L-a by grind)
  grind

end Unification.Signalling.SwitchingReader

#print axioms Unification.Signalling.SwitchingReader.response
#print axioms Unification.Signalling.SwitchingReader.interior
#print axioms Unification.Signalling.SwitchingReader.boundary
