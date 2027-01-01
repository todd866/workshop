import Unification.Signalling.SwitchingReader

/-! A response edit can be blocked at a locally optimal memory duration. -/
namespace Unification.Signalling.ReaderPaths
open Lean.Grind Std
open SwitchingReader
variable {R : Type} [CommRing R]

/-- At the old interior optimum, compare a new numerator v and denominator
coefficients d,f with the old numerator u and coefficients a,c. -/
theorem edit {a c L : R} (d f u v : R) (opt : c*L*L = a) :
    v*denom a c L-u*denom d f L =
    (2*a*v-u*(d+f*L*L))+(v*(1-a-c)-u*(1-d-f))*L := by
  unfold denom
  rw [← opt]
  grind

theorem difference (a c x y : R) :
    x*denom a c y-y*denom a c x = (y-x)*(c*x*y-a) := by
  unfold denom
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Once a candidate is losing on the decreasing side, extending its
memory still further cannot rescue it. -/
theorem declining {a c x y : R} (cx : 0 < c) (hx : 0 < x)
    (hy : x < y) (h : a ≤ c*x*x) :
    y*denom a c x < x*denom a c y := by
  have := difference a c x y
  have := OrderedRing.mul_pos (OrderedRing.mul_pos cx hx) (show 0 < y-x by grind)
  have := OrderedRing.mul_pos (show 0 < y-x by grind) (show 0 < c*x*y-a by grind)
  grind

/-- When the partner mean agrees in sign, increasing the oriented contrast
strictly increases the expected correct-choice probability. -/
theorem partner {x y t : R} (ht : 0 < t) (h : x < y) : 2+t*x < 2+t*y := by
  have := OrderedRing.mul_pos ht (show 0 < y-x by grind)
  grind

end Unification.Signalling.ReaderPaths

#print axioms Unification.Signalling.ReaderPaths.edit
#print axioms Unification.Signalling.ReaderPaths.declining
#print axioms Unification.Signalling.ReaderPaths.partner
