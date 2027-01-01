import Unification.Signalling.ReaderPaths

/-! A temporary change in switching rate alters access to response edits. -/
namespace Unification.Signalling.ReaderExcursion
open Lean.Grind Std
open SwitchingReader
variable {R : Type} [CommRing R]

/-- An interior optimum of the seed determines a switching rate U/V. -/
theorem rate {a b h L : R} (opt : hit a b h*L*L = past a b h) :
    h*(2*(1-a)*(1-b)+(a+b-2*a*b)*L*L) = (1-a)*(1-b)-a*b*L*L := by
  unfold hit past at opt
  grind

/-- Clear V in the response denominator for any candidate table. -/
theorem clear {h U V : R} (p q z : R) (r : h*V = U) :
    V*denom (past p q h) (hit p q h) (1+z) =
    V*(1+(p+q)*z+p*q*z*z)+U*((2-p-q)*z+(p+q-2*p*q)*z*z) := by
  unfold denom past hit
  rw [← r]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A strictly decreasing quartic after division by its argument.
Use the negative of the transformed score to order the two rates. -/
theorem quartic {x y u v a b c d e : R}
    (hx : 0 < x) (lt : x < y) (hv : 0 ≤ v) (order : v ≤ u)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    a*v+b-y*(c+y*(d+y*e)) < a*u+b-x*(c+x*(d+x*e)) := by
  have h := ReaderLoss.crossing hx lt hv order hc [d,e] [b,a]
    (by simp; grind) (by simp; grind)
  simp only [ReaderLoss.horner] at h
  grind

/-- At a fixed memory length a nonpositive affine margin at both endpoints
rules out improvement everywhere between them. -/
theorem frozen {l r t : R} (hl : l ≤ 0) (hr : r ≤ 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) : (1-t)*l+t*r ≤ 0 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-t by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hr ht
  grind

end Unification.Signalling.ReaderExcursion

#print axioms Unification.Signalling.ReaderExcursion.rate
#print axioms Unification.Signalling.ReaderExcursion.clear
#print axioms Unification.Signalling.ReaderExcursion.quartic
#print axioms Unification.Signalling.ReaderExcursion.frozen
