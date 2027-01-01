import Unification.Signalling.LocalContest

/-! Ordered ring identities for two classes of consumers under resource limitation. -/
namespace Unification.Signalling.ResourceWindow
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Resource balance with unit refill and consumption k*D*s. -/
theorem supply {s k D : R} (h : 1-s = k*D*s) : (1+k*D)*s = 1 := by grind

/-- Characteristic equation after clearing the two supply denominators. -/
theorem characteristic (a b c d x y k r : R) :
    ((1+k*x)*r-a)*((1+k*y)*r-d)-b*c =
      (1+(x+y)*k+x*y*k*k)*r*r - (a+d+(a*y+d*x)*k)*r + (a*d-b*c) := by
  grind

/-- A common root forces the quadratic resultant to vanish. -/
theorem elimination {a b c d e f r : R}
    (p : a*r*r+b*r+c = 0) (q : d*r*r+e*r+f = 0) :
    (a*f-c*d)*(a*f-c*d) - (a*e-b*d)*(b*f-c*e) = 0 := by
  have hc : c = -(a*r*r+b*r) := by grind
  have hf : f = -(d*r*r+e*r) := by grind
  rw [hc,hf]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Strict order for a positive Horner tail. -/
theorem step {a x y u v : R} (hx : 0 ≤ x) (h : x < y)
    (hu : 0 < u) (hv : u ≤ v) : 0 < a+y*v-a ∧ a+x*u < a+y*v := by
  have := OrderedRing.mul_pos (show 0 < y-x by grind) hu
  have := OrderedRing.mul_le_mul_of_nonneg_left hv (show 0 ≤ y by grind)
  have := OrderedRing.mul_pos (show 0 < y by grind) (show 0 < v by grind)
  grind

def residual (a b c d e x : R) := a-x*(b+x*(c+x*(d+x*e)))

theorem decreasing {a b c d e x y : R}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hx : 0 ≤ x) (h : x < y) :
    residual a b c d e y < residual a b c d e x := by
  have h1 := step (a:=d) hx h he (show e ≤ e by grind)
  have hd' : 0 < d+x*e := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ e by grind) hx
    grind
  have h2 := step (a:=c) hx h hd' (show d+x*e ≤ d+y*e by grind)
  have hc' : 0 < c+x*(d+x*e) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ d+x*e by grind) hx
    grind
  have h3 := step (a:=b) hx h hc' (show c+x*(d+x*e) ≤ c+y*(d+y*e) by grind)
  have hb' : 0 < b+x*(c+x*(d+x*e)) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ c+x*(d+x*e) by grind) hx
    grind
  have := step (a:=0) hx h hb'
    (show b+x*(c+x*(d+x*e)) ≤ b+y*(c+y*(d+y*e)) by grind)
  unfold residual
  grind

theorem unique {a b c d e x y : R}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : residual a b c d e x = 0) (q : residual a b c d e y = 0) :
    x = y := by
  by_cases h : x < y
  · have := decreasing (a:=a) hb hc hd he hx h
    grind
  by_cases h' : y < x
  · have := decreasing (a:=a) hb hc hd he hy h'
    grind
  grind

end Unification.Signalling.ResourceWindow

#print axioms Unification.Signalling.ResourceWindow.elimination
#print axioms Unification.Signalling.ResourceWindow.decreasing
#print axioms Unification.Signalling.ResourceWindow.unique
