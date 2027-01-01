import Unification.Signalling.EchoAdaptation

/-! A linear obstruction for nonnegative sums of relaxation responses. -/
namespace Unification.Signalling.EchoPolarity
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem certificate (z : R) (h : 0 ≤ z) :
    0 ≤ (9*(1+6*z+z^2)-80)*(1+28*z+70*z^2+28*z^3+z^4)+320*(1+z)^4 := by
  have h2 : 0 ≤ z^2 := by have := OrderedRing.mul_nonneg h h; grind
  have h3 : 0 ≤ z^3 := by have := OrderedRing.mul_nonneg h2 h; grind
  have h4 : 0 ≤ z^4 := by have := OrderedRing.mul_nonneg h2 h2; grind
  have h5 : 0 ≤ z^5 := by have := OrderedRing.mul_nonneg h3 h2; grind
  have h6 : 0 ≤ z^6 := by have := OrderedRing.mul_nonneg h3 h3; grind
  have sq : 0 ≤ (25*z-9)^2 := by
    by_cases hu : 0 ≤ 25*z-9
    · have := OrderedRing.mul_nonneg hu hu
      grind
    · have hn : 0 ≤ 9-25*z := by grind
      have := OrderedRing.mul_nonneg hn hn
      grind
  have := OrderedRing.mul_nonneg sq (show 0 ≤ 91+255*z+129*z^2+15*z^3 by grind)
  grind

def admissible (a b c d : R) : Prop := 20*b ≤ 9*a+20*c ∧ c ≤ 2*d

theorem mode (z t a b c d y : R) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ha : a = t*(1+6*z+z^2)*(1+28*z+70*z^2+28*z^3+z^4))
    (hb : b = 4*t*(1+28*z+70*z^2+28*z^3+z^4))
    (hc : c = 16*t*(1+z)^4) (hy : 0 ≤ y) (top : y ≤ 1)
    (hd : 0 ≤ d) (last : d*(1+6*y+y^2) = 4*c) : admissible a b c d := by
  have bound := (EchoAdaptation.ratio_bounds y c d hy top hd last).1
  have := OrderedRing.mul_nonneg ht (certificate z hz)
  unfold admissible
  grind

theorem combine (a b c d e f g h : R) (x : admissible a b c d)
    (y : admissible e f g h) : admissible (a+e) (b+f) (c+g) (d+h) := by
  unfold admissible at *
  grind

theorem prediction (p q r s u : R)
    (h : admissible (p-q) (q-r) (r-s) (s-u)) :
    29*q+80*u ≤ 9*p+100*s := by
  unfold admissible at h
  grind

theorem margin (p q s u eps : R)
    (h : 29*q+80*u ≤ 9*p+100*s)
    (hp : p ≤ 5389816+eps) (hq : 4533637-eps ≤ q)
    (hs : s ≤ 2697755+eps) (hu : 2339418-eps ≤ u) :
    345069 ≤ 218*eps := by grind

end Unification.Signalling.EchoPolarity
