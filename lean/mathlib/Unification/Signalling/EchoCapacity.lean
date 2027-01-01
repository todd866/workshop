import Unification.Signalling.EchoRewire

/-! Three pairs have a base source each. At most two can add a source.
The objective uses the probability of a correct response at each load. -/
namespace Unification.Signalling.EchoCapacity
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- p, q, t are masses on zero, one and two additional sources.
theorem deficit {p q t : R} (mass : p+q+t = 1) (x y z : R) :
    x+3*z-4*(p*x+q*y+t*z) =
      (3-2*(q+2*t))*(z-x)+2*q*(x+z-2*y) := by grind

theorem budgetGap {p q t : R} (mass : p+q+t = 1) (x y z budget : R) :
    2*x+3*budget*(z-x)-2*(p*x+q*y+t*z) =
      (3*budget-(q+2*t))*(z-x)+q*(x+z-2*y) := by grind

theorem equalUse {a b c r : R} (i : a+b = r) (j : a+c = r) (k : b+c = r) :
    2*a = r ∧ 2*b = r ∧ 2*c = r := by grind

-- Twice the covariance of two access flags under the equal-use optimiser.
theorem covariance {a r : R} (ha : 2*a = r) :
    2*(a-r*r) = r*(1-2*r) := by grind

-- Once one-extra outcomes vanish, a,b,c are masses on AB, AC, BC.
theorem joint {a b c : R}
    (i : 2*(a+b) = 1) (j : 2*(a+c) = 1) (k : 2*(b+c) = 1) :
    4*a = 1 ∧ 4*b = 1 ∧ 4*c = 1 := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem optimal {p q t x y z : R} (mass : p+q+t = 1)
    (cap : 2*(q+2*t) ≤ 3) (nonneg : 0 ≤ q)
    (up : x < z) (curve : 2*y < x+z) :
    4*(p*x+q*y+t*z) ≤ x+3*z ∧
    (4*(p*x+q*y+t*z) = x+3*z ↔ q = 0 ∧ 2*(q+2*t) = 3) := by
  have h := deficit mass x y z
  have a := OrderedRing.mul_nonneg (show 0 ≤ 3-2*(q+2*t) by grind)
    (show 0 ≤ z-x by grind)
  have b := OrderedRing.mul_nonneg nonneg (show 0 ≤ x+z-2*y by grind)
  have u : 4*(p*x+q*y+t*z) ≤ x+3*z := by grind
  refine ⟨u, ?_⟩
  constructor
  · intro eq
    have q0 : q = 0 := by
      by_cases hq : q = 0
      · exact hq
      · have c := OrderedRing.mul_pos (show 0 < q by grind) (show 0 < x+z-2*y by grind)
        grind
    refine ⟨q0, ?_⟩
    by_cases e : 2*(q+2*t) = 3
    · exact e
    · have c := OrderedRing.mul_pos (show 0 < 3-2*(q+2*t) by grind) (show 0 < z-x by grind)
      grind
  · rintro ⟨q0, full⟩
    grind

theorem full {a b c : R} (ha : 2*a ≤ 1) (hb : 2*b ≤ 1) (hc : 2*c ≤ 1)
    (h : 2*(a+b+c) = 3) : 2*a = 1 ∧ 2*b = 1 ∧ 2*c = 1 := by grind

end Unification.Signalling.EchoCapacity
#print axioms Unification.Signalling.EchoCapacity.optimal
