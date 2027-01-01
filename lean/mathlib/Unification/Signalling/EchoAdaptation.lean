import Unification.Signalling.EchoSwitchRate

/-! Algebraic shape restrictions for a periodic first-order response. -/
namespace Unification.Signalling.EchoAdaptation
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem increments (v w u z : R) (first : v = w*(1+z))
    (second : w*(1+z)^2 = u*(1+6*z+z^2)) :
    (w-u)*(1+6*z+z^2) = 4*(v-w) := by grind

theorem update_order (x y : R) :
    4*y*(1+x)^2-4*x*(1+y)^2 = 4*(y-x)*(1-x*y) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem ratio_bounds (z d e : R) (hz : 0 ≤ z) (top : z ≤ 1) (he : 0 ≤ e)
    (h : e*(1+6*z+z^2) = 4*d) : d ≤ 2*e ∧ e ≤ 4*d := by
  have := OrderedRing.mul_nonneg hz hz
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1+z by grind)
  have := OrderedRing.mul_nonneg he (show 0 ≤ 6*z+z^2 by grind)
  have := OrderedRing.mul_nonneg he (show 0 ≤ 7-6*z-z^2 by grind)
  grind

theorem prune (a b lo hi gap small big : R)
    (scale : 0 ≤ b) (left : small ≤ gap) (right : gap ≤ big)
    (obs : lo ≤ (a+b*gap)-a ∧ (a+b*gap)-a ≤ hi) :
    lo ≤ b*big ∧ b*small ≤ hi := by
  have := OrderedRing.mul_nonneg scale (show 0 ≤ big-gap by grind)
  have := OrderedRing.mul_nonneg scale (show 0 ≤ gap-small by grind)
  grind

end Unification.Signalling.EchoAdaptation
