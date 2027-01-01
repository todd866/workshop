import Unification.Signalling.EchoLatch

/-! Three observations in each of two media. -/
namespace Unification.Signalling.EchoPortability
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- The two increments of the centred correction are 3u and 3v.
theorem centred (a b c k u v : R) :
    (a-k)*(-2*u-v)+(b-k)*(u-v)+(c-k)*(u+2*v) =
      u*(b+c-2*a)+v*(2*c-a-b) := by grind

theorem improvement (a b c x y z : R) :
    a^2+b^2+c^2-((a-x)^2+(b-y)^2+(c-z)^2) =
      2*(a*x+b*y+c*z)-(x^2+y^2+z^2) := by grind

theorem cancellation (a b c d e f x y : R) :
    (c*f-d*e)*(a*x+b*y)+(e*b-f*a)*(c*x+d*y)+(a*d-b*c)*(e*x+f*y) = 0 := by
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem obstruction (a b c d e f x y : R)
    (h : 0 < c*f-d*e) (i : 0 < e*b-f*a) (j : 0 < a*d-b*c) :
    ¬ (0 < a*x+b*y ∧ 0 < c*x+d*y ∧ 0 < e*x+f*y) := by
  rintro ⟨p,q,r⟩
  have t := OrderedRing.mul_pos h p
  have u := OrderedRing.mul_pos i q
  have v := OrderedRing.mul_pos j r
  have := cancellation a b c d e f x y
  grind

theorem interpolation (a b t : R) (ha : 0 < a) (hb : 0 < b)
    (lo : 0 ≤ t) (hi : t ≤ 1) : 0 < (1-t)*a+t*b := by
  have := OrderedRing.mul_nonneg lo (show 0 ≤ b by grind)
  by_cases h : t = 1
  · grind
  · have := OrderedRing.mul_pos (show 0 < 1-t by grind) ha
    grind

end Unification.Signalling.EchoPortability
