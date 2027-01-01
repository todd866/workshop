import Unification.Signalling.EchoSpacing
import Unification.Signalling.EchoRecurrence

/-! Inward margins for a reused five-phase population. -/
namespace Unification.Signalling.EchoRetention
open Lean.Grind Std EchoRecurrence
variable {R : Type} [CommRing R]

-- 65 times the conditional probability of this phase after redraw.
def mass (x s : R) := 3 + 50 * repeated 1 x s

theorem spread (p a b c d : R) (h : p+a+b+c+d = 1) :
    16*(p^2+a^2+b^2+c^2+d^2)-5 =
    (2*p-1)*(10*p+1) + 4*((a-b)^2+(a-c)^2+(a-d)^2+
      (b-c)^2+(b-d)^2+(c-d)^2) := by
  have := congrArg (fun z : R => (z-p)^2) h
  grind

theorem ceiling (p a b c d : R) (h : p+a+b+c+d = 1) :
    100*p^2+13*(1-p)-100*(p^2+a^2+b^2+c^2+d^2) =
    a*(13-100*a)+b*(13-100*b)+c*(13-100*c)+d*(13-100*d) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem home (p s : R) (lo : 1 ≤ 2*p) (hi : p ≤ 1)
    (cap : 100*s ≤ 100*p^2+13*(1-p)) :
    261 ≤ 8*mass p s := by
  have m := OrderedRing.mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ 1-p by grind)
  have t := OrderedRing.mul_nonneg (show 0 ≤ 2*p-1 by grind)
    (show 0 ≤ 237-74*p+200*(p*(1-p)) by grind)
  have e := OrderedRing.mul_nonneg (show 0 ≤ p by grind)
    (show 0 ≤ 100*p^2+13*(1-p)-100*s by grind)
  unfold mass repeated
  grind

theorem rival (x s : R) (lo : 0 ≤ x) (hi : 100*x ≤ 13) (floorS : 5 ≤ 16*s) :
    40*mass x s ≤ 333 := by
  have t := OrderedRing.mul_nonneg lo (show 0 ≤ 327-400*(1+x-s) by grind)
  unfold mass repeated
  grind

end Unification.Signalling.EchoRetention
#print axioms Unification.Signalling.EchoRetention.home
#print axioms Unification.Signalling.EchoRetention.rival
