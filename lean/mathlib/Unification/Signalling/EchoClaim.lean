import Unification.Signalling.EchoContest
import Unification.Signalling.DefensiveEcho

/-! Recruitment and access to a single renewal opportunity. -/
namespace Unification.Signalling.EchoClaim
open Lean.Grind Std DefensiveEcho
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem low {c a m : R} (hc : 10*c = 9) (ha : 2*a = 1)
    (hm : 0 ≤ m) (small : 5*m ≤ 3) : 100*step c a m ≤ 97*m := by
  have h := roots (m := m) (a := a) hc
  have eq : 1000*(step c a m-m) = m*(27*m-20)*(25-27*m) := by grind
  have s := OrderedRing.mul_nonneg (show 0 ≤ 3-5*m by grind)
    (show 0 ≤ 144-135*m by grind)
  have t := OrderedRing.mul_nonneg hm (show 0 ≤ (20-27*m)*(25-27*m)-30 by grind)
  grind

theorem high {c a m : R} (hc : 10*c = 9) (ha : 2*a = 1)
    (large : 17 ≤ 20*m) (top : m ≤ 1) : 171 ≤ 200*step c a m := by
  have h := roots (m := m) (a := a) hc
  have eq : 1000*(step c a m-m) = m*(27*m-20)*(25-27*m) := by grind
  have u := OrderedRing.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ 1-m by grind)
  have v := OrderedRing.mul_nonneg (show 0 ≤ 20*m-17 by grind)
    (show 0 ≤ 402419 - 53460*m + 291600*m*(1-m) by grind)
  grind

-- Directional derivative for a transfer from a rival y into the set at x.
omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem cross (x y z s : R) :
    3-2*(1-s+2*((1-z)*x+z*y)) =
    (2*x-1)^2+2*(x-y)^2+2*(s-x^2-y^2)+4*(z-x)*(x-y) := by grind

theorem fair {m d : R} (hm : 17 ≤ 20*m) (hd : 0 ≤ d) :
    60*(2-m)*d ≤ 69*d := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 20*m-17 by grind) hd
  grind

theorem contraction {m r d : R} (hm : 17 ≤ 20*m) (hr : 13*r = 10)
    (hd : 0 ≤ d) : 26*(3*r*(1-m)*d) ≤ 9*d := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 20*m-17 by grind) hd
  have eq : 26*(3*r*(1-m)*d) = 60*(1-m)*d := by grind
  grind

end Unification.Signalling.EchoClaim
#print axioms Unification.Signalling.EchoClaim.low
#print axioms Unification.Signalling.EchoClaim.high
