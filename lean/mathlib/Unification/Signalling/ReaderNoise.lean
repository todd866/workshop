import Unification.Signalling.ReaderPulse

/-! The two roles revise independently of the schedule, one at a time.
The estimates below concern masses in a finite population law. -/
namespace Unification.Signalling.ReaderNoise
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- The two responses differ only when both flags are raised.
Weights are signed contrasts of the four input atoms. -/
theorem rare (one other both partner : R) :
    (one+other+both)*partner - (one+other)*partner = both*partner := by grind

/-- If either role's draw is uniform on its own fixed set, an existing
product bound can be propagated without independence of the old roles. -/
theorem joint (s r a b : R) :
    s*b+r*a-2*s*r = s*(b-r)+r*(a-s) := by grind


variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem lastDraw {s r p q : R} (hs : 0 ≤ s) (first : p ≤ r) (last : q ≤ s*p) :
    q ≤ s*r := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left first hs
  grind

theorem exceptional {a b c cap : R} (ha : a ≤ cap) (hb : b ≤ 1) (hc : 0 ≤ c)
    (hle : c ≤ 1) (hp : 0 ≤ cap) :
    (1-c)*a+c*b ≤ cap+c := by
  have x := OrderedRing.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-c by grind)
  have y := OrderedRing.mul_le_mul_of_nonneg_left hb hc
  have z := OrderedRing.mul_nonneg hc hp
  grind

/-- Componentwise lower masses on an event and its complement suffice. -/
theorem missing {lower other truth : R} (h : other ≤ 1-truth) :
    truth ≤ lower+(1-(lower+other)) := by grind

end Unification.Signalling.ReaderNoise
#print axioms Unification.Signalling.ReaderNoise.exceptional
