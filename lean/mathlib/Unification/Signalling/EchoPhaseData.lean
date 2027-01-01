import Unification.Signalling.EchoExchange

/-! Comparing fields with an unknown mother/daughter mix. -/
namespace Unification.Signalling.EchoPhaseData
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

-- Equal arm occupancies isolate the non-additive term for a static response.
omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem balanced (base glucose osm interaction : R) :
    ((base+glucose+osm+interaction)+base)-((base+glucose)+(base+osm)) =
    interaction := by grind

theorem lower (x y a p : R) (hx : a ≤ x) (hy : a ≤ y)
    (hp : 0 ≤ p) (hq : p ≤ 1) : a ≤ p*x+(1-p)*y := by
  have f := OrderedRing.mul_nonneg hp (show 0 ≤ x-a by grind)
  have g := OrderedRing.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ y-a by grind)
  grind

theorem contrast (x y z w a b p q : R) (hx : a ≤ x) (hy : a ≤ y)
    (hz : z ≤ b) (hw : w ≤ b) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hu : 0 ≤ q) (hv : q ≤ 1) :
    a-b ≤ (p*x+(1-p)*y)-(q*z+(1-q)*w) := by
  have h := lower x y a p hx hy hp hq
  have k := lower (-z) (-w) (-b) q (by grind) (by grind) hu hv
  grind

end Unification.Signalling.EchoPhaseData
#print axioms Unification.Signalling.EchoPhaseData.contrast
