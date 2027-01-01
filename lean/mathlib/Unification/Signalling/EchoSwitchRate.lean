import Unification.Signalling.EchoPhaseData

/-! Slope of cumulative observations under static alternating rates. -/
namespace Unification.Signalling.EchoSwitchRate
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Between consecutive switches in the offset coordinate, every centred
-- numerator is affine. Endpoint bounds interpolate.
theorem interpolate (s t p a b : R) :
    a*(p*s+(1-p)*t)+b = p*(a*s+b)+(1-p)*(a*t+b) := by grind

theorem mixture (a b active total : R) :
    2*(a*active+b*(total-active))-(a+b)*total =
      (a-b)*(2*active-total) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

-- If each estimate lies within relative error e of a common rate, their
-- ordering cannot exceed this cross-multiplied envelope.
theorem envelope (lo hi base e : R) (he : 0 ≤ e) (lt : e ≤ 1)
    (low : (1-e)*base ≤ lo) (high : hi ≤ (1+e)*base) :
    (1-e)*hi ≤ (1+e)*lo := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-e by grind)
    (show 0 ≤ (1+e)*base-hi by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1+e by grind)
    (show 0 ≤ lo-(1-e)*base by grind)
  grind

end Unification.Signalling.EchoSwitchRate
#print axioms Unification.Signalling.EchoSwitchRate.envelope
