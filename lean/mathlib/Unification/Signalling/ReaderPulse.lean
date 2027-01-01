import Unification.Signalling.ReaderContact

/-! One rival parcel and two opening windows. -/
namespace Unification.Signalling.ReaderPulse
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- u and v are open fractions, p the arrival probability. -/
def twice (p u v : R) := p*u*(2-v)

theorem fairSplit (p u v : R) :
    twice p u v = 2*p*u*(1-v)+p*u*v := by unfold twice; grind

theorem conserve (p u v : R) :
    twice p u v + twice p v u = 2*p*(1-(1-u)*(1-v)) := by
  unfold twice
  grind

theorem increment (p u v d : R) :
    twice p (u+d) v - twice p u v = p*d*(2-v) := by
  unfold twice
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Entry against a closed neighbour. k is the cycle length, a the paid width. -/
theorem entry {p k a c : R} (ha : 0 < a) :
    k*c*a < p*a ↔ k*c < p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro neg
    have h' := OrderedRing.mul_le_mul_of_nonneg_left
      (show p ≤ k*c by grind) (le_of_lt ha)
    grind
  · intro h
    have h' := OrderedRing.mul_pos ha (show 0 < p-k*c by grind)
    grind

end Unification.Signalling.ReaderPulse
#print axioms Unification.Signalling.ReaderPulse.entry
