import Unification.Signalling.ReaderSupply

/-! Paying for a message and paying to listen are separate decisions. -/
namespace Unification.Signalling.ReaderConsult
open Lean.Grind Std
variable {R : Type} [CommRing R]

def potential (s r value send listen : R) := s*r*value-r*send-s*listen

theorem sender (s r a b x y fee : R) :
    potential s r b y fee - potential s r a x fee =
    r*((s*b-y)-(s*a-x)) := by unfold potential; grind

theorem receiver (s r a b x y fee : R) :
    potential s r b fee y - potential s r a fee x =
    s*((r*b-y)-(r*a-x)) := by unfold potential; grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A passive channel must leave some gain available to each side. -/
theorem budget {s r gain leak send listen : R}
    (hs : 0 < s) (hr : 0 < r)
    (first : listen < r*leak*gain) (second : send < s*(1-leak)*gain) :
    s*listen+r*send < s*r*gain := by
  have a := OrderedRing.mul_pos hs (show 0 < r*leak*gain-listen by grind)
  have b := OrderedRing.mul_pos hr (show 0 < s*(1-leak)*gain-send by grind)
  grind

/-- A division-free witness for a channel at the interval midpoint. -/
theorem feasible {s r gain leak send listen : R}
    (hs : 0 < s) (hr : 0 < r) (room : s*listen+r*send < s*r*gain)
    (midpoint : 2*s*r*leak*gain = s*listen+s*r*gain-r*send) :
    listen < r*leak*gain ∧ send < s*(1-leak)*gain := by
  constructor
  · apply Classical.byContradiction
    intro h
    have p := OrderedRing.mul_le_mul_of_nonneg_left
      (show r*leak*gain ≤ listen by grind) (le_of_lt hs)
    grind
  apply Classical.byContradiction
  intro h
  have p := OrderedRing.mul_le_mul_of_nonneg_left
    (show s*(1-leak)*gain ≤ send by grind) (le_of_lt hr)
  grind

end Unification.Signalling.ReaderConsult
#print axioms Unification.Signalling.ReaderConsult.budget
