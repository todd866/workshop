import Unification.Signalling.EchoLoop

/-! Stationary identities for a single endpoint proposal among three edges. -/
namespace Unification.Signalling.EchoRewire
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- T is total triangle mass, D the difference, a the probability of retaining
-- a triangle, and F the incoming mass from paths.
theorem eliminate {g a m d T D F : R}
    (ht : g*T = a*(m*T+d*D)+F) (hd : g*D = a*(m*D+d*T)) :
    (g-a*m)*(T^2-D^2) = F*T := by grind

theorem premium {g a m d T D : R}
    (mean : g = m+d*D) (hd : g*D = a*(m*D+d*T)) :
    (g-a*m)*(g-m) = a*d^2*T := by grind

theorem enrichment {r m g S P T : R}
    (mass : S+P+T = 1)
    (star : 6*(g-m)*S = r*m*(P-3*S))
    (tri : 6*(g-m)*(2-r-2*T) = 2*r*m*(3*T-P)) :
    6*(g-m)*(4-2*r-4*T+S) = 3*r*m*(5*T-1) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem aboveNeutral {r m g S T : R} (move : 0 < r) (cap : r ≤ 1)
    (base : 0 < m) (s : 0 ≤ S) (gain : m < g)
    (balance : 6*(g-m)*(4-2*r-4*T+S) = 3*r*m*(5*T-1)) :
    1 < 5*T := by
  by_cases h : 1 < 5*T
  · exact h
  · have a := OrderedRing.mul_pos (show 0 < g-m by grind)
      (show 0 < 4-2*r-4*T+S by grind)
    have b := OrderedRing.mul_nonneg (le_of_lt (OrderedRing.mul_pos move base))
      (show 0 ≤ 1-5*T by grind)
    grind

-- At stationarity, unchanged offspring of the best class persist.
theorem majority {r top other g p : R} (positive : 0 < p) (better : other < top)
    (retain : (1-r)*top*p ≤ g*p) (mean : g ≤ top*p+other*(1-p))
    (margin : 2*r*top < top-other) : 1 < 2*p := by
  by_cases h : 1 < 2*p
  · exact h
  · have a := OrderedRing.mul_nonneg (show 0 ≤ top-other by grind)
      (show 0 ≤ 1-2*p by grind)
    have b := OrderedRing.mul_pos positive (show 0 < (1-r)*top-g by grind)
    grind

end Unification.Signalling.EchoRewire
#print axioms Unification.Signalling.EchoRewire.aboveNeutral
