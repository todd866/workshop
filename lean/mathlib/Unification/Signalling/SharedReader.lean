import Unification.Signalling.OneBitTransfer

/-! Identify a partner from the same environment. Frequencies change
in proportion to the expected probability of a correct choice. -/
namespace Unification.Signalling.SharedReader
open Lean.Grind Std
variable {R : Type} [CommRing R]

def agree (x y : R) := x*y + (1-x)*(1-y)

/-- Twice the probability of success with fair ties. The two arguments
indicate whether the shared and independent candidates agree with us. -/
def points (a b : R) := 2*a*(1-b)+a*b+(1-a)*(1-b)

theorem tie (a b : R) : points a b = 1+a-b := by
  unfold points
  grind

/-- Four times the excess match probability of a shared environment
over independent environments. -/
theorem excess (x y u v : R) :
    2*(agree x u+agree y v) -
      (agree x u+agree x v+agree y u+agree y v) = 2*(y-x)*(v-u) := by
  unfold agree
  grind

/-- z is our next mean, m our current mean, w our second moment,
and t the mean of the population supplying both candidates. -/
theorem change {m w t z : R} (h : (2+t*m)*z = 2*m+t*w) :
    (2+t*m)*(z-m) = t*(w-m*m) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem rise {m w t z : R} (h : (2+t*m)*z = 2*m+t*w)
    (variance : m*m ≤ w) (partner : 0 ≤ t) (den : 0 < 2+t*m) :
    m ≤ z := by
  have := change h
  have := OrderedRing.mul_le_mul_of_nonneg_left variance partner
  by_cases bad : z < m
  · have := OrderedRing.mul_pos den (show 0 < m-z by grind)
    grind
  grind

/-- Contraction of rival odds, without division. a and b are the leading
and competing contrasts, t is the partner mean, u and v are successive odds. -/
theorem odds {a b t g u v : R} (h : (2+t*a)*v = (2+t*b)*u)
    (lo : 0 < 2+t*a) (hi : 2+t*a ≤ 3) (hu : 0 ≤ u)
    (positive : 0 < g) (gap : g ≤ t*(a-b)) :
    3*v ≤ (3-g)*u := by
  have := OrderedRing.mul_le_mul_of_nonneg_right gap hu
  have := OrderedRing.mul_nonneg (show 0 ≤ g by grind) hu
  have diff : 0 ≤ u-v := by
    by_cases bad : u < v
    · have := OrderedRing.mul_pos lo (show 0 < v-u by grind)
      grind
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right hi diff
  grind

/-- A reset fraction of one in ten thousand, even treating all resets
as losses of the leader. u is prior odds, v after selection, w after reset. -/
theorem reset {u v w : R} (selection : 500*v ≤ 499*u)
    (dilution : 9999*(1+w) ≤ 10000*(1+v)) :
    9999*w ≤ 9980*u+1 := by grind

theorem invariantOdds {u w : R} (update : 9999*w ≤ 9980*u+1)
    (bound : 19*u ≤ 1) : 19*w ≤ 1 := by grind

end Unification.Signalling.SharedReader

#print axioms Unification.Signalling.SharedReader.excess
#print axioms Unification.Signalling.SharedReader.rise
#print axioms Unification.Signalling.SharedReader.odds
#print axioms Unification.Signalling.SharedReader.reset
