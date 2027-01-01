import Unification.Signalling.ReaderOverlap

/-! Finite deliveries, one useful capture per member. -/
namespace Unification.Signalling.ReaderSupply
open Lean.Grind Std
open Unification.Signalling.ReaderOverlap
variable {R : Type} [CommRing R]

def capture (p x y : R) := p*(1-x)+(1-p)*(1-y)

theorem net (p q c a b d e x y fee : R)
    (change : 4*(q-p) = gross c a b d e) :
    4*(capture q x y - capture p x y - fee) =
      gross c a b d e * (y-x) - 4*fee := by
  rw [← change]
  unfold capture
  grind

/-- X and Y are current miss probabilities, x and y the per-delivery factors. -/
def increment (x y X Y : R) := (y*Y-x*X)-(Y-X)

theorem next (x y X Y : R) :
    increment x y (x*X) (y*Y) =
      x*increment x y X Y - (y-x)*(1-y)*Y := by
  unfold increment
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem falling {x y X Y : R} (hx : 0 ≤ x) (gap : 0 < y-x)
    (reach : 0 < 1-y) (miss : 0 < Y) (stop : increment x y X Y ≤ 0) :
    increment x y (x*X) (y*Y) < 0 := by
  rw [next]
  have h := OrderedRing.mul_le_mul_of_nonneg_left stop hx
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos gap reach) miss
  grind

theorem noLeak {x X : R} (hx : 0 < 1-x) (miss : 0 < X) :
    0 < increment x 1 X 1 := by
  unfold increment
  have h := OrderedRing.mul_pos hx miss
  grind

/-- X,Y are failure probabilities for the extras after one parcel each. -/
theorem concentrate {r X Y : R} (hr : 0 < r) (hX : 0 < 1-X) (hY : 0 < 1-Y) :
    r*X+r*Y < r+r*X*Y := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos hr hX) hY
  grind

theorem cover {r X : R} (hr : 0 < r) (hX : 0 < X) (h : r ≤ 1) :
    r*X*r < r*X+r := by
  have p := OrderedRing.mul_le_mul_of_nonneg_left h (le_of_lt (OrderedRing.mul_pos hr hX))
  grind

end Unification.Signalling.ReaderSupply
#print axioms Unification.Signalling.ReaderSupply.falling
#print axioms Unification.Signalling.ReaderSupply.concentrate
