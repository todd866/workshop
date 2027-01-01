import Unification.Signalling.TransferPrevalence
import Unification.Signalling.TransferOverflow

/-! Algebra for the release clock and proportional reproduction.
All rates, slopes and bounds use common integer scales within each comparison. -/
namespace Unification.Signalling.TransferSpillover

theorem tangentError (distance residual : Nat)
    (h : 1000*distance ≤ 467*distance + 1000*residual) :
    533*distance ≤ 1000*residual := by omega

-- Derivative of the occupied fraction, before division by squared occupancy.
-- x and y are the two release shares with a common denominator x+y.
theorem censusNumerator (x y a b da db : Int) :
    ((x+y)*a+x*da)*(x*a+y*b) -
      x*a*((x+y)*(a-b)+x*da+y*db) =
      ((x+y)*a+x*da)*(y*b) + x*a*((x+y)*b-y*db) := by grind

-- A positive derivative of the first occupancy and negative derivative
-- of the other imply strict census ordering.
theorem ordered (f g df dg : Int) (hf : 0 < f) (hg : 0 < g)
    (hdf : 0 < df) (hdg : dg < 0) :
    0 < df*(f+g)-f*(df+dg) := by
  have h := Int.mul_pos hdf hg
  have k := Int.mul_pos hf (show 0 < -dg by omega)
  have eq : df*(f+g)-f*(df+dg) = df*g+f*(-dg) := by grind
  omega

theorem bothGain (a b ea eb : Int) (he : 0 ≤ eb) (h : 0 < b-eb)
    (k : 0 < a-b-ea-eb) : 0 < a-ea ∧ b+eb < a-ea := by
  omega

theorem decline (x y a b : Nat) (hx : 0 < x) (hy : 0 < y) (h : a < b) :
    x*a*(x+y) < x*(x*a+y*b) := by
  rw [Nat.mul_add, Nat.mul_add x (x*a), Nat.mul_comm (x*a) x,
    Nat.mul_assoc x a y, Nat.mul_comm a y]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left h hy) hx) _

end Unification.Signalling.TransferSpillover
