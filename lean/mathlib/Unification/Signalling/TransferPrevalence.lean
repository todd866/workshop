import Unification.Signalling.TransferHorizon

/-! Stationary encounter accounting. Clear denominators before applying these lemmas. -/
namespace Unification.Signalling.TransferPrevalence

-- A common reset of mass 27/64 gives the duration bound after summing survival.
theorem duration (scale durationMass : Nat)
    (balance : 64 * durationMass ≤ 64 * scale + 37 * durationMass) :
    27 * durationMass ≤ 64 * scale := by omega

-- A residual enclosure with a rounded-up contraction constant.
theorem enclosure (distance error : Nat)
    (h : 1000 * distance ≤ 737 * distance + 1000 * error) :
    263 * distance ≤ 1000 * error := by omega

-- Net returns and the common comparison rate are scaled to the same units.
theorem rateOrder (a b da db c : Nat) (ha : c * da < a) (hb : b < c * db)
    (pa : 0 < da) (pb : 0 < db) : b * da < a * db := by
  calc
    b * da < c * db * da := Nat.mul_lt_mul_of_pos_right hb pa
    _ = c * da * db := Nat.mul_right_comm c db da
    _ < a * db := Nat.mul_lt_mul_of_pos_right ha pb

-- Cross-multiplied comparison of new and old shares under proportional reproduction.
theorem increase (x y a b : Nat) (px : 0 < x) (py : 0 < y) (h : b < a) :
    x * (x * a + y * b) < (x * a) * (x + y) := by
  rw [Nat.mul_add, Nat.mul_add (x * a), Nat.mul_comm (x * a) x,
    Nat.mul_assoc x a y, Nat.mul_comm a y]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left h py) px) _

end Unification.Signalling.TransferPrevalence
