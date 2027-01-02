import Unification.Signalling.TransferReciprocity

namespace Unification.Signalling.TransferSelfStock

-- Multiply the conditional second moment of the unnormalised weighted
-- sum by 420. c is self weight, r and m are sum and sum of squares
-- of other weights. z/s is squared standardised own stock.
theorem conditionalMoment (c r m z s : Int) :
    420*c*c*z - 40*c*r*z + 20*m*(22*s-z) + (r*r-m)*(2*z-22*s) =
    (21*s-z)*(22*(m+c*c)-(r+c)*(r+c)) + (z-s)*(21*c-r)*(21*c-r) := by
  grind

-- Twenty times an affine difference of two fee ceilings, with all
-- common denominators cleared. a and b are differences at 1 and 21.
def gap (a b z s : Int) := (21*s-z)*a + (z-s)*b

theorem upperPiece (a b z s : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : s ≤ z) (hi : z ≤ 21*s) : 0 ≤ gap a b z s := by
  exact Int.add_nonneg (Int.mul_nonneg (by omega) ha) (Int.mul_nonneg (by omega) hb)

theorem lowerPiece (a b z s : Int) (ha : 0 ≤ a) (hc : 0 ≤ gap a b 2 5)
    (lo : 2*s ≤ 5*z) (hi : z ≤ s) : 0 ≤ gap a b z s := by
  have h := Int.mul_nonneg (show 0 ≤ s-z by omega) hc
  have k := Int.mul_nonneg (show 0 ≤ 5*z-2*s by omega) ha
  have eq : 3*gap a b z s = (s-z)*gap a b 2 5 + 20*((5*z-2*s)*a) := by
    unfold gap
    grind
  omega

theorem noise (a b z s q t : Int) :
    gap a b ((t-q)*s+q*z) (t*s) =
    (t-q)*(20*s*a) + q*gap a b z s := by
  unfold gap
  grind

theorem feeBoundary (x s q t : Int) :
    5000*s*t < (t-q)*(5544*s)+q*x ↔ q*(5544*s-x) < 544*s*t := by
  have e : (t-q)*(5544*s)+q*x - 5000*s*t = 544*s*t-q*(5544*s-x) := by grind
  omega

-- For any fixed deviation the gain from staying is additive in the
-- unnormalised posterior masses. Strict stability survives pooling.
theorem pool (a b z s w t : Int) (left : 0 < gap a b z s)
    (right : 0 < gap a b w t) : 0 < gap a b (z+w) (s+t) := by
  have h : gap a b (z+w) (s+t) = gap a b z s + gap a b w t := by
    unfold gap
    grind
  omega

end Unification.Signalling.TransferSelfStock
