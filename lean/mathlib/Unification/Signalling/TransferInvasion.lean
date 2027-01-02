import Unification.Signalling.TransferSelfStock

namespace Unification.Signalling.TransferInvasion

-- Gains relative to sharing, scaled by 22 times a common denominator.
-- r/t is the pooled share, v the focal gain, g the sum over all members.
def score (v g r t : Int) := 22*(t-r)*v+r*g

theorem boundary (v g r t : Int) :
    0 < score v g r t ↔ r*(22*v-g) < t*(22*v) := by
  have h : score v g r t = t*(22*v)-r*(22*v-g) := by unfold score; grind
  omega

-- A comparison at two pool shares suffices throughout their interval.
-- a,b,r have common positive denominator t.
theorem between (v g a b r t : Int) (ab : a < b) (lo : a ≤ r) (hi : r ≤ b)
    (left : score v g a t ≤ 0) (right : score v g b t ≤ 0) :
    score v g r t ≤ 0 := by
  have h : (b-a)*score v g r t =
      (b-r)*score v g a t + (r-a)*score v g b t := by unfold score; grind
  have l := Int.mul_nonneg (show 0 ≤ b-r by omega) (show 0 ≤ -score v g a t by omega)
  have u := Int.mul_nonneg (show 0 ≤ r-a by omega) (show 0 ≤ -score v g b t by omega)
  rw [Int.mul_neg] at l u
  by_cases hc : score v g r t ≤ 0
  · exact hc
  have := Int.mul_pos (show 0 < b-a by omega) (show 0 < score v g r t by omega)
  omega

theorem difference (v g w h r t : Int) :
    score (v-w) (g-h) r t = score v g r t - score w h r t := by
  unfold score
  grind

-- Separate actions for two positive-probability cue classes strictly
-- improve on either common action when their weighted gains differ in sign.
theorem split (x y : Int) (hx : 0 < x) (hy : y < 0) :
    max 0 (x+y) < max 0 x + max 0 y := by omega

theorem sameAction (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max 0 (x+y) = max 0 x + max 0 y := by omega

end Unification.Signalling.TransferInvasion
