import Unification.Signalling.EchoResidence

/-! State-dependent balanced arrivals. Compare actions before
averaging over the population state. All expressions scaled by four. -/
namespace Unification.Signalling.EchoBoundary
open Lean.Grind Std

variable {R : Type} [CommRing R]

-- x,y are the selected marginal frequencies, z is the probability
-- of a combined offspring. The diagonal contribution has weight w.
def next (k x y z u v w : R) : R :=
  4*u*((100-k)*(x+y)+k) +
  v*(4*(100-k)*(99-k)*x*y + 2*(100-k)*k*(x+y) + k*k) +
  4*w*(100-k)*z

theorem change (k t x y z u v w : R) :
    next t x y z u v w - next k x y z u v w =
    (k-t)*((4*u-2*v*(100-k-t))*(x+y) + 4*v*(199-k-t)*x*y
           -4*u-v*(k+t)+4*w*z) := by
  unfold next
  grind

-- The action differs only when the count is positive. A cost bounded
-- independently of count can then be charged once per carrier.
theorem present (d a b loss : Int) (hd : 1 ≤ d) (hl : 0 ≤ loss)
    (h : a*d-loss ≤ b) : (a-loss)*d ≤ b := by
  have p := Int.mul_le_mul_of_nonneg_left hd hl
  rw [Int.sub_mul]
  simp only [Int.mul_one] at p
  omega

-- After clearing denominators, the adjustment is paid only on the
-- combined count, even when it is negative.
theorem absorb (price adjustment d v nextV floor : Int)
    (h : floor ≤ price*d+nextV-v) (delta : Int) (hd : adjustment*d ≤ delta) :
    floor ≤ (price-adjustment)*d+(nextV+delta)-v := by
  rw [Int.sub_mul]
  omega

end Unification.Signalling.EchoBoundary
