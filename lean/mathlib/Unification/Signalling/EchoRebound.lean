import Unification.Signalling.EchoPortability

/-! Resource exchange, timing and the value of reading stock. -/
namespace Unification.Signalling.EchoRebound
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- A two-state Markov update sends a probability p to a+(b-a)p.
-- A fixed state readout inherits its multiplier on consecutive increments.
theorem binary (p q r a b k m : R) (h : q = a+(b-a)*p) (i : r = a+(b-a)*q) :
    (k+m*r)-(k+m*q) = (b-a)*((k+m*q)-(k+m*p)) := by
  grind

theorem exchange (x y t : R) : (x+t)+(y-t) = x+y := by grind

-- The middle state returns to the empty end with probability r.
theorem response (r a c z : R) (full : (1-r)*z = c-r*a) :
    r*a+(1-r)*z=c ∧
    (1-r)*(r*(a-c)^2+(1-r)*(z-c)^2)=r*(c-a)^2 := by
  constructor
  · grind
  · have e : (1-r)*(z-c) = r*(c-a) := by grind
    have k := congrArg (fun x : R => x*x) e
    grind

-- Twice stationary success, with a,b,c probabilities of preparing for inflow.
def score (r a b c : R) := r*a + r*(1-b)+(1-r)*b+(1-r)*(1-c)

theorem fixed (r a : R) : score r a a a = 1 := by unfold score; grind

theorem clock (r a b : R) :
    score r a b a = 1 + (a-b)*(2*r-1) := by unfold score; grind

theorem boundary (r a b c : R) :
    score r 1 b 0 - score r a b c = r*(1-a)+(1-r)*c := by unfold score; grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem range (a b : R) (ha : 0 ≤ a) (ua : a ≤ 1) (hb : 0 ≤ b) (ub : b ≤ 1) :
    -1 ≤ b-a ∧ b-a ≤ 1 := by grind

theorem middle (r b : R) (h : 2*r ≤ 1) (u : b ≤ 1) :
    score r 1 b 0 ≤ score r 1 1 0 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-2*r by grind) (show 0 ≤ 1-b by grind)
  unfold score
  grind

theorem high (r b : R) (h : 1 ≤ 2*r) (u : 0 ≤ b) :
    score r 1 b 0 ≤ score r 1 0 0 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 2*r-1 by grind) u
  unfold score
  grind

-- The phase-only optimum uses the same action at both boundaries.
theorem phase_low (r a b : R) (h : 2*r ≤ 1) (l : 0 ≤ a) (u : b ≤ 1) :
    score r a b a ≤ score r 0 1 0 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-2*r by grind) (show 0 ≤ 1+a-b by grind)
  unfold score
  grind

theorem phase_high (r a b : R) (h : 1 ≤ 2*r) (u : a ≤ 1) (l : 0 ≤ b) :
    score r a b a ≤ score r 1 0 1 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 2*r-1 by grind) (show 0 ≤ 1-a+b by grind)
  unfold score
  grind

-- Boundary errors swap empty and full. The middle is recognised.
theorem upkeep_low (r e price fee : R) :
    2*fee < price*(score r (1-e) 1 e - score r 0 1 0) ↔
    2*fee < price*(r-e) := by unfold score; grind

theorem upkeep_high (r e price fee : R) :
    2*fee < price*(score r (1-e) 0 e - score r 1 0 1) ↔
    2*fee < price*(1-r-e) := by unfold score; grind

end Unification.Signalling.EchoRebound
