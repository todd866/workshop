import Unification.Signalling.FiniteSurvival

/-! Second moment estimates for changing conditional sampling laws. -/
namespace Unification.Signalling.HistoryResolution
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Centre the unnormalised likelihood ratio r around the total bid ratio m.
Averaging with the reference law cancels the linear term. -/
theorem centre (r m : R) :
    (r-1)*(r-1) = (r-m)*(r-m)+2*(m-1)*(r-m)+(m-1)*(m-1) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Summing at the conditional mean z shows that hiding a patch label
cannot increase the mean square. -/
theorem tangent (r z : R) : 2*z*r-z*z ≤ r*r := by
  by_cases h : z ≤ r
  · have := OrderedRing.mul_nonneg (show 0 ≤ r-z by grind) (show 0 ≤ r-z by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ z-r by grind) (show 0 ≤ z-r by grind)
    grind

/-- Given prefix mass p, prefix likelihood ratio l and conditional
second moment v, the extended contribution has the same bound. -/
theorem extend {p l v d : R} (hp : 0 ≤ p) (hv : v ≤ 1+d) :
    p*l*l*v ≤ (1+d)*(p*l*l) := by
  have hl : 0 ≤ l*l := by have := tangent l 0; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hv (OrderedRing.mul_nonneg hp hl)
  grind

theorem history (s : Nat → R) (d : R) (hd : 0 ≤ d) (start : s 0 ≤ 1)
    (step : ∀ t, s (t+1) ≤ (1+d)*s t) (t : Nat) : s t ≤ (1+d)^t :=
  FiniteSurvival.retention s (1+d) (by grind) start step t

/-- A geometric bound for a block, using the accumulated allowance h. -/
theorem blockStep {v h d : R} (hv : 0 ≤ v) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (old : (1-h)*v ≤ 1) : (1-(h+d))*(v*(1+d)) ≤ 1 := by
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (show 0 ≤ h+d by grind) hd) hv
  grind

/-- For a binary decision with reference probability p and change x,
a bound on its chi-square gives a bound independent of p. -/
theorem decision {p x v : R} (hv : 0 ≤ v) (h : x*x ≤ v*p*(1-p)) :
    4*x*x ≤ v := by
  have := OrderedRing.mul_nonneg hv (show 0 ≤ (2*p-1)*(2*p-1) by
    have := tangent (2*p-1) 0
    grind)
  grind

end Unification.Signalling.HistoryResolution

#print axioms Unification.Signalling.HistoryResolution.history
#print axioms Unification.Signalling.HistoryResolution.decision
