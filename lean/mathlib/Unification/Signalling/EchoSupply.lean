import Unification.Signalling.EchoClaim

/-! Shared write slots, a recruitment surplus and the limiting memory margin. -/
namespace Unification.Signalling.EchoSupply
open Lean.Grind Std DefensiveEcho EchoRegeneration
variable {R : Type} [CommRing R]

-- x is both the probability of a denied claim and of a denied phase write.
theorem ledger (c a m x next : R) (ha : 2*a = 1)
    (hn : next = step c a m - x) :
    2*(x+next-m) = vote (c*m)-m := by unfold step at hn; grind

theorem peak (t u : R) :
    t^2*(4*t-3) - (vote u - 6*t*(1-t)*u) = (u-t)^2*(2*u+4*t-3) := by
  unfold vote
  grind

theorem phase (x b r : R) (hr : 13*r = 10*(1-x)) :
    104*(5*b-advance r b) = 5*b*((1-x)*(8*b-3)^2+105*x-1) := by
  unfold advance
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem bound (t u m : R) (ht : 3 ≤ 4*t) (hu : 0 ≤ u)
    (low : 6*t*(1-t)*u ≤ m) :
    vote u - m ≤ t^2*(4*t-3) := by
  have sq : 0 ≤ (u-t)^2 := by
    by_cases h : 0 ≤ u-t
    · have := OrderedRing.mul_nonneg h h
      grind
    · have h' : 0 ≤ t-u := by grind
      have := OrderedRing.mul_nonneg h' h'
      grind
  have := OrderedRing.mul_nonneg sq (show 0 ≤ 2*u+4*t-3 by grind)
  have := peak t u
  grind

theorem budget (c a m x next t : R) (ha : 2*a = 1)
    (hn : next = step c a m - x) (ht : 3 ≤ 4*t) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (low : 6*t*(1-t)*c ≤ 1) (cut : 105*t^2*(4*t-3) = 2) :
    105*(x+next-m) ≤ 1 := by
  have l := ledger c a m x next ha hn
  have y := OrderedRing.mul_nonneg (show 0 ≤ 1-6*t*(1-t)*c by grind) hm
  have z := bound t (c*m) m ht (OrderedRing.mul_nonneg hc hm) (by grind)
  grind

end Unification.Signalling.EchoSupply
#print axioms Unification.Signalling.EchoSupply.budget
#print axioms Unification.Signalling.EchoSupply.phase
