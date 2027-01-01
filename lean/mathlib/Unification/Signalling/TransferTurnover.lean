import Unification.Signalling.TransferConcurrent

/-! Occupation and recovery under continued turnover. -/
namespace Unification.Signalling.TransferTurnover
open Lean.Grind Std

-- Sum a potential inequality on expected rewards. Policy and distribution
-- may change at each step. Equality is attained if every step is tight.
def total (reward : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total reward n + reward n

theorem bound (reward v : Nat → Rat) (a : Rat)
    (step : ∀ n, reward n + v (n+1) - v n ≤ a) (n : Nat) :
    total reward n + v n - v 0 ≤ (n : Rat)*a := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih =>
    have := step n
    simp only [total]
    grind

theorem attain (reward v : Nat → Rat) (a : Rat)
    (step : ∀ n, reward n + v (n+1) - v n = a) (n : Nat) :
    total reward n + v n - v 0 = (n : Rat)*a := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih =>
    have := step n
    simp only [total]
    grind

-- A protected group has three vacant routes with two eligible readers
-- each. The three pairs of claimants are disjoint.
open TransferConcurrent in
theorem exitCounts :
    4^9 - ((counts 2).1)^3 * 4^3 = 3367 * 4^3 ∧
    4^9 - (4^2 - (counts 2).2)^3 * 4^3 = 3096 * 4^3 ∧
    6*6 = 36 := by decide

-- At equal shock incidence a shorter recovery need not compensate
-- for the increased probability of leaving the protected class.
theorem compareShares (p q x y : Rat) (hp : 0 < p) (hq : 0 < q)
    (a : p*(1+x) = 1) (b : q*(1+y) = 1) :
    p < q ↔ y < x := by
  have id : q-p = p*q*(x-y) := by
    have := congrArg (fun z => q*z) a
    have := congrArg (fun z => p*z) b
    grind
  have pos := Rat.mul_pos hp hq
  constructor
  · intro h
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ p*q by grind) (show 0 ≤ y-x by grind)
    grind
  · intro h
    have := Rat.mul_pos pos (show 0 < x-y by grind)
    grind

end Unification.Signalling.TransferTurnover
