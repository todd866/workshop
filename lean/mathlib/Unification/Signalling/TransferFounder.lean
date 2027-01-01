import Unification.Signalling.TransferAssembly

/-! Two independent offspring opportunities in a fixed common history. -/
namespace Unification.Signalling.TransferFounder
open Lean.Grind Std

def survive (x : Rat) := 1-(1-x/2)^2

-- x and y are expected numbers of successful branches from each class.
theorem loss (a b x y : Rat) :
    4*((a*x+b*y)-(a*survive x+b*survive y)) = a*x*x+b*y*y := by
  unfold survive
  grind

theorem spread (a b x y : Rat) :
    (a+b)*(a*x*x+b*y*y)-(a*x+b*y)^2 = a*b*(x-y)^2 := by grind

-- The two rows have common scale and their entries differ by at most ninefold.
theorem rows (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let x := 8*(1729*u+271*v)
    let y := 6*(271*u+1729*v)
    x ≤ 9*y ∧ y ≤ 9*x := by
  dsimp only
  grind

theorem cap (a b x y : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xy : x ≤ 9*y) (yx : y ≤ 9*x) :
    (a+b)*(a*x*x+b*y*y) ≤ 9*(a*x+b*y)^2 := by
  have ax := Rat.mul_nonneg ha hx
  have byy := Rat.mul_nonneg hb hy
  have l := Rat.mul_nonneg hb (show 0 ≤ 9*y-x by grind)
  have r := Rat.mul_nonneg ha (show 0 ≤ 9*x-y by grind)
  have := Rat.mul_nonneg ax (show 0 ≤ 9*(a*x+b*y)-(a+b)*x by grind)
  have := Rat.mul_nonneg byy (show 0 ≤ 9*(a*x+b*y)-(a+b)*y by grind)
  grind

theorem half (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 2) :
    x ≤ 2*survive x := by
  have := Rat.mul_nonneg lo (show 0 ≤ 2-x by grind)
  unfold survive
  grind

-- Denominator-cleared bounds on the increment of reciprocal survival.
theorem increment (S U V : Rat) (hv : 0 ≤ V) (h : V ≤ 2*U) (l : U ≤ V)
    (lower : V^2 ≤ 4*S*(V-U)) (upper : 4*S*(V-U) ≤ 9*V^2) :
    U*V ≤ 4*S*(V-U) ∧ 2*S*(V-U) ≤ 9*U*V := by
  have := Rat.mul_nonneg hv (show 0 ≤ V-U by grind)
  have := Rat.mul_nonneg hv (show 0 ≤ 2*U-V by grind)
  grind

-- R is reciprocal projected survival and B accumulates reciprocal
-- expected counts. Sum the one-step estimates over the horizon.
theorem telescope (R B : Nat → Rat) (zero : B 0 = 0)
    (step : ∀ t, B (t+1)-B t ≤ 4*(R t-R (t+1)) ∧
                  2*(R t-R (t+1)) ≤ 9*(B (t+1)-B t)) (n : Nat) :
    B n ≤ 4*(R 0-R n) ∧ 2*(R 0-R n) ≤ 9*B n := by
  induction n with
  | zero => grind
  | succ n ih => have := step n; grind

end Unification.Signalling.TransferFounder
