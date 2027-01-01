import Unification.Signalling.TransferFounder

/-! A parental gate and a finite number of independent funding pools. -/
namespace Unification.Signalling.TransferSiblings
open Lean.Grind Std TransferFounder

-- The original slot mean is h*x. Sharing the funding event across
-- siblings changes the probability of success but preserves that mean.
theorem penalty (h x : Rat) :
    4*(survive (h*x)-h*survive x) = h*(1-h)*x^2 := by
  unfold survive
  grind

theorem monotone (x y : Rat) (lo : x ≤ y) (hi : y ≤ 2) :
    survive x ≤ survive y := by
  have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 4-x-y by grind)
  unfold survive
  grind

-- Conditional on the live fraction f, thin both parent counts before
-- applying the earlier reciprocal increment. T is next expected size.
theorem nextBound (S f T U V : Rat) (mass : T ≤ 2*(f*S)) (l : U ≤ V)
    (step : 2*(f*S)*(V-U) ≤ 9*U*V) :
    T*(V-U) ≤ 9*U*V := by
  have := Rat.mul_nonneg (show 0 ≤ 2*(f*S)-T by grind) (show 0 ≤ V-U by grind)
  grind

-- Exposure to the same pool correlates two otherwise independent parents.
theorem common (h same : Rat) :
    same*h + (1-same)*h*h - h*h = same*h*(1-h) := by grind

-- Summing the shifted upper bound avoids a uniform floor on live fractions.
theorem shifted (R B : Nat → Rat) (zero : B 0 = 0)
    (step : ∀ t, R t-R (t+1) ≤ 9*(B (t+1)-B t)) (n : Nat) :
    R 0 ≤ R n + 9*B n := by
  induction n with
  | zero => grind
  | succ n ih => have := step n; grind

-- In n independent rounds with blackout probability b, compare the
-- block hazard with n*b without any infinite-product assumptions.
theorem block (b : Rat) (lo : 0 ≤ b) (hi : b ≤ 1) (n : Nat) :
    0 ≤ (1-b)^n ∧ 1-(n:Rat)*b ≤ (1-b)^n ∧
      (1+(n:Rat)*b)*(1-b)^n ≤ 1 := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have k : 0 ≤ (n:Rat) := by grind
    have h : 0 ≤ 1-b := by grind
    have a := Rat.mul_nonneg ih.1 h
    have d := Rat.mul_nonneg (show 0 ≤ (1-b)^n-(1-(n:Rat)*b) by grind) h
    have e := Rat.mul_nonneg (Rat.mul_nonneg k lo) lo
    have f := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n:Rat)+1 by grind)
      (Rat.mul_nonneg lo lo)) ih.1
    rw [Semiring.pow_succ]
    grind

end Unification.Signalling.TransferSiblings
