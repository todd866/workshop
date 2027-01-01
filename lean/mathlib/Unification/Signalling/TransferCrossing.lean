import Unification.Signalling.TransferFidelity

/-! A small-step route to a profitable copier and a finite supply bound. -/
namespace Unification.Signalling.TransferCrossing
open Lean.Grind Std

-- Unnormalised mass at adjacent levels, measured against a reset lineage.
theorem path (mass : Nat → Nat → Rat) (w : Rat) (hw : 0 ≤ w)
    (start : mass 0 0 = 1) (n : Nat)
    (advance : ∀ i, i < n → w * mass i i ≤ mass (i+1) (i+1)) :
    w^n ≤ mass n n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have prior := ih (fun i hi => advance i (by omega))
    have := Rat.mul_nonneg hw (show 0 ≤ mass n n-w^n by grind)
    have := advance n (by omega)
    rw [Semiring.pow_succ]
    grind

-- With symmetric splitting of a total mutation probability mu, a
-- nonmutating descendant at the witness covers the reference charge.
theorem retention (mu : Rat) :
    (1 + (12/1000 : Rat)*(729/1000)) ≤ (1-mu)*(1+1/100) ↔
    1010000*mu ≤ 1252 := by grind

-- Bound the expected exponential weight of one offspring, conditional
-- on a parent with weight w. A blocked downward step can stay in place.
theorem child (w up down u t : Rat)
    (rise : up ≤ t*w) (fall : down ≤ w) (hu : 0 ≤ u) :
    u*up + u*down + (1-2*u)*w ≤ (1+u*(t-1))*w := by
  have := Rat.mul_nonneg hu (show 0 ≤ t*w-up by grind)
  have := Rat.mul_nonneg hu (show 0 ≤ w-down by grind)
  grind

theorem moment (M : Nat → Rat) (R : Rat) (hr : 0 ≤ R)
    (step : ∀ i, M (i+1) ≤ R * M i) (n : Nat) :
    M n ≤ R^n * M 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Rat.mul_nonneg hr (show 0 ≤ R^n * M 0-M n by grind)
    have := step n
    rw [Semiring.pow_succ]
    grind

-- The tangent at zero bounds the selected contrast for either sign.
theorem tangent (z s f : Rat) (eq : (1+s*z)*f = z+s)
    (pos : 0 < 1+s*z) (hs : 0 ≤ s) (cap : s^2 ≤ 1) :
    f ≤ s+(1-s^2)*z := by
  have sq : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ -z by grind)
      grind
  have := Rat.mul_nonneg (Rat.mul_nonneg hs (show 0 ≤ 1-s^2 by grind)) sq
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_pos pos (show 0 < f-(s+(1-s^2)*z) by grind)
  grind

-- At s=1/7, rho=1/2 and price slope 0.012, a stationary mean
-- contrast satisfying the averaged tangent cannot cover the fee here.
theorem excluded (q z : Rat) (hq : 0 < q) (top : q ≤ 3/10)
    (avg : z ≤ q/2*(1/7+(48/49)*z)) :
    z/7 < (12/1000)*q := by
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_nonneg (show 0 ≤ 1-q*(24/49) by grind)
    (show 0 ≤ z-(84/1000)*q by grind)
  have := Rat.mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ 3/10-q by grind)
  grind

end Unification.Signalling.TransferCrossing
