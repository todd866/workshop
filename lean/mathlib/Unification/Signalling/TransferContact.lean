import Unification.Signalling.TransferConsent

/-! Continuing access to a shared reserve under bilateral maintenance. -/
namespace Unification.Signalling.TransferContact
open Lean.Grind Std

-- A claim equal to the private balance is displaced exactly by a
-- partner's middle claim taking priority. The middle band is sharp.
theorem edge (b y : Nat) :
    TransferConsent.awards b b y true true =
      if b < y ∧ y ≤ 2*b then 1 else 2 := by
  simp [TransferConsent.awards, TransferRation.fits]
  grind

theorem worst (b x y : Nat) :
    TransferConsent.awards b x y false true +
      TransferConsent.awards b b y true true ≤
    TransferConsent.awards b x y true true + 2 := by
  simp [TransferConsent.awards, TransferRation.fits]
  grind

theorem gap (L I s S d h r : Rat)
    (linked : L = s+S+d*(h*L+(1-h)*I))
    (idle : I = s+d*(r*L+(1-r)*I)) :
    (L-I)*(1-d*(h-r)) = S := by grind

theorem threshold (z d h r v S T : Rat)
    (eq : z*(1-d*(h-r)) = S) (pos : 0 < 1-d*(h-r)) :
    T ≤ d*(h-v)*z ↔ T ≤ d*((h-v)*S+(h-r)*T) := by
  have id : (d*(h-v)*z-T)*(1-d*(h-r)) = d*((h-v)*S+(h-r)*T)-T := by
    have := congrArg (fun w => d*(h-v)*w) eq
    grind
  constructor
  · intro a
    have := Rat.mul_nonneg (show 0 ≤ d*(h-v)*z-T by grind)
      (show 0 ≤ 1-d*(h-r) by grind)
    grind
  · intro a
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_pos (show 0 < T-d*(h-v)*z by grind) pos
    grind

-- With two independent supports and failure probability q per support,
-- joint failure is q². A unilateral withdrawal leaves one support.
def incentive (q S T r : Rat) := (q-q*q)*S+(1-q*q-r)*T

theorem peak (q u S T r : Rat) (vertex : 2*(S+T)*u = S) :
    incentive u S T r - incentive q S T r = (S+T)*(q-u)^2 := by
  have := congrArg (fun w => w*(q-u)) vertex
  unfold incentive
  grind

theorem envelope (q S T r : Rat) :
    4*(S+T)*(incentive q S T r - (1-r)*T) =
    S^2 - (2*(S+T)*q-S)^2 := by
  unfold incentive
  grind

-- A one-step inequality for arbitrary expected rewards can be iterated
-- over the remaining horizon, including history-dependent withdrawals.
def total (d : Rat) (u : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total d u n + d^n*u n

theorem bound (d : Rat) (u V : Nat → Rat) (hd : 0 ≤ d)
    (step : ∀ n, u n + d*V (n+1) ≤ V n) (n : Nat) :
    total d u n + d^n*V n ≤ V 0 := by
  induction n with
  | zero => simp [total]; grind
  | succ n ih =>
    have pow : 0 ≤ d^n := by
      clear ih
      induction n with
      | zero => simp; grind
      | succ k hk => rw [Semiring.pow_succ]; exact Rat.mul_nonneg hk hd
    have := Rat.mul_nonneg pow (show 0 ≤ V n - (u n + d*V (n+1)) by have := step n; grind)
    rw [total, Semiring.pow_succ]
    grind

end Unification.Signalling.TransferContact
