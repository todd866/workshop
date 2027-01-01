import Unification.Signalling.EchoTransit

/-! Which one-bit dynamics can distinguish one tick from two? -/
namespace Unification.Signalling.EchoTimer
open Lean.Grind Std

-- All binary update tables are allowed. The timer starts at the exchange.
theorem distinct (f : Bool → Bool) :
    f false ≠ f (f false) ↔ f = Bool.not := by
  constructor
  · intro h
    funext x
    cases hx : f false <;> cases hy : f true <;> cases x <;> simp_all
  · intro h
    rw [h]
    decide

-- With a uniform independent phase there are as many matching
-- starts at each delay, for any chosen response.
def hits (f : Bool → Bool) (a : Bool) : Nat :=
  (if f false = a then 1 else 0) + (if f true = a then 1 else 0)

theorem no_reset (f : Bool → Bool) (a : Bool) :
    hits f a = hits (fun x => f (f x)) a := by
  unfold hits
  cases hx : f false <;> cases hy : f true <;> cases a <;> simp_all

-- In units of 1/8192, each wrong entry costs the probability
-- imbalance times 10, averaged over the two equally likely delays.
-- t is the numerator over 4096 of the joint error and flag.
def penalty (t : Nat) (flag : Bool) : Nat :=
  if flag then 5 * (max t (1024-t) - min t (1024-t))
  else 5 * (1024+2*t)

theorem gaps :
    penalty 16 true = 4960 ∧ penalty 625 true = 1130 ∧
    penalty 16 false = 5280 ∧ penalty 625 false = 11370 := by decide

-- Without distinguishable states each flagged trace value forces
-- at least one wrong entry over the two delays. The trace itself is
-- fair, so use twice the payoff scale when counting the two entries.
theorem shared_action (a b : Bool) :
    2*1130 ≤ (if a then 4960 else 1130) + (if b then 4960 else 1130) := by
  cases a <;> cases b <;> decide

theorem retained :
    65898*(10000-11) > 65792*(10000-5) ∧
    65898*(1000-11) < 65792*(1000-5) := by decide

end Unification.Signalling.EchoTimer
