import Unification.Signalling.EchoRelative

/-! Two different uses of one paid binary state over successive exchanges. -/
namespace Unification.Signalling.EchoContinuity

-- With identical end and start positions, the old flag is precisely
-- the event which reverses the next reader's trace at position zero.
theorem correct (hit : Bool) (previousEnd currentStart : Nat)
    (carry : currentStart = previousEnd) :
    ((hit ^^ decide (currentStart = 0)) ^^ decide (previousEnd = 0)) = hit := by
  subst currentStart
  cases hit <;> cases decide (previousEnd = 0) <;> rfl

-- Integer propagation of a payoff column. The positive denominator
-- is common to all starts and need not enter a sign test.
def step {I : Type} (row : I → List (I × Nat)) (v : I → Int) (i : I) : Int :=
  ((row i).map fun p => (p.2 : Int)*v p.1).sum

theorem nonneg {I : Type} (row : I → List (I × Nat)) (v : I → Int)
    (h : ∀ i, 0 ≤ v i) (i : I) : 0 ≤ step row v i := by
  unfold step
  induction row i with
  | nil => simp
  | cons p xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (h p.1)) ih

theorem later {I : Type} (row : I → List (I × Nat)) (v : Nat → I → Int)
    (update : ∀ n, v (n+1) = step row (v n)) (h : ∀ i, 0 ≤ v 0 i)
    (n : Nat) (i : I) : 0 ≤ v n i := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih =>
    rw [update]
    exact nonneg row _ ih i

-- Cumulative scaled gains stay positive when later increments are
-- nonnegative. Apply after the finite prefix has been checked.
theorem persists (c d : Nat → Int)
    (base : 0 < c 0) (rest : ∀ n, 0 ≤ d n)
    (update : ∀ n, c (n+1) = 8192*c n+d n) (n : Nat) : 0 < c n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [update]
    have := rest n
    omega

-- In stationary operation the alternating error is 1663/8192.
-- e corruptions per d writes and surcharge c/d per exchange.
theorem cheaper (e d c : Nat) :
    65536*(10*e+c) <
      10*(16384+8192-2*EchoRelative.errors 0 2)*d ↔
    8192*(10*e+c) < 10*1663*d := by
  have h : EchoRelative.errors 0 2 = 5636 := by decide
  rw [h]
  omega

end Unification.Signalling.EchoContinuity
