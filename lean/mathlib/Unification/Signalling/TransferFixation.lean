import Unification.Signalling.TransferInstability

/-! Scaled inequalities for local extinction. Probability estimates are separate. -/
namespace Unification.Signalling.TransferFixation

-- e is distance from the pure stationary pairing, y the unwanted fraction.
theorem trap (e y radius noise nextError : Nat)
    (he : e ≤ radius) (hy : 100*y ≤ radius) (hn : 5*noise ≤ radius)
    (h : 8*nextError ≤ 5*e + 104*y + 8*noise) : nextError ≤ radius := by omega

-- The verified relative margin is 1/10^10. Reserve half for perturbations.
theorem absorb (w expected perturbed : Nat)
    (h : 10000000000*expected ≤ 9999999999*w)
    (err : 20000000000*perturbed ≤ 20000000000*expected+w) :
    20000000000*perturbed ≤ 19999999999*w := by omega

-- live is expected weight on paths still in the neighbourhood.
-- paid is cumulative expected weight on first exit paths.
theorem stopped (live paid : Nat → Nat) (start : paid 0 = 0)
    (step : ∀ i, live (i+1) + paid (i+1) ≤ live i + paid i)
    (n : Nat) : live n + paid n ≤ live 0 := by
  induction n with
  | zero => simp [start]
  | succ n ih => exact Nat.le_trans (step n) ih

theorem decay (a b : Nat) (live : Nat → Nat)
    (step : ∀ i, b*live (i+1) ≤ a*live i) (n : Nat) :
    b^n * live n ≤ a^n * live 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      b^(n+1)*live (n+1) = b^n*(b*live (n+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ b^n*(a*live n) := Nat.mul_le_mul_left _ (step n)
      _ = a*(b^n*live n) := by rw [Nat.mul_left_comm]
      _ ≤ a*(a^n*live 0) := Nat.mul_le_mul_left _ ih
      _ = a^(n+1)*live 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm a (a^n)]

theorem exitBudget (radius prob paid initial : Nat)
    (h : radius*prob ≤ 100*paid) (hle : paid ≤ initial) :
    radius*prob ≤ 100*initial := by omega

end Unification.Signalling.TransferFixation
