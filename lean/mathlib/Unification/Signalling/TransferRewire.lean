import Unification.Signalling.TransferNetwork

/-! Loss-triggered changes to one connection. -/
namespace Unification.Signalling.TransferRewire
open Lean.Grind Std

-- Number of trigger outcomes in six assignments times n noise outcomes.
def rate (n k losses : Nat) := (6-losses)*k + losses*(n-k)

theorem trigger (n k losses : Nat) (h : losses ≤ 6) (e : 2*k ≤ n) :
    rate n k losses = 6*k + losses*(n-2*k) := by
  have a := congrArg (fun z => z*k) (show 6-losses+losses=6 by omega)
  have b := congrArg (fun z => losses*z) (show n-k=(n-2*k)+k by omega)
  unfold rate
  simp only [Nat.add_mul, Nat.mul_add] at a b
  omega

theorem privateRate (n k : Nat) (h : k ≤ n) : rate n k 3 = 3*n := by
  unfold rate
  omega

-- Equal proposal counts in the two directions. Rescale all inverse
-- rates by the same positive common factor.
theorem balance (wi wj ri rj moves total : Nat)
    (i : wi*ri = total) (j : wj*rj = total) :
    wi*(ri*moves) = wj*(rj*moves) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, i, j]

-- Multiplying the majority test by the three positive denominators.
theorem cleared (n k : Int) :
    (n+4*k)*(n+k)*n - (36*k*(n+k)*n + 90*k*(n+4*k)*n + 36*k*(n+4*k)*(n+k)) =
      n^3 - (157*k*n^2 + 572*k^2*n + 144*k^3) := by grind

def penalty (n k : Nat) := 157*k*n^2 + 572*k^2*n + 144*k^3

theorem rising (n k j : Nat) (p : 0 < n) (h : k < j) :
    penalty n k < penalty n j := by
  have h1 := Nat.mul_lt_mul_of_pos_right (show 157*k < 157*j by omega)
    (show 0 < n^2 by exact Nat.pow_pos p)
  have h2 := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 572 (Nat.pow_le_pow_left (Nat.le_of_lt h) 2))
  have h3 := Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left (Nat.le_of_lt h) 3)
  unfold penalty
  omega

theorem bracket :
    penalty 1000000 6227 < 1000000^3 ∧ 1000000^3 < penalty 1000000 6228 := by decide

-- A four-step route with at most 21 credits lost at each step.
theorem runway (left b C : Nat) (ready : 225+21*(left+1) ≤ b) (cap : b ≤ C)
    (gain debit : Nat) (bound : debit ≤ gain+21) :
    225+21*left ≤ min C (b+gain-debit) := by omega

end Unification.Signalling.TransferRewire
