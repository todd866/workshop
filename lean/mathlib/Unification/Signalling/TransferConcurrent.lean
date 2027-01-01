import Unification.Signalling.TransferMaintenance

/-! Concurrent attempts to occupy the three vacant routes. -/
namespace Unification.Signalling.TransferConcurrent
open TransferMaintenance

-- Include every delayed contact, even if its proposal later fails.
theorem participants (b g d : Nat) :
    missing b g d = min 9 (draw b g d) := by
  unfold missing available draw
  omega

def extras (claims : List Nat) : Nat :=
  match claims with
  | [] => 0
  | x :: xs => (min 9 x - 1) + extras xs

def bill (fee : Nat) (claims : List Nat) : Nat :=
  match claims with
  | [] => 0
  | x :: xs => x + fee*(min 9 x - 1) + bill fee xs

theorem cost (fee : Nat) (xs : List Nat) :
    bill fee xs = xs.sum + fee * extras xs := by
  induction xs with
  | nil => simp [bill, extras]
  | cons x xs ih =>
    simp only [bill, extras, ih, List.sum_cons, Nat.mul_add]
    omega

theorem affordable (xs : List Nat) (a b budget : Nat) (le : a ≤ b)
    (ok : bill b xs ≤ budget) : bill a xs ≤ budget := by
  rw [cost] at ok ⊢
  have := Nat.mul_le_mul_right (extras xs) le
  omega

-- No more than four neighbours can choose a given vacant route.
-- A uniform twelve-way ticket splits a tie without rounding.
theorem tickets (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 4) :
    n*(12/n) = 12 := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

-- For k eligible movers, one of four options points to this vacancy.
-- The recurrences count zero and exactly one proposal, respectively.
def counts : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 => (3*(counts k).1, (counts k).1+3*(counts k).2)

theorem singleVacancy (k : Nat) :
    (counts k).1 = 3^k ∧ 3*(counts k).2 = k*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [counts, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    rw [ih.1]
    rw [← Nat.mul_assoc k (3^k) 3]
    have := ih.2
    omega

theorem collision (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 4) :
    (counts k).2 < 4^k - (counts k).1 := by
  have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl <;> decide

end Unification.Signalling.TransferConcurrent
