import Unification.Signalling.EchoReceipt

/-! A paid stock of sites, including the possibility of no receiver. -/
namespace Unification.Signalling.EchoStock
open EchoReceipt

-- For one count, compare the entire loss on the two movements.
-- h and m are the masses after a first match and a first miss.
def loss (h m : Nat) (change : Bool) :=
  h * misses true change + m * misses false change

theorem choice (h m : Nat) :
    loss h m true ≤ loss h m false ↔ m ≤ h := by
  simp [loss, misses]
  omega

def copies : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | n+1, k+1 => copies n k + copies n (k+1)

-- Common denominator 2 * 4^n. An occupied site has weight 3 on
-- match and 1 on miss. Empty sites have the opposite weights.
def row (n k : Nat) (change : Bool) :=
  copies n k * loss (3^k) (3^(n-k)) change

def bill (n : Nat) (rule : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => bill n rule k + row n k (rule k)

def best (n k : Nat) := decide (3^(n-k) ≤ (3:Nat)^k)

theorem optimal (n : Nat) (rule : Nat → Bool) (k : Nat) :
    bill n (best n) k ≤ bill n rule k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [bill]
    apply Nat.add_le_add ih
    unfold row
    apply Nat.mul_le_mul_left
    unfold best
    by_cases e : 3^(n-k) ≤ (3:Nat)^k
    · rw [decide_eq_true e]
      cases rule k
      · exact (choice _ _).mpr e
      · exact Nat.le_refl _
    · rw [decide_eq_false e]
      cases rule k
      · exact Nat.le_refl _
      · exact Nat.le_of_not_ge (mt (choice _ _).mp e)

-- Expected cost in 1/8192 units. Each site costs 1/4 on average.
def cost (n : Nat) :=
  10 * bill n (best n) (n+1) * 4^(6-n) + 2048*n

theorem valley :
    cost 1 < cost 0 ∧ cost 1 < cost 2 ∧ cost 3 < cost 1 ∧
    cost 3 < cost 4 ∧ cost 5 < cost 3 ∧ cost 5 < cost 6 := by decide

-- At zero sites only count zero is reached. A constant rule has
-- exactly the same expected movement cost with one site.
theorem unused (b d : Bool) :
    bill 0 (fun _ => b) 1 = bill 0 (fun k => if k = 0 then b else d) 1 ∧
    bill 1 (fun _ => b) 2 = 4 * bill 0 (fun _ => b) 1 := by
  cases b <;> cases d <;> decide

-- Build, empty action and full action are separate binary changes.
-- With the empty action fixed at repeat, either order of the two
-- required mutations contributes offspring in generation two.
theorem two_paths (w0 w1 u : Nat) :
    (w0*u)*w0*u + (w0*u)*w1*u = w0*(w0+w1)*u^2 := by
  grind

end Unification.Signalling.EchoStock
