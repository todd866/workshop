import Mathlib

namespace KitDirection

-- a and b count useful motion at either end, regardless of orientation.
def together (a b : ℕ) := max a b

theorem split_cost (a b : ℕ) : a+b = together a b + min a b := by
  unfold together
  omega

theorem local_bound (a b n : ℕ) (same : Bool) (ha : a ≤ n) (hb : b ≤ n)
    (hs : same = false → a+b ≤ n) :
    together a b + (if same then 0 else min a b) ≤ n := by
  cases same <;> simp [together] at * <;> omega

theorem separation (x y u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1)
    (hv : -1 ≤ v ∧ v ≤ 1) (pair : u = 0 ∨ v = 0 ∨ u = v) :
    (x+u)-(y+v) ≤ x-y+1 := by omega

-- An aligned edge has just enough contacts to serve its busier end.
-- A mismatched edge must have at least one solo.
theorem regret (n solo wrong a b excess : ℕ)
    (use : 2*n = a+b+solo+2*wrong)
    (budget : n = together a b + excess)
    (needed : Nat.dist a b ≤ solo) :
    wrong ≤ excess := by
  unfold together at budget
  unfold Nat.dist at needed
  omega

theorem barrier {E : Type} (cut : Finset E) (capacity : E → ℕ)
    (d : ℕ) (hd : ∀ e ∈ cut, d ≤ capacity e) :
    cut.card*d ≤ ∑ e ∈ cut, capacity e := by
  simpa using (Finset.sum_le_sum hd)

theorem viable_ratio (q : ℝ) (hq : 0 < q) (c k : ℕ) :
    q^(c+k) / q^c = q^k := by
  rw [pow_add]
  field_simp

theorem one_more_edge (z r p : ℝ) (h : z*p = 1)
    (hr : 0 ≤ r) :
    (z+z*r)*(p/(1+r)) = 1 := by
  have hn : 1+r ≠ 0 := by linarith
  field_simp
  nlinarith

theorem majority (z p : ℝ) (hz : 0 < z) (h : z*p = 1) :
    1/2 < p ↔ z < 2 := by
  rw [← mul_lt_mul_iff_right₀ hz, h]
  constructor <;> intro h' <;> linarith

end KitDirection

namespace KitDirection

def base (d : ℕ) (b : Bool) := d + b.toNat

theorem equal_target (d : ℕ) (b : Bool) (hd : 0 < d) :
    2*d = base d b + (d-b.toNat) ∧ d-1 ≤ d-b.toNat := by
  cases b <;> simp [base] <;> omega

theorem first_and_last (d n solo wrong pairs : ℕ) (b : Bool)
    (count : n = solo+pairs) (use : 2*n = 2*d+solo+2*wrong)
    (first : b → 0 < solo) :
    base d b + wrong ≤ n := by
  cases b <;> simp [base] at * <;> omega

theorem at_minimum (d n solo wrong pairs : ℕ) (b : Bool)
    (count : n = solo+pairs) (use : 2*n = 2*d+solo+2*wrong)
    (first : b → 0 < solo) (tight : n = base d b) :
    wrong = 0 ∧ solo = 2*b.toNat := by
  have := first_and_last d n solo wrong pairs b count use first
  unfold base at *
  omega

theorem sign_flip (a b : Bool) : ((!a) == (!b)) = (a == b) := by
  cases a <;> cases b <;> decide

end KitDirection
