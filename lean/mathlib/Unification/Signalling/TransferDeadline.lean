import Unification.Signalling.TransferReach

/-! Exact fair-bit sampling of a symmetric repair law. -/
namespace Unification.Signalling.TransferDeadline
open Lean.Grind Std

-- At one depth, a is the ordinary pattern count and b is the burst count.
theorem budget (m a b ca cb : Nat) (ha : a ≤ ca) (hb : b ≤ cb) :
    m*a+b ≤ m*ca+cb := Nat.add_le_add (Nat.mul_le_mul_left m ha) hb

theorem quota (used copies den : Nat) (pos : 0 < den) (safe : used*den ≤ copies) :
    used ≤ copies / den := (Nat.le_div_iff_mul_le pos).2 safe

-- Doubling the number of prefixes leaves room for at most one new leaf per label.
theorem digit (copies den : Nat) (pos : 0 < den) :
    2*copies/den = 2*(copies/den) ∨ 2*copies/den = 2*(copies/den)+1 := by
  have e := Nat.mod_add_div copies den
  have h := Nat.mod_lt copies pos
  have lo : 2*(copies/den) ≤ 2*copies/den := by
    apply (Nat.le_div_iff_mul_le pos).2
    rw [Nat.mul_assoc, Nat.mul_comm (copies/den) den]
    omega
  have hi : ¬ (2*(copies/den)+2 ≤ 2*copies/den) := by
    rw [Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (copies/den) den]
    omega
  omega

-- The frontier never needs to enumerate the labels.
theorem frontier (m a b da db left now next : Nat)
    (before : m*a+b+left = now)
    (after : m*(2*a+da)+(2*b+db)+next = 2*now) :
    m*da+db+next = 2*left := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc] at after
  omega

theorem oddFactor (k : Nat) : ∀ q : Nat, 2^k ≠ 29*q := by
  induction k with
  | zero => intro q; simp; omega
  | succ k ih =>
    intro q
    rw [Nat.pow_succ]
    have := ih (q/2)
    omega

theorem noFixedBudget (k : Nat) (burst : Nat) : 2^k ≠ 116*burst := by
  have := oddFactor k (4*burst)
  omega

-- Use the previous construction's fairness constraint to recover the denominator.
theorem required (p : Rat) (fair : p*115+(1-p)*57 = 115/2) :
    116*p = 1 := by
  have h := TransferReach.pulse 57 p (by grind)
  grind

-- When each ordinary label has probability 1/d, independence of finishing
-- forces the completed prefix count to be a multiple of d.
theorem blind (d used done depth : Nat) (pos : 0 < d) (fit : done ≤ depth)
    (independent : used*d = done) : done ≤ (depth/d)*d := by
  have h := quota used depth d pos (by omega)
  rw [← independent]
  exact Nat.mul_le_mul_right d h

end Unification.Signalling.TransferDeadline
