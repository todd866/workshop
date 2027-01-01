import Unification.Signalling.EchoReceipt

/-! Survival-weighted receipts and copying with single-entry mutation. -/
namespace Unification.Signalling.EchoInheritance

-- A failed account contributes zero rather than its negative balance.
-- Add ten to each surviving account to dominate this truncation.
theorem stop (b : Nat) (x : Int) (floor : -10 ≤ x) :
    (if 0 ≤ (b : Int)+x then (b : Int)+x+10 else 0) ≤ (b : Int)+10+x := by
  split <;> omega

-- The miss code has probability weights 4,3,1 for +11,0,-10.
def next (f : Nat → Nat) (b : Nat) :=
  4*f (b+11) + 3*f b + (if 10 ≤ b then f (b-10) else 0)

-- Expected terminal payout, multiplied by 8^n.
def payout : Nat → Nat → Nat
  | 0, b => b
  | n+1, b => next (payout n) b

theorem envelope (n b : Nat) :
    4*payout n b ≤ 8^n * (4*b+40+17*n) := by
  induction n generalizing b with
  | zero => simp [payout]
  | succ n ih =>
    have h := ih (b+11)
    have k := ih b
    have l := ih (b-10)
    rw [payout, next, Nat.pow_succ]
    split
    · have e : b-10+10=b := by omega
      rw [← e] at h k ⊢
      grind
    · have : 0 ≤ 8^n * (4*b+17*n) := Nat.zero_le _
      grind

theorem long_horizon (n : Nat) (hn : 19 ≤ n) :
    4*payout (n+1) 0 < 8^(n+1)*(17*(n+1)) := by
  have a := envelope n 11
  have b := envelope n 0
  have pos : 0 < 8^n := Nat.pow_pos (by decide)
  have t := Nat.mul_le_mul_left (8^n) hn
  rw [payout, next, Nat.pow_succ]
  simp only [show ¬10 ≤ (0:Nat) by decide, Nat.zero_add]
  grind

theorem four : 4*payout 4 0 > 8^4*(17*4) := by decide
theorem five : 4*payout 5 0 < 8^5*(17*5) := by decide

-- If expected income per live account is at most one, the stopped
-- potential is bounded by n+10. Mass here is on a fixed common scale.
theorem low_income (v : Nat → Nat) (unit : Nat)
    (initial : v 0 ≤ 10*unit) (step : ∀ n, v (n+1) ≤ v n+unit)
    (n : Nat) : v n ≤ (10+n)*unit := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have := step n
    rw [← Nat.add_assoc, Nat.succ_mul]
    omega

theorem below (n : Nat) (h : 4 ≤ n) : 4*(10+n) < 17*n := by omega

abbrev Table := Bool → Bool → Bool → Bool → Nat

-- Unnormalised offspring counts from four single-entry mutations.
def reproduce (keep : Nat) (income mass : Table) : Table := fun a b z o =>
  let w : Table := fun i j k l => income i j k l * mass i j k l
  keep*w a b z o + w (!a) b z o + w a (!b) z o + w a b (!z) o + w a b z (!o)

def blank : Table := fun a b z o => if a || b || z || o then 0 else 1

theorem first_appearance (k : Nat) (w : Table) :
    let one := reproduce k w blank
    let two := reproduce k w one
    one true false false true = 0 ∧
    two true false false true =
      w false false false true*w false false false false +
      w true false false false*w false false false false := by
  simp [reproduce, blank]

end Unification.Signalling.EchoInheritance
