import Unification.Signalling.TransferBuffer
import Unification.Signalling.TransferHub

/-! Stock left after exchange can pay the first standby bill. -/
namespace Unification.Signalling.TransferSurplus
open Lean.Grind Std TransferHub

-- One unit per donor, one claim per non-donor. Excess is clipped at intake.
def intake (j cap : Nat) := min cap (j - (3-j))

theorem table (cap : Nat) :
    intake 0 cap = 0 ∧ intake 1 cap = 0 ∧ intake 2 cap = min cap 1 ∧
    intake 3 cap = min cap 3 := by simp [intake]

theorem matched (a b c d e f g h : Rat)
    (xy : a+b=1/4 ∧ c+d=1/4 ∧ e+f=1/4 ∧ g+h=1/4)
    (xz : a+c=1/4 ∧ b+d=1/4 ∧ e+g=1/4 ∧ f+h=1/4)
    (yz : a+e=1/4 ∧ b+f=1/4 ∧ c+g=1/4 ∧ d+h=1/4) :
    d+f+g+3*h = 3/4 ∧ d+f+g+h = 1/4+2*a ∧ h = 1/4-a := by
  have := TransferBuffer.law a b c d e f g h xy xz yz
  grind

-- Unclipped balance up to first crossing. One unit is 1/12 of a budget.
def stock (q x : Rat) : List Rat → Rat
  | [] => x
  | u :: us => stock q (q*x+u) us

theorem below (q x : Rat) (us : List Rat) (lo : 0 ≤ q) (hi : q ≤ 2/3)
    (start : x < 3) (small : ∀ u ∈ us, u ≤ 1) : stock q x us < 3 := by
  induction us generalizing x with
  | nil => exact start
  | cons u us ih =>
    simp at small
    by_cases h : q = 0
    · apply ih <;> grind
    have := Rat.mul_pos (show 0 < q by grind) (show 0 < 3-x by grind)
    apply ih <;> grind

theorem burst (x q : Rat) (hx : 0 ≤ x) (hq : 0 ≤ q) : 3 ≤ stock q x [3] := by
  have := Rat.mul_nonneg hq hx
  simp [stock]
  grind

theorem run (x : Rat) (hx : 0 ≤ x) :
    stock (3/4) 0 [1,1,1,1] < 3 ∧ 3 ≤ stock (3/4) x [1,1,1,1,1] := by
  simp [stock]
  grind

-- Only fee receipts survive into the next round, with no further donations.
theorem repeatable (n : Rat) (hn : 0 ≤ n) (whole : n ≤ 37 ∨ 38 ≤ n) :
    (∃ s r : Rat, 0 ≤ s ∧ s ≤ 1 ∧ pays s r ∧ 1/4 ≤ (3/4)*(n*r)) ↔ 38 ≤ n := by
  constructor
  · rintro ⟨s,r,a,b,h,p⟩
    have := Rat.mul_nonneg hn (show 0 ≤ 65/7233-r by have := peak s r a b h; grind)
    grind
  · intro h
    exact ⟨13/25, 89/10000, by grind, by grind, by simp [pays, listen, buy, skip]; grind, by grind⟩

end Unification.Signalling.TransferSurplus
