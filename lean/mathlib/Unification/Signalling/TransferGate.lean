import Unification.Signalling.TransferRation

/-! A sign cue before a single end-of-season claim. -/
namespace Unification.Signalling.TransferGate
open Lean.Grind Std
open TransferRation

-- Waiting until the claim is known implements the perfect gate's
-- success count for either sign without ever reading the sign.
theorem waitClaim (b a x : Nat) (incoming : Bool) :
    fits (if b < x then (if incoming then b+a else b-a) else b) x =
    fits (if incoming then b+a else b) x := by
  unfold fits
  grind

-- The fee can only weaken this perfect gate on each realised claim.
theorem fee (b a x k : Nat) (incoming : Bool) :
    fits (if incoming then b-k+a else b-k) x ≤
    fits (if b < x then (if incoming then b+a else b-a) else b) x := by
  rw [waitClaim]
  unfold fits
  grind

-- Scores are twice the completion probability relative to closing free.
-- U,D are the two bands at the paid balance. C is the lost baseline.
def score (U D C e : Rat) (yes no : Bool) : Rat :=
  (if yes then (1-e)*U-e*D else 0) +
  (if no then e*U-(1-e)*D else 0) - 2*C

theorem orientation (U D C e : Rat) (u : 0 ≤ U) (d : 0 ≤ D)
    (noise : e ≤ 1/2) :
    score U D C e false true ≤ score U D C e true false := by
  have := Rat.mul_nonneg (show 0 ≤ 1-2*e by grind) (show 0 ≤ U+D by grind)
  simp only [score, ite_true, Bool.false_eq_true, ite_false]
  grind

theorem openBound (low mid high lowFree midFree highFree B : Rat)
    (lo : low ≤ lowFree) (hi : high ≤ highFree)
    (best : highFree+lowFree-2*midFree ≤ B) :
    (high-mid)-(mid-low)-2*(midFree-mid) ≤ B := by grind

theorem profitable (U D C e B : Rat) (u : 0 ≤ U) (d : 0 ≤ D)
    (noise : e ≤ 1/2) (closed : 0 ≤ B) (cost : 0 ≤ C)
    (opened : U-D-2*C ≤ B) :
    (∃ yes no, B < score U D C e yes no) ↔
    e*(U+D)+2*C+B < U := by
  have o := orientation U D C e u d noise
  constructor
  · rintro ⟨y,n,h⟩
    cases y <;> cases n <;> simp [score] at h o <;> grind
  · intro h
    exact ⟨true,false,by simp [score]; grind⟩

end Unification.Signalling.TransferGate
