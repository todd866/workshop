import Unification.Signalling.TransferCue

/-! A receipt in the distribution of a conserved stock. -/
namespace Unification.Signalling.TransferFlow
open Lean.Grind Std

-- A signed unit s enters the first pool. Exchange u times the difference.
theorem pools (x y s u : Rat) :
    let a := x+s-u*(x+s-y)
    let b := y+u*(x+s-y)
    a+b = x+y+s ∧ a-b = (1-2*u)*(x-y+s) := by
  dsimp
  constructor <;> grind

-- B is the least symmetric invariant radius under both transfers.
theorem invariantBand (r B : Rat) (hr : 0 ≤ r) (hb : 0 ≤ B) :
    (∀ d s : Rat, -B ≤ d → d ≤ B → -1 ≤ s → s ≤ 1 →
      -B ≤ r*(d+s) ∧ r*(d+s) ≤ B) ↔ r*(B+1) ≤ B := by
  constructor
  · intro h
    exact (h B 1 (by grind) (by grind) (by decide) (by decide)).2
  · intro h d s lo hi sl sh
    have := Rat.mul_nonneg hr (show 0 ≤ B+1-(d+s) by grind)
    have := Rat.mul_nonneg hr (show 0 ≤ B+1+(d+s) by grind)
    grind

def reads (r B e : Rat) (gate : Rat → Bool) : Prop :=
  ∀ d z : Rat, -B ≤ d → d ≤ B → -e ≤ z → z ≤ e →
    gate (r*(d+1)+z) = true ∧ gate (r*(d-1)+z) = false

theorem readable (r B e : Rat) (hr : 0 ≤ r) (hb : 0 ≤ B) (he : 0 ≤ e) :
    (∃ gate, reads r B e gate) ↔ e < r*(1-B) := by
  constructor
  · rintro ⟨gate,h⟩
    refine Classical.byContradiction fun bad => ?_
    have clash : gate 0 = true ∧ gate 0 = false := by
      by_cases c : 1 ≤ B
      · have a := (h (-1) 0 (by grind) (by grind) (by grind) (by grind)).1
        have b := (h 1 0 (by grind) (by grind) (by grind) (by grind)).2
        grind
      · have := Rat.mul_nonneg hr (show 0 ≤ 1-B by grind)
        have a := (h (-B) (-(r*(1-B))) (by grind) (by grind) (by grind) (by grind)).1
        have b := (h B (r*(1-B)) (by grind) (by grind) (by grind) (by grind)).2
        grind
    grind
  · intro margin
    refine ⟨fun x => decide (0 < x), ?_⟩
    intro d z lo hi zl zh
    have := Rat.mul_nonneg hr (show 0 ≤ d+B by grind)
    have := Rat.mul_nonneg hr (show 0 ≤ B-d by grind)
    simp
    grind

theorem window (r B : Rat) (hr : r < 1) (fixed : r*(B+1) = B) :
    1 < 6*(r*(1-B)) ↔ 1 < 4*r ∧ 3*r < 1 := by
  have id : (6*(r*(1-B))-1)*(1-r) = (4*r-1)*(1-3*r) := by
    have := congrArg (fun x => 6*r*x) fixed
    grind
  constructor
  · intro h
    have pos := Rat.mul_pos (show 0 < 6*(r*(1-B))-1 by grind) (show 0 < 1-r by grind)
    constructor
    · refine Classical.byContradiction fun bad => ?_
      have := Rat.mul_nonneg (show 0 ≤ 1-4*r by grind) (show 0 ≤ 1-3*r by grind)
      grind
    · refine Classical.byContradiction fun bad => ?_
      have := Rat.mul_nonneg (show 0 ≤ 4*r-1 by grind) (show 0 ≤ 3*r-1 by grind)
      grind
  · rintro ⟨l,h⟩
    have := Rat.mul_pos (show 0 < 4*r-1 by grind) (show 0 < 1-3*r by grind)
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ 1-6*(r*(1-B)) by grind) (show 0 ≤ 1-r by grind)
    grind

-- n incoming and n outgoing offers. After one is removed,
-- summing the remaining unit payoffs leaves exactly the opposite sign.
theorem inventory (n : Int) :
    TransferCue.extra ((n-1)-n) (n-(n-1)) = 1 ∧
    TransferCue.extra (n-n) (n-n) = 0 := by
  unfold TransferCue.extra
  omega

-- Denominator 2*(m+1)*(2*n-1), with m+1 equiprobable reserve levels.
theorem earnings (n : Int) (m : Nat) :
    let xs := TransferCue.balances ((n-1)-n) (n-(n-1)) m
    TransferCue.total TransferCue.readBoth xs - TransferCue.total TransferCue.best xs =
      (m : Int) := by
  dsimp
  rw [TransferCue.overlap, (inventory n).1]
  simp

end Unification.Signalling.TransferFlow
