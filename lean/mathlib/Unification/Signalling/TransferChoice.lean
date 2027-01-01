import Unification.Signalling.TransferRetiming

/-! Compare binary timing responses before a first redraw. -/
namespace Unification.Signalling.TransferChoice
open Lean.Grind Std TransferRetiming TransferDepletion

-- Two slots, two possible orientations of current and proposed slot.
def edge (h g h' g' : Rat) := h*(g'-g)+h'*(g-g')

theorem factor (h g h' g' : Rat) :
    edge h g h' g' = (h'-h)*(g-g') := by unfold edge; grind

theorem trace (a b x y : Rat) (ha : a < x) (hb : b ≤ y) :
    0 < edge (alarm a b) (gain a b) (alarm x y) (gain x y) := by
  rw [factor, reading, reading]
  unfold gain
  apply Rat.mul_pos <;> grind

theorem strict (p : Rat) (lo : 0 < p) (hi : p < 1) (j : Nat) :
    occupied p j < occupied p (j+1) ∧ occupied p (j+1) < 1 := by
  have aux : ∀ i, occupied p i < 1 := by
    intro i
    induction i with
    | zero => simp [occupied]; grind
    | succ i ih =>
      have := Rat.mul_pos (show 0 < 1-occupied p i by grind) (show 0 < 1-p by grind)
      rw [occupied]
      grind
  have := Rat.mul_pos (show 0 < 1-occupied p j by have := aux j; grind) lo
  exact ⟨by rw [occupied]; grind, aux (j+1)⟩

theorem increasing (p : Rat) (lo : 0 < p) (hi : p < 1) (i j : Nat) (h : i < j) :
    occupied p i < occupied p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := (strict p lo hi j).1
    by_cases e : i = j
    · subst i; exact this
    have := ih (by omega)
    grind

theorem unequal (i j : Nat) (h : i < j) :
    let a := occupied (3/10) i
    let b := occupied (1/5) i
    let x := occupied (3/10) j
    let y := occupied (1/5) j
    0 < edge (alarm a b) (gain a b) (alarm x y) (gain x y) := by
  exact trace _ _ _ _ (increasing _ (by grind) (by grind) i j h)
    (le_of_lt (increasing _ (by grind) (by grind) i j h))

-- v is the gross advantage after fees averaged over both orientations.
-- p is alarm probability, c is cost for each redraw.
def net (v p c : Rat) (yes no : Bool) :=
  (if yes then v-p*c else 0) + (if no then -v-(1-p)*c else 0)

theorem best (v p c : Rat) (hp : 0 ≤ p) (top : p ≤ 1) (hc : 0 ≤ c)
    (win : p*c < v) (yes no : Bool) (alt : (yes,no) ≠ (true,false)) :
    net v p c yes no < net v p c true false := by
  have := Rat.mul_nonneg hp hc
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) hc
  cases yes <;> cases no <;> simp [net] at * <;> grind

theorem stop (v p c : Rat) (hv : 0 ≤ v) (top : p ≤ 1) (hc : 0 ≤ c)
    (bar : v ≤ p*c) (yes no : Bool) : net v p c yes no ≤ 0 := by
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) hc
  cases yes <;> cases no <;> simp [net] <;> grind

-- The timing opportunity is randomly assigned. Only the rare type uses it.
theorem relative (v p c spill chance : Rat) (h : 0 < chance) :
    chance*spill < chance*net v p c true false ↔ spill+p*c < v := by
  simp [net]
  constructor
  · intro a
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ chance by grind) (show 0 ≤ spill+p*c-v by grind)
    grind
  · intro a
    have := Rat.mul_pos h (show 0 < v-(spill+p*c) by grind)
    grind

end Unification.Signalling.TransferChoice
