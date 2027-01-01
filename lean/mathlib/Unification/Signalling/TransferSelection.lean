import Unification.Signalling.TransferTurnover

/-! Selection on a shared bill with a local policy neighbourhood. -/
namespace Unification.Signalling.TransferSelection
open Lean.Grind Std

-- Repay advances at settlement and pay an additional fee on each
-- advanced unit. The six gross outcomes sum to 54 before financing.
theorem income (gross advance extra rate fee : Rat) :
    gross + advance - (1+rate)*advance - fee*extra =
      gross - (rate*advance + fee*extra) := by grind

theorem threshold (a b u v x : Rat) :
    a+x*u ≤ b+x*v ↔ x*(u-v) ≤ b-a := by grind

-- A proportional update rewards a lower bill even when neither
-- inherited rule refers to protection.
theorem increase (p q base a b : Rat) (lo : 0 < p) (hi : p < 1)
    (advantage : a < b) (viable : b < base)
    (share : q * (p*(base-a)+(1-p)*(base-b)) = p*(base-a)) :
    p < q := by
  have pp := Rat.mul_pos lo (show 0 < 1-p by grind)
  have gap := Rat.mul_pos pp (show 0 < b-a by grind)
  have av := Rat.mul_pos lo (show 0 < base-a by grind)
  have bv := Rat.mul_pos (show 0 < 1-p by grind) (show 0 < base-b by grind)
  refine Classical.byContradiction fun bad => ?_
  have prod := Rat.mul_nonneg (show 0 ≤ p-q by grind)
    (show 0 ≤ p*(base-a)+(1-p)*(base-b) by grind)
  grind

-- A rank can count strictly better policies. Once the local and global
-- optima agree, any sequence accepting a strict improvement whenever one
-- exists reaches a global minimum in at most the initial rank many moves.
theorem descent {α : Type} (rank : α → Nat) (best : α → Prop)
    (step : α → α) (progress : ∀ x, ¬best x → rank (step x) < rank x)
    (path : Nat → α) (moves : ∀ i, path (i+1) = step (path i)) :
    ∃ i ≤ rank (path 0), best (path i) := by
  refine Classical.byContradiction fun bad => ?_
  have h : ∀ i, i ≤ rank (path 0) + 1 → rank (path i) + i ≤ rank (path 0) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      have before := ih (by omega)
      have drop := progress (path i) (fun win => bad ⟨i,by omega,win⟩)
      rw [moves i]
      omega
  have last := h (rank (path 0)+1) (by omega)
  omega

-- Counts before normalisation. W is the winning output, S the largest
-- rival output, and lost the output per winner sent to mutant types.
theorem ratioStep (a b nextA nextB W S lost : Rat)
    (ha : 0 < a) (hp : lost ≤ W) (hb : 0 ≤ nextB) (outA : a*(W-lost) ≤ nextA)
    (outB : nextB ≤ b*S+a*lost) :
    a*nextB*(W-lost) ≤ nextA*(b*S+a*lost) := by
  have h0 := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ W-lost by grind)
  have h1 := Rat.mul_nonneg hb (show 0 ≤ nextA-a*(W-lost) by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ nextA by grind)
    (show 0 ≤ b*S+a*lost-nextB by grind)
  grind

theorem floorMass (W S lost q : Rat) (fixed : q*(W-lost) = q*S+lost) :
    (1+q)*(W-S-lost) = W-S := by grind

end Unification.Signalling.TransferSelection
