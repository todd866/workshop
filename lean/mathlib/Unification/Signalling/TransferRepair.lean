import Unification.Signalling.TransferSpread

/-! Renewal obligations before proportional replacement. -/
namespace Unification.Signalling.TransferRepair
open Lean.Grind Std TransferSpread

-- x is expected net income, z a deviation in resources after repair.
def available (x z : Rat) := if 0 ≤ x+z then x+z else 0

theorem balance (x z : Rat) :
    available x z - available (-x) (-z) = x+z := by
  unfold available
  split <;> split <;> grind

theorem contraction (a b z : Rat) (order : b ≤ a) :
    available b z ≤ available a z ∧ available a z-available b z ≤ a-b := by
  unfold available
  split <;> split <;> grind

-- Finite laws with equal atom weights. Repeated atoms encode rational probabilities.
def receipts (x : Rat) : List Rat → Rat
  | [] => 0
  | z :: zs => available x z + receipts x zs

theorem totals (a b : Rat) (zs : List Rat) (order : b ≤ a) :
    receipts b zs ≤ receipts a zs ∧
    receipts a zs - receipts b zs ≤ zs.length*(a-b) ∧
    receipts b zs - receipts (-b) (zs.map Neg.neg) = zs.length*b+zs.sum := by
  induction zs with
  | nil => simp [receipts]; grind
  | cons z zs ih =>
    have := balance b z
    have := contraction a b z order
    simp only [receipts, List.length_cons, List.map_cons, List.sum_cons]
    grind

-- Cross multiply so the comparison also covers zero realised receipts.
theorem ratio (a b : Rat) (zs : List Rat) (order : b ≤ a) (hb : 0 ≤ b)
    (center : zs.sum = 0) : b*receipts a zs ≤ a*receipts b zs := by
  obtain ⟨mono,bound,ledger⟩ := totals a b zs order
  have nonneg : 0 ≤ receipts (-b) (zs.map Neg.neg) := by
    clear center ledger bound mono
    induction zs with
    | nil => simp [receipts]
    | cons z zs ih =>
      simp only [List.map_cons, receipts]
      unfold available
      split <;> grind
  have := Rat.mul_nonneg hb
    (show 0 ≤ zs.length*(a-b)-(receipts a zs-receipts b zs) by grind)
  have := Rat.mul_nonneg (show 0 ≤ a-b by grind)
    (show 0 ≤ receipts b zs-zs.length*b by grind)
  grind

theorem repairGap (base q k own w bill : Rat) :
    (carrier base q k own w-bill) - (resident base q k w-bill) = q*(own-w) := by
  have := gap base q k own w
  grind

-- Two versus three independent equal parts, each fluctuating by 1/m.
def two (x : Rat) := receipts x [1,0,0,-1]
def three (x : Rat) := receipts x [1,1/3,1/3,1/3,-1/3,-1/3,-1/3,-1]

theorem small (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1/3) :
    two x = 1+3*x ∧ three x = 2+4*x := by
  simp [two, three, receipts, available]
  grind

theorem reversal (a b : Rat) (hb : 0 ≤ b) (h : b < a) (ha : a ≤ 1/3) :
    three a * two b < two a * three b := by
  have x := small a (by grind) ha
  have y := small b hb (by grind)
  rw [x.1, x.2, y.1, y.2]
  grind

end Unification.Signalling.TransferRepair
