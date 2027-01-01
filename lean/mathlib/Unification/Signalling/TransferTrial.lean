import Unification.Signalling.TransferPooling

/-! A single observed settlement can guide later decisions on a fixed offer. -/
namespace Unification.Signalling.TransferTrial
open TransferPooling

-- Probing by adding one unit. An extra alarm charges all b+1 users.
theorem probe (b x : Nat) :
    (x ≤ b ∧ b < x+1) ↔ x = b := by omega

theorem probeCost (b : Nat) :
    TransferTrade.charged b [b+1] = b+1 ∧ TransferTrade.charged b [b] = 0 := by
  simp [TransferTrade.charged]

-- Under full pooling, a pair can read the sign directly from its own bill.
theorem sign (d k : Int) : 0 < saving 1 1 d k ↔ d + 29*k < 0 := by
  unfold saving
  omega

-- Fixed offer. A rejected opportunity yields zero and no observation.
-- Any strategy first trying after t rejections can accept at most h-t times.
theorem earliest (h t uses x : Int) (waited : 0 ≤ t)
    (trial : 1 ≤ uses) (remaining : uses+t ≤ h) :
    uses*x ≤ x + (h-1)*max x 0 := by
  have bound : uses ≤ h := by omega
  by_cases pos : 0 ≤ x
  · rw [Int.max_eq_left pos]
    have := Int.mul_le_mul_of_nonneg_right bound pos
    grind
  · rw [Int.max_eq_right (by omega)]
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ uses-1 by omega)
      (show x ≤ 0 by omega)
    grind

theorem trialTotal (h : Int) (xs : List Int) :
    (xs.map (fun x => x + (h-1)*max x 0)).sum =
      h*gains xs - losses xs := by
  induction xs with
  | nil => simp [gains,losses]
  | cons x xs ih =>
    unfold gains losses at *
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases pos : 0 ≤ x
    · rw [Int.max_eq_left pos, Int.max_eq_right (show -x ≤ 0 by omega)]
      grind
    · rw [Int.max_eq_right (show x ≤ 0 by omega), Int.max_eq_left (show 0 ≤ -x by omega)]
      grind

-- c is the total fee across equiprobable cases in the class.
theorem advantage (h c : Int) (xs : List Int) :
    h*gains xs - losses xs - c - h*max xs.sum 0 =
    h*min (gains xs) (losses xs) - losses xs - c := by
  rw [← value xs, Int.mul_sub]
  omega

-- The first debit is the only one under the sign rule.
theorem liquid (capital fee x : Int) (uses : Nat) :
    (∀ i : Nat, i ≤ uses → 0 ≤ capital - fee + x + (i:Int)*max x 0) ↔
    fee - x ≤ capital := by
  constructor
  · intro h
    have := h 0 (by omega)
    simp at this
    omega
  · intro h i _
    have := Int.mul_nonneg (show 0 ≤ (i:Int) by omega) (show 0 ≤ max x 0 by omega)
    omega

-- A blind policy commits to k uses. The worst debit is r on every use.
theorem safeCount (k h capital r : Nat) (hr : 0 < r) :
    k ≤ h ∧ k*r ≤ capital ↔ k ≤ min h (capital/r) := by
  rw [Nat.le_min, Nat.le_div_iff_mul_le hr]

theorem blindBest (k limit : Nat) (profit : Int) (h : k ≤ limit) :
    (k : Int)*profit ≤ (limit : Int)*max profit 0 := by
  by_cases pos : 0 ≤ profit
  · rw [Int.max_eq_left pos]
    exact Int.mul_le_mul_of_nonneg_right (by omega) pos
  · rw [Int.max_eq_right (by omega), Int.mul_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

end Unification.Signalling.TransferTrial
