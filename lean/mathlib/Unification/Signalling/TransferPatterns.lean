import Unification.Signalling.TransferDeadline

/-! Size and separation of an equal-weight repair repertoire. -/
namespace Unification.Signalling.TransferPatterns
open Lean.Grind Std

-- For a fixed reference pattern put s equal to the signed overlap.
-- Full matches have s = 115. Each contributes 116² to the square budget.
def fullCount (xs : List Rat) := (xs.filter (fun s => decide (s = 115))).length

def energy (xs : List Rat) := (xs.map (fun s => (1+s)*(1+s))).sum

theorem expand (xs : List Rat) :
    energy xs = xs.length+2*xs.sum+(xs.map (fun s => s*s)).sum := by
  induction xs with
  | nil => simp [energy]; grind
  | cons x xs ih =>
    unfold energy at *
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    grind

theorem packing (xs : List Rat) :
    116*116*(fullCount xs : Rat) ≤ energy xs ∧
    (116*116*(fullCount xs : Rat) = energy xs → ∀ x ∈ xs, x = 115 ∨ x = -1) := by
  induction xs with
  | nil => simp [fullCount, energy]
  | cons x xs ih =>
    have add : energy (x::xs) = (1+x)*(1+x)+energy xs := by simp [energy]
    rw [add]
    by_cases h : x = 115
    · subst x
      have m : fullCount (115::xs) = fullCount xs + 1 := by simp [fullCount]
      rw [m]
      grind
    have m : fullCount (x::xs) = fullCount xs := by simp [fullCount, h]
    rw [m]
    by_cases e : x = -1
    · grind
    have strict : 0 < (1+x)*(1+x) := by
      by_cases t : 0 < 1+x
      · exact Rat.mul_pos t t
      have p : 0 < -(1+x) := by grind
      have := Rat.mul_pos p p
      grind
    grind

theorem atom (xs : List Rat) (mean : xs.sum = 0)
    (second : (xs.map (fun s => s*s)).sum = 115*xs.length) :
    116*(fullCount xs : Rat) ≤ xs.length ∧
    (116*(fullCount xs : Rat) = xs.length → ∀ x ∈ xs, x = 115 ∨ x = -1) := by
  have := packing xs
  have := expand xs
  grind

theorem separation (d : Int) (h : 115-2*d = -1) : d = 58 := by omega

-- Errors i and j counting disagreements with the same received pattern.
theorem unique (i j : Nat) (near : i ≤ 28) (other : j ≤ 28) (cover : 58 ≤ i+j) :
    False := by omega

end Unification.Signalling.TransferPatterns
