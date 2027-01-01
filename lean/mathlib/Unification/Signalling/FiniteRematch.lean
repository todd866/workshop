import Unification.Signalling.AttachmentEntry

/-! A separated focal pair rematches uniformly among separated pairs
in its patch. One of the 2k+1 potential partners is its own sibling. -/
namespace Unification.Signalling.FiniteRematch

/-- Condition on the next resident pair. k pairs have already split. -/
def average (p : Rat) (f : Nat → Rat) : Nat → Nat → Rat
  | 0,k => f k
  | n+1,k => (1-p)*average p f n k + p*average p f n (k+1)

/-- Cross-multiplied increment for the partner probability 2k/(2k+1). -/
theorem increment (k : Rat) :
    (2*k+2)*(2*k+1) - 2*k*(2*k+3) = 2 := by grind

theorem increasing (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f : Nat → Rat) (step : ∀ k, f k < f (k+1)) (n k : Nat) :
    average p f n k < average p f n (k+1) := by
  induction n generalizing k with
  | zero => exact step k
  | succ n ih =>
    have a := ih k
    have b := ih (k+1)
    have hn : 0 ≤ 1-p := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left (show average p f n k ≤ average p f n (k+1) by grind) hn
    have h2 := Rat.mul_le_mul_of_nonneg_left
      (show average p f n (k+1) ≤ average p f n (k+1+1) by grind) lo
    simp only [average]
    by_cases h : p = 0
    · grind
    · have := Rat.mul_pos (show 0 < p by grind)
        (show 0 < average p f n (k+1+1) - average p f n (k+1) by grind)
      grind

theorem larger (p : Rat) (lo : 0 < p) (hi : p ≤ 1)
    (f : Nat → Rat) (step : ∀ k, f k < f (k+1)) (n k : Nat) :
    average p f n k < average p f (n+1) k := by
  have h := increasing p (by grind) hi f step n k
  have := Rat.mul_pos lo (show 0 < average p f n (k+1) - average p f n k by grind)
  rw [average]
  grind

/-- One resident pair. The two directions have equal cross-type contact. -/
theorem pair (a b : Rat) (f : Nat → Rat) (zero : f 0 = 0) (one : f 1 = 2/3) :
    b*average a f 1 0 = a*average b f 1 0 ∧ b*average a f 1 0 = 2*a*b/3 := by
  simp only [average, zero, one]
  constructor <;> grind

#print axioms larger
#print axioms pair
end Unification.Signalling.FiniteRematch
