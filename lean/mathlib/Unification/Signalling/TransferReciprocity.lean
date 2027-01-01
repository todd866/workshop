import Unification.Signalling.TransferGradient

namespace Unification.Signalling.TransferReciprocity

open TransferGradient

-- Scale by 45 to include every intermediate variance at weight 1/45.
-- From round six onward, keeping just the first five intermediate terms
-- still gives a lower bound.
def interim : Nat → Nat
  | 0 | 1 => 0
  | 2 => 3365793
  | 3 => 3365793 + 767637
  | 4 => 3365793 + 767637 + 61965
  | 5 => 3365793 + 767637 + 61965 + 8505
  | _ => 3365793 + 767637 + 61965 + 8505 + 189

def lower (n : Nat) := 45 * floorCost n + interim n

-- p/s is 45 times the price P per round.
theorem lengthChoice (n p s : Nat) (lo : 5751*s < p)
    (hi : p < 365715*s) (hn : n ≠ 5) :
    lower 5*s + 5*p < lower n*s + n*p := by
  by_cases big : 7 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le big
    have := Nat.mul_le_mul_right p (show 7 ≤ 7+k by omega)
    rw [Nat.add_comm 7 k] at *
    simp [lower, floorCost, interim] <;> omega
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [lower, floorCost, interim] <;> omega
    | _+7 => omega

-- d is the number of refused contacts and x the enumerated excess
-- 45 times terminal mass plus the rescaled interim excess.
theorem strict (p s d x : Nat) (hd : 0 < d)
    (cert : 630*d ≤ x) (cheap : p < 249480*s) :
    p*d < 396*x*s := by
  have a := Nat.mul_lt_mul_of_pos_right cheap hd
  have b := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 396 cert)
  rw [Nat.mul_assoc 249480, Nat.mul_comm s d, ← Nat.mul_assoc] at a
  rw [← Nat.mul_assoc 396 630] at b
  exact Nat.lt_of_lt_of_le a b

theorem lastContact (p s : Nat) :
    396*630*s < p ↔ 249480*s < p := Iff.rfl

theorem interimThreshold (a b : Nat) :
    12*b + 90*a < 14*b ↔ 45*a < b := by omega

end Unification.Signalling.TransferReciprocity
