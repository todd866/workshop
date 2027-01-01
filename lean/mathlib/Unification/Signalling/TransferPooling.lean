import Unification.Signalling.TransferPivotal

/-! A receiver's value under partial pooling of all 115 private costs. -/
namespace Unification.Signalling.TransferPooling

-- Pool p/q of everyone's change. Values are scaled by 115q.
def saving (p q d k : Int) :=
  -(115*(q-p)*d + 2*p*(d+29*k))

theorem conservative (p q d rest : Int) :
    (115*(q-p)*d + 2*p*(d+rest)) +
    (115*(q-p)*rest + 113*p*(d+rest)) = 115*q*(d+rest) := by grind

theorem switch (p q d k : Int) :
    saving p q d k < 0 ↔ 115*q*(-d) < p*(58*k-113*d) := by
  unfold saving
  grind

-- Same private changes (0,-1). One relieves three alarms and one creates four.
theorem ambiguity (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < saving p q (-1) (-3) ∧
    (saving p q (-1) 4 < 0 ↔ q < 3*p) := by
  unfold saving
  omega

-- Uniform offers within one private observation class, in scaled units.
def gains (xs : List Int) := (xs.map fun x => max x 0).sum
def losses (xs : List Int) := (xs.map fun x => max (-x) 0).sum

theorem splitSum (xs : List Int) : xs.sum = gains xs - losses xs := by
  induction xs with
  | nil => simp [gains,losses]
  | cons x xs ih =>
    unfold gains losses at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem value (xs : List Int) :
    gains xs - max xs.sum 0 = min (gains xs) (losses xs) := by
  rw [splitSum]
  omega

theorem privateOnly (q : Int) (xs : List (Int × Int)) (hq : 0 < q)
    (h : ∀ x ∈ xs, x.1 < 0) :
    let ys := xs.map fun x => saving 0 q x.1 x.2
    0 ≤ ys.sum ∧ gains ys - max ys.sum 0 = 0 := by
  induction xs with
  | nil => simp [gains]
  | cons x xs ih =>
    specialize ih (by grind)
    have a := h x (by simp)
    have pos : 0 < saving 0 q x.1 x.2 := by
      unfold saving
      have := Int.mul_neg_of_pos_of_neg (show 0 < 115*q by omega) a
      grind
    unfold gains at *
    simp only [List.map_cons, List.sum_cons]
    omega

-- With a binary action recommendation flipped on e out of n repetitions
-- of each offer, an upfront fee c (scaled total for the class) must also clear.
theorem worth (g l n e c : Int) :
    n * max (g-l) 0 + n*c < (n-e)*g - e*l ↔
    e*(g+l) + n*c < n*min g l := by
  by_cases h : g ≤ l
  · rw [Int.min_eq_left h, Int.max_eq_right (by omega)]
    grind
  · rw [Int.min_eq_right (by omega), Int.max_eq_left (by omega)]
    grind

end Unification.Signalling.TransferPooling
