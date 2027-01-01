import Unification.Signalling.ResourceWindow

/-! A weighted ratio can grow near zero and lose a bounded fraction elsewhere.
The bound below allows arbitrary changes in the two inherited classes. -/
namespace Unification.Signalling.MixedPersistence
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Probability that at least one of four neighbours has the focal type. -/
theorem contact (p : R) (lo : 0 ≤ p) (hi : p ≤ 1) :
    1-(1-p)*(1-p)*(1-p)*(1-p) ≤ 4*p := by
  have h := OrderedRing.mul_nonneg lo lo
  have := OrderedRing.mul_nonneg h (show 0 ≤ 6-4*p+p*p by grind)
  grind

/-- A conservative weighted growth advantage after mixing. -/
theorem margin {x y low high loss p : R}
    (budget : 8*p*loss ≤ low-high)
    (mix : low-high-4*p*loss ≤ x-y) :
    low-high ≤ 2*(x-y) := by grind

/-- Translate that advantage into a lower bound on the next ratio. -/
theorem improve {r s x y gap : R} (hr : 0 ≤ r) (hy : 0 < y)
    (cap : y ≤ 3) (hg : 0 < gap) (adv : gap ≤ 2*(x-y))
    (update : s*y = r*x) : gap*r ≤ 6*(s-r) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right adv hr
  have h := OrderedRing.mul_nonneg (show 0 ≤ gap by grind) hr
  have hs : 0 ≤ s-r := by
    by_cases bad : s-r < 0
    · have := OrderedRing.mul_pos (show 0 < r-s by grind) hy
      grind
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right cap hs
  grind

def ramp (start inc : R) : Nat → R
  | 0 => start
  | n+1 => ramp start inc n + inc

/-- Before reaching the floor the lower bound rises by a fixed increment.
Above the trigger the one-step loss bound alone protects the floor. -/
theorem barrier (r : Nat → R) (trigger floor start inc gap : R)
    (initial : start ≤ r 0) (small : start ≤ floor) (safe : 6*floor ≤ trigger)
    (hi : 0 ≤ inc) (hg : 0 < gap) (rate : 6*inc ≤ gap*start)
    (loss : ∀ n, r n ≤ 6*r (n+1))
    (gain : ∀ n, r n ≤ trigger → gap*r n ≤ 6*(r (n+1)-r n)) (n : Nat) :
    start ≤ r n ∧ (floor ≤ r n ∨ ramp start inc n ≤ r n) := by
  induction n with
  | zero => simp only [ramp]; grind
  | succ n ih =>
    by_cases h : r n ≤ trigger
    · have := gain n h
      have := OrderedRing.mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ gap by grind)
      simp only [ramp]
      grind
    · have := loss n
      grind

end Unification.Signalling.MixedPersistence

#print axioms Unification.Signalling.MixedPersistence.contact
#print axioms Unification.Signalling.MixedPersistence.improve
#print axioms Unification.Signalling.MixedPersistence.barrier
