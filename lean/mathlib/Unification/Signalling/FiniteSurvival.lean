import Unification.Signalling.MixedPersistence

/-! A count comparison for independent draws with an unobserved class mix. -/
namespace Unification.Signalling.FiniteSurvival
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Cross multiply the sampling shares with i and j parents of each type.
The lower comparison uses a/b no greater than the actual growth ratio x/y. -/
theorem share {i j a b x y : R} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : a*y ≤ b*x) :
    a*i*(x*i+y*j) ≤ x*i*(a*i+b*j) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h (OrderedRing.mul_nonneg hi hj)
  grind

/-- Increasing the focal count increases its sampling share for fixed weights. -/
theorem ordered {n i j a b : R} (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : i ≤ j) :
    a*i*(a*j+b*(n-j)) ≤ a*j*(a*i+b*(n-i)) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h
    (OrderedRing.mul_nonneg hn (OrderedRing.mul_nonneg ha hb))
  grind

def draws [DecidableLT R] (p : R) : List R → Nat
  | [] => 0
  | u::us => (if u < p then 1 else 0) + draws p us

theorem coupled [DecidableLT R] {p q : R} (h : p ≤ q) (us : List R) :
    draws p us ≤ draws q us := by
  induction us with
  | nil => simp [draws]
  | cons u us ih =>
    simp only [draws]
    split <;> split <;> grind

/-- A per-generation upper bound on retention compounds over the horizon. -/
theorem retention (s : Nat → R) (q : R) (hq : 0 ≤ q) (start : s 0 ≤ 1)
    (step : ∀ t, s (t+1) ≤ q*s t) (t : Nat) : s t ≤ q^t := by
  induction t with
  | zero => rw [Semiring.pow_zero]; exact start
  | succ t ih =>
    rw [Semiring.pow_succ]
    have := OrderedRing.mul_le_mul_of_nonneg_left ih hq
    have := step t
    grind

end Unification.Signalling.FiniteSurvival

#print axioms Unification.Signalling.FiniteSurvival.share
#print axioms Unification.Signalling.FiniteSurvival.ordered
#print axioms Unification.Signalling.FiniteSurvival.coupled
#print axioms Unification.Signalling.FiniteSurvival.retention
