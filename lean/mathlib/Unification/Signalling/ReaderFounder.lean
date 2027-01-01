import Unification.Signalling.ReaderExcursion

/-! Finite flag histories and drift under independent family replacement. -/
namespace Unification.Signalling.ReaderFounder
open Lean.Grind Std
variable {R : Type} [CommRing R]

def empty (p r h x y : R) := (1-p)*(1-r+r*((1-h)*x+h*y))

theorem split (p q r h x y : R) :
    empty p r h x y - empty q r h y x =
      (q-p)*(1-r+r*((1-h)*x+h*y))+(1-q)*r*(1-2*h)*(x-y) := by
  unfold empty
  grind

def diversity (x : R) := x*(1-x)

theorem drift {p z u v : R} (h : z*(p*u+(1-p)*v) = p*u) :
    (z-p)*(p*u+(1-p)*v) = diversity p*(u-v) := by
  unfold diversity
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- d denotes the previous contrast and e the next. -/
theorem cap {d e gap m h : R} (hd : d ≤ m) (rate : 2*h ≤ 1)
    (budget : gap = 2*h*m) (step : e ≤ gap+(1-2*h)*d) : e ≤ m := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-2*h by grind)
  grind

theorem diversityBound {p z b : R} (hp : 0 ≤ p) (hq : p ≤ 1)
    (lo : -b ≤ z-p) (hi : z-p ≤ b) : diversity z ≤ diversity p + b := by
  have sq : 0 ≤ (z-p)*(z-p) := by
    have := HistoryResolution.tangent (z-p) 0
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-p by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left lo hp
  unfold diversity
  grind

/-- Expected frequency plus or minus an allowance for remaining diversity.
The bound telescopes without requiring independence across generations. -/
theorem envelope {p z d e s k a : R} (lo : -(s*d) ≤ z-p)
    (hi : z-p ≤ s*d) (shrink : e ≤ a*d) (hk : 0 ≤ k)
    (balance : k*(1-a) = s) :
    p-k*d ≤ z-k*e ∧ z+k*e ≤ p+k*d := by
  have := OrderedRing.mul_le_mul_of_nonneg_left shrink hk
  rw [← balance] at lo hi
  grind

theorem iterate (p d : Nat → R) (k : R)
    (step : ∀ i, p i-k*d i ≤ p (i+1)-k*d (i+1) ∧
      p (i+1)+k*d (i+1) ≤ p i+k*d i) (n : Nat) :
    p 0-k*d 0 ≤ p n-k*d n ∧ p n+k*d n ≤ p 0+k*d 0 := by
  induction n with
  | zero => grind
  | succ n ih =>
    have := step n
    grind

end Unification.Signalling.ReaderFounder

#print axioms Unification.Signalling.ReaderFounder.split
#print axioms Unification.Signalling.ReaderFounder.diversityBound
#print axioms Unification.Signalling.ReaderFounder.iterate
