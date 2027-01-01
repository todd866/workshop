import Unification.Signalling.HistoryResolution

/-! Affinity accounting for an adaptive binary reader. -/
namespace Unification.Signalling.OneBitTransfer
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- At a history with square-root masses x,y the two children retain
the parent affinity times the affinity of the chosen question. -/
theorem branch (x y a b c d : R) :
    x*y - ((x*a)*(y*b)+(x*c)*(y*d)) = x*y*(1-(a*b+c*d)) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- The equal-prior mean mass bounds the affinity weight. -/
theorem charge {x y loss cap : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ cap) (h : loss ≤ cap) :
    2*(x*y*loss) ≤ (x*x+y*y)*cap := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.mul_nonneg hx hy)
  have := OrderedRing.mul_le_mul_of_nonneg_right (HistoryResolution.tangent x y) hc
  grind

/-- r counts uses in expectation. a is the remaining affinity. -/
theorem ledger (a r budget : Nat → R) (extra : R)
    (base : a 0 = 1) (empty : r 0 = 0) (zero : budget 0 = 0)
    (step : ∀ i, a i-a (i+1) ≤ budget (i+1)-budget i + extra*(r (i+1)-r i))
    (n : Nat) : 1-a n ≤ budget n + extra*r n := by
  induction n with
  | zero => rw [base,empty,zero]; grind
  | succ n ih =>
    have := step n
    grind

/-- For a binary final decision with root masses (a,c) and (b,d),
squared separation plus squared affinity is at most one. -/
theorem binary {a b c d : R} (p : a*a+c*c = 1) (q : b*b+d*d = 1) :
    (a*a-b*b)*(a*a-b*b)+(a*b+c*d)*(a*b+c*d) ≤ 1 := by
  have h : 0 ≤ (a*c-b*d)*(a*c-b*d) := by
    have := HistoryResolution.tangent (a*c-b*d) 0
    grind
  have eq : (a*a-b*b)*(a*a-b*b)+(a*b+c*d)*(a*b+c*d)+(a*c-b*d)*(a*c-b*d) =
      a*a*(a*a+c*c)+b*b*(b*b+d*d)+(a*a+c*c)*(b*b+d*d)-a*a*(b*b+d*d)-b*b*(a*a+c*c) := by grind
  rw [p,q] at eq
  grind

end Unification.Signalling.OneBitTransfer

#print axioms Unification.Signalling.OneBitTransfer.ledger
#print axioms Unification.Signalling.OneBitTransfer.binary
