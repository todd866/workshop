import Unification.Signalling.ReaderFounder

/-! One bit per group. A and B are the empty probabilities of the other members. -/
namespace Unification.Signalling.ReaderGroups
open Lean.Grind Std
variable {R : Type} [CommRing R]

def gain (x y u v A B : R) := (y-v)*B - (x-u)*A

theorem replacement (x y u v A B : R) :
    (u*A-v*B)-(x*A-y*B) = gain x y u v A B := by
  unfold gain
  grind

/-- Cross-multiply to avoid ratios of probabilities close to zero. -/
theorem adjacent (x y u v A B : R) :
    x*y*gain x y u v (u*A) (v*B) =
    x*v*gain x y u v (x*A) (y*B) - (u*y-v*x)*(x-u)*x*A := by
  unfold gain
  grind

/-- Contrast times group size for one uniformly sampled spokesperson. -/
theorem sample_change (g j a b : R) :
    ((g-(j+1))*a+(j+1)*b)-((g-j)*a+j*b) = b-a := by grind

theorem matched (a b : R) :
    (2+b*b)-(2+a*a) = (b-a)*(b+a) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem no_recovery {x y u v A B : R} (hx : 0 < x) (hy : 0 < y)
    (hv : 0 < v) (ha : 0 < A) (cost : 0 < x-u) (ratio : 0 < u*y-v*x)
    (loss : gain x y u v (x*A) (y*B) ≤ 0) :
    gain x y u v (u*A) (v*B) < 0 := by
  have h := adjacent x y u v A B
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ratio cost) hx) ha
  have q := OrderedRing.mul_le_mul_of_nonneg_left loss (le_of_lt (OrderedRing.mul_pos hx hv))
  apply Classical.byContradiction
  intro neg
  have hn : 0 ≤ gain x y u v (u*A) (v*B) := by grind
  have z := OrderedRing.mul_nonneg (le_of_lt (OrderedRing.mul_pos hx hy)) hn
  grind

end Unification.Signalling.ReaderGroups
#print axioms Unification.Signalling.ReaderGroups.no_recovery
