import Unification.Signalling.ReaderCoincidence

/-! Two equiprobable demand regimes. A and B denote signed OR advantages
including regime frequencies and the receiver's share. -/
namespace Unification.Signalling.ReaderRepertoire
open Lean.Grind Std
variable {R : Type} [CommRing R]

def idle (s u v A B : R) := (s*u+(1-s)*v)*A+(s*v+(1-s)*u)*B

theorem slope (s t u v A B : R) :
    idle t u v A B - idle s u v A B = (t-s)*(u-v)*(A-B) := by
  unfold idle
  grind

theorem reversal (s u v A B : R) :
    idle (1-s) u v A B + idle s u v A B = (u+v)*(A+B) := by
  unfold idle
  grind

theorem fair (s u v A B : R) (h : 2*s = 1) :
    2*idle s u v A B = (u+v)*(A+B) := by
  have e := reversal s u v A B
  have eq : 1-s = s := by grind
  rw [eq] at e
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- If the fixed table wins at both endpoints against a particular
challenger, the same holds for every mixture. -/
theorem between {p d e : R} (h : 0 ≤ p) (k : p ≤ 1)
    (hd : 0 < d) (he : 0 < e) :
    0 < d+(e-d)*p :=
  Unification.Signalling.ReaderCoincidence.control hd he h k

theorem rising {s t u v A B : R} (hs : s < t) (hu : v < u) (ha : B < A) :
    idle s u v A B < idle t u v A B := by
  have e := slope s t u v A B
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < t-s by grind)
    (show 0 < u-v by grind)) (show 0 < A-B by grind)
  grind

end Unification.Signalling.ReaderRepertoire
#print axioms Unification.Signalling.ReaderRepertoire.rising
