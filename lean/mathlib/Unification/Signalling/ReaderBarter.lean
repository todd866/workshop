import Unification.Signalling.ReaderConsult

/-! Parcel types are visible before exchange. Quality is hidden. -/
namespace Unification.Signalling.ReaderBarter
open Lean.Grind Std
open Unification.Signalling.ReaderConsult
variable {R : Type} [CommRing R]

/-- Expected return when the marginal mismatch rate is m and joint rate is j. -/
def returnValue (m j own other fee : R) :=
  (1-2*m+j)*own + (m-j)*own + j*(other-fee)

theorem weights (m j x y price : R) :
    returnValue m j x y price = (1-m)*x+j*y-j*price := by
  unfold returnValue
  grind

theorem benefit (m j x y price : R) :
    returnValue m j x y price - (1-m)*x = j*(y-price) := by
  unfold returnValue
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A positive fee rules out a strict improvement to both when either
parcel already fits its holder. u,v indicate mismatches. -/
theorem consent {u v x y price : R} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hx : price < x) (hy : price < y) (hp : 0 < price) :
    ((1-u)*x < v*y-price ∧ (1-v)*y < u*x-price) ↔ u = 1 ∧ v = 1 := by
  rcases hu with h|h <;> rcases hv with k|k <;> subst u <;> subst v <;> grind

theorem access {m j gain leak send listen : R}
    (hj : 0 < j) (hm : 0 < 1-m)
    (entry : listen < (1-m)*leak*gain)
    (signal : send < j*(1-leak)*gain) :
    j*listen+(1-m)*send < j*(1-m)*gain :=
  budget hj hm entry signal

end Unification.Signalling.ReaderBarter
#print axioms Unification.Signalling.ReaderBarter.consent
