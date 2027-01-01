import Unification.Signalling.ReaderBarter

/-! Timing of contact before voluntary exchange. -/
namespace Unification.Signalling.ReaderContact
open Lean.Grind Std
open Unification.Signalling.ReaderBarter

/-- Number of possible relative starts admitting overlap on a cycle. -/
def starts (k a b : Nat) : Nat :=
  if a = 0 ∨ b = 0 then 0 else min k (a+b-1)

theorem shut (k a : Nat) : starts k a 0 = 0 := by
  simp [starts]

theorem extend {k a b : Nat} (hb : 0 < b) (ha : 0 < a ∨ b = 1)
    (room : a+b ≤ k) : starts k (a+1) b = starts k a b + 1 := by
  unfold starts
  split <;> split <;> omega

theorem full {k a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : k < a+b) :
    starts k a b = k := by
  unfold starts
  split <;> omega

variable {R : Type} [CommRing R]

def contact (z m j own other fee : R) :=
  (1-z)*((1-m)*own) + z*returnValue m j own other fee

theorem extra (z dz m j own other fee price : R) :
    contact (z+dz) m j own other fee - price - contact z m j own other fee =
    dz*j*(other-fee)-price := by
  unfold contact
  rw [weights]
  grind

theorem withdraw (a b width other price : R) :
    (a-width*price)-(b-other*price) =
    (a-(width-1)*price)-(b-(other-1)*price) := by grind

end Unification.Signalling.ReaderContact
#print axioms Unification.Signalling.ReaderContact.extra
