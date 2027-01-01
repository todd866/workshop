import Unification.Signalling.EchoWiring

/-! Two descriptions of exactly the same response repertoire. -/
namespace Unification.Signalling.EchoEncoding

-- Lists run from the largest occupancy count to zero.
def readFrom (p : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (p ^^ b) :: readFrom (p ^^ b) bs

def writeFrom (p : Bool) : List Bool → List Bool
  | [] => []
  | a :: actions => (p ^^ a) :: writeFrom a actions

theorem roundtrip (p : Bool) (s : List Bool) :
    readFrom p (writeFrom p s) = s ∧ writeFrom p (readFrom p s) = s := by
  induction s generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases p <;> cases b <;> simp [readFrom, writeFrom, ih]

theorem flip_carry (p : Bool) (s : List Bool) :
    readFrom (!p) s = (readFrom p s).map Bool.not := by
  induction s generalizing p with
  | nil => rfl
  | cons b bs ih =>
    have h : ((!p) ^^ b) = !(p ^^ b) := by cases p <;> cases b <;> decide
    simp only [readFrom, List.map_cons, h, ih]

theorem flip_entry (p b : Bool) (s : List Bool) :
    readFrom p ((!b) :: s) = (readFrom p (b :: s)).map Bool.not := by
  have h : (p ^^ (!b)) = !(p ^^ b) := by cases p <;> cases b <;> decide
  simp only [readFrom, List.map_cons, h, flip_carry]

open Lean.Grind Std

-- A positive test whose offspring return falls strictly short of
-- a competitor's lower bound separates the two growth rates.
theorem upper {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]
    (E : (I → R) → R) (T : (I → R) → I → R) (h : I → R)
    (rate bound : R) (positive : 0 < E h)
    (strict : ∀ f g, (∀ i, f i < g i) → E f < E g)
    (scale : ∀ a f, E (fun i => a*f i) = a*E f)
    (stationary : E (T h) = rate*E h)
    (test : ∀ i, T h i < bound*h i) : rate < bound := by
  have b := strict _ _ test
  rw [stationary, scale] at b
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_nonneg (show 0 ≤ rate-bound by grind)
    (show 0 ≤ E h by grind)
  grind

end Unification.Signalling.EchoEncoding
