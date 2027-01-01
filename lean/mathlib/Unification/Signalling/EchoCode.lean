import Unification.Signalling.EchoReturn

/-! Cost of compressing the fourth observation when the other three are visible. -/
namespace Unification.Signalling.EchoCode
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- The shared-history example is the equal-count case.
theorem phasePenalty (z : R) :
    2*((2-z)^2+(-1-z)^2)-9 = (2*z-1)^2 := by
  rw [EchoReturn.collision]
  grind

-- A and B are target sums, x and y counts. Clear denominators x*y*(x+y).
theorem merge (x y A B : R) :
    (x+y)*(y*A^2+x*B^2)-x*y*(A+B)^2 = (y*A-x*B)^2 := by grind

-- Even a decoder which can see the shared history must separate distinct means.
theorem separate {C : Type} (decode : C → R) {i j : C} {x y A B : R}
    (hi : x*decode i = A) (hj : y*decode j = B) (h : y*A ≠ x*B) : i ≠ j := by
  intro e
  subst j
  grind

-- With four different means, a three-symbol alphabet cannot attain full risk.
theorem four {C : Type} (decode : C → R) (code : Fin 4 → C)
    (mass total : Fin 4 → R)
    (h : ∀ i, mass i * decode (code i) = total i)
    (distinct : ∀ i j, i ≠ j → mass j * total i ≠ mass i * total j) :
    ∀ i j, code i = code j → i = j := by
  intro i j e
  by_cases he : i = j
  · exact he
  · exact False.elim (separate decode (h i) (h j) (distinct i j he) e)

end Unification.Signalling.EchoCode
#print axioms Unification.Signalling.EchoCode.four
