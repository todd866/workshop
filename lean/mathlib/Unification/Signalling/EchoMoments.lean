import Unification.Signalling.EchoPolarity

/-! Period averages of polynomial functions of instantaneous absolute error. -/
namespace Unification.Signalling.EchoMoments
open Lean.Grind Std

section
variable {R : Type} [CommRing R]

-- Integrating e^k over a decay from h to l gives τ (h^k-l^k)/k.
theorem second (h l : R) (symm : h+l = 1) :
    h^2-l^2 = h-l := by grind

theorem third (h l : R) (symm : h+l = 1) :
    4*(h^3-l^3) = (h-l)*(3+(h-l)^2) := by grind

theorem quadratic (h l scale m₁ m₂ a b c : R) (symm : h+l = 1)
    (first : m₁ = scale*(h-l)) (next : 2*m₂ = scale*(h^2-l^2)) :
    2*(a+b*m₁+c*m₂) = 2*a+(2*b+c)*m₁ := by
  have := second h l symm
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem excluded (p q r s u : R)
    (hp : p ≤ 5389816) (hq : 4533637 ≤ q)
    (hs : s ≤ 2697755) (hu : 2339418 ≤ u)
    (shape : q ≤ s ∨ EchoPolarity.admissible (p-q) (q-r) (r-s) (s-u)) :
    False := by
  rcases shape with inc | dec
  · grind
  · have := EchoPolarity.prediction p q r s u dec
    grind
end

-- Error excursion is (50^n - 9^n)/(50^n + 9^n). Units are 10⁻⁹/min.
def inside (n lo hi : Nat) : Bool :=
  let x := 50^n - 9^n
  let y := 50^n + 9^n
  let den := n*y^3
  let num := 1994000*den + 1400000*x*(3*y^2+x^2)
  decide (0 < den ∧ lo*den ≤ num ∧ num ≤ hi*den)

theorem cubic_witness :
    (inside 1 4763505 5389816 && inside 2 4533637 4773964 &&
     inside 4 3125633 3473052 && inside 8 2614348 2697755 &&
     inside 16 2339418 3093963) = true := by decide

end Unification.Signalling.EchoMoments
