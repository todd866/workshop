import Unification.Signalling.EchoRetention

/-! A two-point redraw count with the independent first two factorial moments. -/
namespace Unification.Signalling.EchoOrder
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Population n, ordinary count r, weights 3 and 10*n with sum d.
def mix (n r : R) (f : R → R) := 3*f n + 10*n*f r

theorem moments (n r d : R) (hr : 13*r = 3*(n-1)) (hd : d = 10*n+3) :
    13*mix n r (fun x => x) = 3*d*n ∧
    169*mix n r (fun x => x*(x-1)) = 9*d*n*(n-1) ∧
    2197*mix n r (fun x => x*(x-1)*(x-2)) =
      d*n*(n-1)*(27*(n-2)+300) := by
  unfold mix
  grind

-- The same centred second moment for any count with these two moments.
theorem square (n r m₁ m₂ : R) (hr : 13*r = 3*(n-1))
    (h₁ : 13*m₁ = 3*n) (h₂ : 169*m₂ = 9*n*(n-1)) :
    169*(m₂ + m₁ - 2*r*m₁ + r^2) = 3*(10*n+3) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

-- Apply to the contribution of the all-redraw event to the squared deviation.
theorem cap (n r q : R) (hr : 13*r = 3*(n-1)) (hn : 0 < 10*n+3)
    (mass : 169*q*(n-r)^2 ≤ 3*(10*n+3)) :
    q*(10*n+3) ≤ 3 := by
  by_cases h : q*(10*n+3) ≤ 3
  · exact h
  have eq : 169*q*(n-r)^2 = q*(10*n+3)^2 := by grind
  have := OrderedRing.mul_pos hn (show 0 < q*(10*n+3)-3 by grind)
  grind

end Unification.Signalling.EchoOrder
#print axioms Unification.Signalling.EchoOrder.moments
#print axioms Unification.Signalling.EchoOrder.cap
