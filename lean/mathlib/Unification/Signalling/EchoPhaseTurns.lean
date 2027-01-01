import Unification.Signalling.EchoPhaseStability

/-! Algebra and scale checks for the stationary curve. -/
namespace Unification.Signalling.EchoPhaseTurns
open Lean.Grind Std

-- The derivative of a cubic monomial in direction v.
def first {R : Type} [CommRing R] (x y z u v w : R) :=
  u*y*z + x*v*z + x*y*w

theorem expansion {R : Type} [CommRing R] (x y z u v w t : R) :
    (x+t*u)*(y+t*v)*(z+t*w) =
    x*y*z + t*first x y z u v w + t*t*(u*v*z+u*y*w+x*v*w) + t*t*t*u*v*w := by
  unfold first
  grind

-- Injectivity after adding the mass row forces a single tangent direction.
theorem tangent {V W R : Type} [CommRing R]
    (f : V → W) (mass : V → R) (scale : R → V → V)
    (zero : W) (v : V) (hv : f v = zero) (hm : mass v = 1)
    (hom : ∀ c x, f x = zero → f (scale c x) = zero)
    (lin : ∀ c x, mass (scale c x) = c * mass x)
    (inj : ∀ x y, f x = f y → mass x = mass y → x = y)
    (w : V) (hw : f w = zero) : w = scale (mass w) v := by
  apply inj
  · rw [hw, hom _ _ hv]
  · rw [lin, hm]
    grind

theorem bounds :
    4000*2*6*101 < 10^13 ∧
    47428119776*5474165760 < 10^12*259774681 ∧
    10^12*259774681 < 47458074442*5474165760 ∧
    47458074442-47428119776 > 29954000 ∧
    2*43^2*10^6 < 47428119775 := by decide

end Unification.Signalling.EchoPhaseTurns
