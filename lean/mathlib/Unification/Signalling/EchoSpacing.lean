import Unification.Signalling.EchoRegeneration

/-! Two aligned exposures in the independent phase reader. -/
namespace Unification.Signalling.EchoSpacing
open Lean.Grind Std EchoRegeneration

variable {R : Type} [CommRing R]

-- The next bias is advance 10 b / 65 at survival 10/13.
theorem drift (b : R) :
    advance 10 b - 65*b = 5*b*(4*b-1)*(1-2*b) := by
  unfold advance
  grind

theorem pulse (b p : R) (h : 6*p = 1+5*b) :
    3*(4*p-1) = 10*b-1 := by grind

theorem residual (b w : R) : ((1-b)*w)^2 - w^2 = b*(b-2)*w^2 := by grind

-- Outward rounding to millionths on the interval [0,1].
def scale : Nat := 1000000
def rounded (up : Bool) (b : Nat) : Nat :=
  let d := 13*scale^2
  (2*b*(6*scale^2+3*b*scale-4*b^2) + (if up then d-1 else 0)) / d

def enclosure (up : Bool) : Nat → Nat
  | 0 => if up then 166667 else 166666
  | n+1 => rounded up (enclosure up n)

theorem crossing :
    10 * enclosure false 19 > scale ∧ 10 * enclosure true 20 < scale := by decide

end Unification.Signalling.EchoSpacing
#print axioms Unification.Signalling.EchoSpacing.crossing
