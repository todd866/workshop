import Unification.Signalling.EchoPhase

/-! A reversible concentration step on three relative phase readings. -/
namespace Unification.Signalling.EchoReference
open Lean.Grind Std EchoPhase

abbrev Phase := Fin 5

def pack (a b c : Phase) : Phase × Phase × Phase :=
  (if b = c then b else a, b-a, c-a)

def unpack (z : Phase × Phase × Phase) : Phase × Phase × Phase :=
  let a := if z.2.1 = z.2.2 then z.1-z.2.1 else z.1
  (a, a+z.2.1, a+z.2.2)

set_option maxRecDepth 4096 in
theorem restore : ∀ a b c : Phase, unpack (pack a b c) = (a,b,c) := by decide

theorem reuse (a b c : Phase) (x y d : Nat) :
    let z := (pack a b c).1.val
    (shear 5 x y z d + (5-(x+y+d)%5))%5 = z :=
  undo 5 x y _ d (pack a b c).1.isLt

variable {R : Type} [CommRing R]

-- p is the mass at the reference, q the mass of each alternative.
def win (p q : R) := p*(1-4*q^2)+(1-p)*p^2

theorem advantage {p q : R} (h : p+4*q = 1) :
    4*(win p q-p) = p*(1-p)*(5*p-1) := by
  unfold win
  grind

theorem bias {p q b : R} (hp : 5*p = 1+4*b) (hq : 5*q = 1-b) :
    5*(5*win p q-1) = 4*b*(6+3*b-4*b^2) := by
  unfold win
  grind

theorem peak (b : R) :
    16*(6+3*b-4*b^2) = 105-(8*b-3)^2 := by grind

end Unification.Signalling.EchoReference
#print axioms Unification.Signalling.EchoReference.restore
#print axioms Unification.Signalling.EchoReference.bias
