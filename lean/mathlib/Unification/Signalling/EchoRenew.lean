import Unification.Signalling.EchoBuffer

/-! Sampling a finite five-label population with replacement, after cue withdrawal. -/
namespace Unification.Signalling.EchoRenew
open Lean.Grind Std
variable {R : Type} [CommRing R]

def squares (a b c d : R) := a^2+b^2+c^2+d^2

def spread (a b c d : R) :=
  (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2

def vote (p a b c d : R) := p*(1-squares a b c d)+(1-p)*p^2

theorem balanced (p q : R) : vote p q q q q = EchoReference.win p q := by
  unfold vote squares EchoReference.win
  grind

theorem penalty (p a b c d : R) :
    4*vote p a b c d + p*spread a b c d =
    p*(4-(a+b+c+d)^2)+4*(1-p)*p^2 := by
  unfold vote squares spread
  grind

theorem margin (p a b c d : R) :
    vote p a b c d - vote a p b c d =
    (p-a)*(1+p+a-p^2-squares a b c d) := by
  unfold vote squares
  grind

-- Five times the expected change in count under a single random overwrite.
def drift5 (r p a b c d : R) := 1-r+5*r*vote p a b c d-5*p

theorem change (r p a b c d : R) (h : p+a+b+c+d = 1) :
    4*drift5 r p a b c d =
    4*(1-r)*(1-5*p)+5*r*p*((1-p)*(5*p-1)-spread a b c d) := by
  unfold drift5 vote squares spread
  grind

-- Excess over a single read on the first interior write, before redraw noise.
-- The input probabilities are (8+4k)/100 and (23-k)/100 for each rival.
theorem recruitment (k : R) :
    let x := 8+4*k
    let y := 23-k
    x*(10000-4*y^2)+(100-x)*x^2-10000*x =
      5*x*(100-x)*(k-3) := by
  dsimp
  grind

end Unification.Signalling.EchoRenew
