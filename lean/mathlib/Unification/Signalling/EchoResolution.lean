import Unification.Signalling.EchoLearning

/-! Detecting a second sampled harmonic by comparing local recurrences. -/
namespace Unification.Signalling.EchoResolution
open Lean.Grind Std EchoLearning
variable {R : Type} [CommRing R]

-- A row contains a centre and its two neighbours' sum.
def minor (x s y t : R) := x*t-y*s

theorem single (q x y : R) : minor x (q*x) y (q*y) = 0 := by
  unfold minor
  grind

theorem split (q r a b u v : R) :
    minor (a+b) (q*a+r*b) (u+v) (q*u+r*v) = (r-q)*(a*v-b*u) := by
  unfold minor
  grind

-- Fix any row (a,b). Compare it with three consecutive centres.
theorem witness (q r a b x y u v : R) :
    minor (a+b) (q*a+r*b) (x+u) (q*x+r*u) +
    minor (a+b) (q*a+r*b) (predict q x y+predict r u v)
      (q*predict q x y+r*predict r u v) -
    q*minor (a+b) (q*a+r*b) (y+v) (q*y+r*v) = (r-q)^2*a*v := by
  unfold minor predict
  grind

-- Five samples can agree with a single mode. The sixth differs.
theorem blind (q r : R) :
    predict q (-q) (-1) = 0 ∧ predict q (-1) 0 = 1 ∧
    predict q 0 1 = q ∧
    2*(predict q 1 q + predict r 1 r) - (q+r)^2 + 4 = (q-r)^2 := by
  unfold predict
  grind

-- For a centre x, s is its neighbours' sum and t the sum at distance two plus 2x.
theorem recurrence (q r a b : R) :
    (q^2*a+r^2*b) = (q+r)*(q*a+r*b) - q*r*(a+b) := by grind

theorem recover {x y s t u v p d : R} (hx : u = p*s-d*x) (hy : v = p*t-d*y) :
    minor x s y t * p = minor x u y v ∧
    minor x s y t * d = minor s u t v := by
  unfold minor
  grind

end Unification.Signalling.EchoResolution
#print axioms Unification.Signalling.EchoResolution.witness
#print axioms Unification.Signalling.EchoResolution.recover
