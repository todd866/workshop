import Unification.Signalling.EchoWork

/-! Voting when independent five-state references have aged unequally. -/
namespace Unification.Signalling.EchoBuffer
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Five times the output bias before vote noise. The first input breaks ties.
def pooled (a b c : R) := 4*a+b+c+3*b*c-4*a*b*c

theorem law (a b c : R) :
    (1+4*a)*(25-(1+4*b)*(1+4*c)-4*(1-b)*(1-c)) +
      5*(1+4*b)*(1+4*c) = 25+20*pooled a b c := by
  unfold pooled
  grind

theorem equal (a : R) : pooled a a a = a*(6+3*a-4*a^2) := by
  unfold pooled
  grind

theorem tie (a b c : R) :
    pooled a b c - pooled b a c = 3*(a-b)*(1-c) := by
  unfold pooled
  grind

theorem early (a b c r : R) :
    r*pooled a b c - pooled (r*a) (r*b) (r*c) =
      r*(1-r)*b*c*(3-4*(1+r)*a) := by
  unfold pooled
  grind

theorem fresh (a b c d : R) :
    pooled a b c - pooled d b c = 4*(a-d)*(1-b*c) := by
  unfold pooled
  grind

theorem other (a b c d : R) :
    pooled a b c - pooled a d c = (b-d)*(1-c+4*c*(1-a)) := by
  unfold pooled
  grind

end Unification.Signalling.EchoBuffer
#print axioms Unification.Signalling.EchoBuffer.early
