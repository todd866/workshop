import Unification.Signalling.EchoResidual

/-! A post-decision reading can score a change of action. -/
namespace Unification.Signalling.EchoAudit
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- x and y are the conditional joint masses of a history with each target.
theorem fresh (x y change offset b : R) :
    change*(x*(offset+b)+y*(offset-b)-offset*(x+y)) =
      b*change*(x-y) := by grind

-- A reused score can be biased even if its average error is zero.
theorem reuse (x y a b e : R) :
    a*(x+e)+b*(y-e) - (a*x+b*y) = (a-b)*e := by grind

-- A mixture of a fresh and a reused draw.
theorem mixedDraw (f x y price : R) :
    ((1-f)*x+f*y)-price = (x-price)+f*(y-x) := by grind

-- Net information gain from optimising separate actions after a binary signal.
theorem splitGain (x y u v : R) :
    (x+v)-(x+y) = v-y ∧ (x+v)-(u+v) = x-u := by grind

-- Multiplying by the positive separation of count means avoids division.
theorem pooled (q a b x y : R) :
    (a-b)*y + ((q*a+(1-q)*b)-b)*(x-y) = (a-b)*(q*x+(1-q)*y) := by grind

end Unification.Signalling.EchoAudit
