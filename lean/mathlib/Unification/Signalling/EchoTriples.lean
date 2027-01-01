import Unification.Signalling.EchoSupport

/-! Three failure flags with fixed one- and two-flag laws. -/
namespace Unification.Signalling.EchoTriples
open Lean.Grind Std EchoSupport
variable {R : Type} [CommRing R]

-- Probabilities per word with zero, one and two failures. Three has mass t.
def noneFail (f t : R) := 1-3*f+3*f^2-t
def oneFail (f t : R) := f-2*f^2+t
def twoFail (f t : R) := f^2-t

theorem pair (f t : R) :
    noneFail f t + oneFail f t = (1-f)^2 ∧
    oneFail f t + twoFail f t = f*(1-f) ∧
    twoFail f t + t = f^2 := by
  unfold noneFail oneFail twoFail
  grind

theorem forced {a b c f t : R} (h : a+b = (1-f)^2)
    (j : b+c = f*(1-f)) (k : c+t = f^2) :
    a = noneFail f t ∧ b = oneFail f t ∧ c = twoFail f t := by
  unfold noneFail oneFail twoFail
  grind

theorem marker (f g : R) :
    3*twoFail f 0 = 3*f^2 ∧ 3*twoFail g (g^2) = 0 := by
  unfold twoFail
  grind

theorem mixture (G D P Q U V w : R) :
    score G D (w*P+(1-w)*U) (w*Q+(1-w)*V) =
      w*score G D P Q+(1-w)*score G D U V := by
  unfold score
  grind

theorem repeated (G D f : R) :
    9*score G D (1-(1-3*f^2)^5) 0 - D =
    9*(G-D)*(1-(1-3*f^2)^5)-D := by
  unfold score
  grind

end Unification.Signalling.EchoTriples
#print axioms Unification.Signalling.EchoTriples.forced
#print axioms Unification.Signalling.EchoTriples.mixture
