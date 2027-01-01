import Unification.Signalling.EchoContact

/-! Repair by a relative bit flip after common negative feedback. -/
namespace Unification.Signalling.EchoTranslation
open Lean.Grind Std EchoContact
variable {R : Type} [CommRing R]

def change (h : R) := h*(1-h)+(1-h)*h
def fail (e u : R) := e*u+(1-e)*(1-u)
def advance (s f e u v p : R) :=
  s*hit p (1-f*fail e u) (f*fail e v)
def denom (s f e u v : R) := 1-s+s*f*(fail e u+fail e v)

theorem randomise (h : R) : 1-2*change h = (2*h-1)^2 := by
  unfold change
  grind

-- A new encounter begins at a fair orientation with probability 1-s.
theorem centred (s f e u v p : R) :
    2*advance s f e u v p - s =
      (1-denom s f e u v)*(2*p-1)+s*f*(1-2*e)*(u-v) := by
  unfold advance hit denom fail
  grind

theorem gain {s f e u v p : R}
    (h : 2*p = 1-s+2*advance s f e u v p) :
    denom s f e u v * (2*hit p u v - (u+v)) =
      s*f*(1-2*e)*(u-v)^2 := by
  have c := centred s f e u v p
  have j : denom s f e u v*(2*p-1) = s*f*(1-2*e)*(u-v) := by grind
  have k := congrArg (fun x => x*(u-v)) j
  unfold hit
  grind

theorem speed (s f g e u v : R) :
    g*denom s f e u v - f*denom s g e u v = (g-f)*(1-s) := by
  unfold denom
  grind

end Unification.Signalling.EchoTranslation
#print axioms Unification.Signalling.EchoTranslation.gain
