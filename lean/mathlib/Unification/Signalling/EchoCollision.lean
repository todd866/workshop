import Unification.Signalling.EchoUpkeep

/-! A controlled swap can destroy the local record while preserving joint state. -/
namespace Unification.Signalling.EchoCollision
open Lean.Grind Std EchoReference

def exchange (active : Bool) (z : Phase × Phase) :=
  if active then z.swap else z

theorem restore (active : Bool) (z : Phase × Phase) :
    exchange active (exchange active z) = z := by
  cases active <;> rfl

theorem exported (x bath : Phase) :
    exchange true (x,bath) = (bath,x) := rfl

theorem noFlag (read : Phase → Bool) :
    ¬ ∀ (active : Bool) (x bath : Phase),
      read (exchange active (x,bath)).1 = active := by
  intro h
  have a : read 0 = true := h true 0 0
  have b : read 0 = false := h false 0 0
  simp [a] at b

variable {R : Type} [CommRing R]

-- Five times the post-contact population of one phase.
def update (f p : R) := 5*(1-f)*p + f

theorem contrast (f p q : R) :
    update f p - update f q = 5*(1-f)*(p-q) := by unfold update; grind

theorem compose (f g p : R) :
    (1-g)*update f p + g = update (f+g-f*g) p := by unfold update; grind

end Unification.Signalling.EchoCollision
