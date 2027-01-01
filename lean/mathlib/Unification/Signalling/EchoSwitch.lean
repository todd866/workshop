import Unification.Signalling.EchoRecurrence

/-! An old consensus and a newly sampled target. -/
namespace Unification.Signalling.EchoSwitch
open Lean.Grind Std EchoRecurrence
variable {R : Type} [CommRing R]

theorem voteGain (n i squares : R) :
    repeated n i squares - i*n^2 = i*(i*n-squares) := by unfold repeated; grind

-- p and q are the new and old phase masses. Each remaining phase has mass u.
theorem afterChange (u r s : R) :
    let p := u+r*s
    let q := u+r*(1-s)
    p*(p+q+3*u)-(p^2+q^2+3*u^2) =
      r*((5*s-1)*u+r*(2*s-1)*(1-s)) := by grind

theorem atFourFifths (s : R) :
    160*((5*s-1)+20*(2*s-1)*(1-s)) = 865-(80*s-65)^2 := by grind

-- A copying reader's bias a evolves by a scalar affine update.
def next (s hazard a : R) := 4*s+(1-s)*(4-5*hazard)*a

theorem copyBalance (s hazard a : R) :
    next s hazard a = 5*a ↔ (5-(1-s)*(4-5*hazard))*a = 4*s := by
  unfold next
  constructor <;> intro <;> grind

-- A frozen-target probe includes the same sensory and noise contributions.
theorem probe (base hazard x y : R) :
    (4*base+(4-5*hazard)*(x-base)) - (4*base+(4-5*hazard)*(y-base)) =
      (4-5*hazard)*(x-y) := by grind

end Unification.Signalling.EchoSwitch
