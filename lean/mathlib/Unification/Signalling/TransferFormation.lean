import Unification.Signalling.TransferContact

/-! Joint search for a shared reserve and voluntary maintenance after entry. -/
namespace Unification.Signalling.TransferFormation
open Lean.Grind Std

theorem values (L I s S k d h r : Rat)
    (linked : L = s+S+d*(h*L+(1-h)*I))
    (idle : I = s-k+d*(r*L+(1-r)*I)) :
    (L-I)*(1-d*(h-r)) = S+k := by
  apply TransferContact.gap L I (s-k) (S+k) d h r _ idle
  grind

theorem joint (z d h r v S k T : Rat)
    (eq : z*(1-d*(h-r)) = S+k) (pos : 0 < 1-d*(h-r)) :
    (k ≤ d*r*z ∧ T ≤ d*(h-v)*z) ↔
    (k*(1-d*h) ≤ d*r*S ∧ T*(1-d*(h-r)) ≤ d*(h-v)*(S+k)) := by
  have id : (d*r*z-k)*(1-d*(h-r)) = d*r*S-k*(1-d*h) := by
    have := congrArg (fun w => d*r*w) eq
    grind
  rw [TransferContact.threshold z d h r v (S+k) T eq pos]
  constructor
  · rintro ⟨a,b⟩
    have := Rat.mul_nonneg (show 0 ≤ d*r*z-k by grind)
      (show 0 ≤ 1-d*(h-r) by grind)
    grind
  · rintro ⟨a,b⟩
    refine ⟨?_, by grind⟩
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_pos (show 0 < k-d*r*z by grind) pos
    grind

-- Jointly acceptable search never raises the stake above the value
-- of a link that can never be replaced.
theorem ceiling (z d h r v S k T : Rat)
    (eq : z*(1-d*(h-r)) = S+k)
    (seek : k ≤ d*r*z) (stay : T ≤ d*(h-v)*z)
    (a : 0 ≤ 1-d*h) (b : 0 ≤ d*(h-v)) :
    T*(1-d*h) ≤ d*(h-v)*S := by
  have cap : z*(1-d*h) ≤ S := by grind
  have := Rat.mul_nonneg a (show 0 ≤ d*(h-v)*z-T by grind)
  have := Rat.mul_nonneg b (show 0 ≤ S-z*(1-d*h) by grind)
  grind

theorem idleGain (L I s S k d h r : Rat)
    (linked : L = s+S+d*(h*L+(1-h)*I))
    (idle : I = s-k+d*(r*L+(1-r)*I)) :
    ((1-d)*I-s)*(1-d*(h-r)) = d*r*S-k*(1-d*h) := by
  have := congrArg (fun w => d*r*w) (values L I s S k d h r linked idle)
  have := congrArg (fun w => w*(1-d*(h-r))) idle
  grind

end Unification.Signalling.TransferFormation
