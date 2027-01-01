import Unification.Signalling.EchoTrigger

/-! The effect of using a sampled phase as the reference for a single vote. -/
namespace Unification.Signalling.EchoSeed
open Lean.Grind Std EchoRenew
variable {R : Type} [CommRing R]

-- q is the probability of storing the focal phase, z the dot product
-- between the rival reference masses and their population frequencies.
def propose (p a b c d q z : R) :=
  p + (1-p-z)*p^2 - (1-q)*p*squares a b c d

theorem excess (p a b c d q z : R) :
    propose p a b c d q z - vote p a b c d =
    p*(q*squares a b c d-p*z) := by
  unfold propose vote
  grind

theorem fresh (p a b c d : R) :
    propose p a b c d p (squares a b c d) = vote p a b c d := by
  unfold propose vote
  grind

-- Scale by the probability of agreement. No division at a null event.
theorem pair (p a b c d q z : R)
    (hq : (p^2+squares a b c d)*q = p^2)
    (hz : (p^2+squares a b c d)*z = a^3+b^3+c^3+d^3) :
    (p^2+squares a b c d)*(propose p a b c d q z - vote p a b c d) =
    p^2*(a^2*(p-a)+b^2*(p-b)+c^2*(p-c)+d^2*(p-d)) := by
  rw [excess]
  unfold squares at *
  grind

end Unification.Signalling.EchoSeed
