import Unification.Signalling.EchoCode

/-! Sender reinforcement against a fixed response law and transfer across groups. -/
namespace Unification.Signalling.EchoContact
open Lean.Grind Std
variable {R : Type} [CommRing R]

def hit (p u v : R) := p*u+(1-p)*v

-- p is the probability of the first label. On success the chosen weight rises by one.
-- With previous total N, the step size t is 1/(N+1).
def after (p u v t : R) :=
  p*u*(p+t*(1-p))+(1-p)*v*(p-t*p)+(1-hit p u v)*p

theorem drift (p u v t : R) :
    after p u v t - p = t*p*(1-p)*(u-v) := by
  unfold after hit
  grind

theorem returnGain (p u v t : R) :
    hit (after p u v t) u v - hit p u v = t*p*(1-p)*(u-v)^2 := by
  unfold after hit
  grind

theorem swap (p u v : R) : hit (1-p) v u = hit p u v := by
  unfold hit
  grind

theorem transfer (p u v : R) :
    hit p u v + hit (1-p) u v = u+v := by
  unfold hit
  grind

-- A mixture of receivers can cancel the sender's learning signal.
theorem mixture (p u v t w : R) :
    after p (hit w u v) (hit w v u) t - p =
      t*p*(1-p)*(2*w-1)*(u-v) := by
  rw [drift]
  unfold hit
  grind

end Unification.Signalling.EchoContact
#print axioms Unification.Signalling.EchoContact.returnGain
#print axioms Unification.Signalling.EchoContact.mixture
