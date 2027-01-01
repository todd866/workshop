import Unification.Signalling.EchoBuffer

/-! Shared changes of reference versus independent loss of stored readings. -/
namespace Unification.Signalling.EchoDrift
open Lean.Grind Std
open EchoBuffer
variable {R : Type} [CommRing R]

-- Five times the bias. u and v are the older and newer keep probabilities.
def shared (a b c u v : R) :=
  u*v*pooled a b c + (1-u)*v*pooled a b 0 +
  u*(1-v)*(4*a*(1-b*c)) + (1-u)*(1-v)*pooled a 0 0

theorem staleAgreement (b c : R) :
    (1+4*b)*(1+4*c)+4*(1-b)*(1-c) = 5*(1+4*b*c) := by grind

theorem difference (a b c u v : R) :
    shared a b c u v - pooled a (v*b) (u*v*c) =
      u*(1-v)*b*c*(3*v-4*a*(1+v)) := by
  unfold shared pooled
  grind

theorem override (a b c u v : R) :
    shared a b c u v - 5*a = -a+v*b+u*v*c+u*b*c*(3*v-4*a) := by
  unfold shared pooled
  grind

-- Likelihood weights multiplied by 125 given the current label.
def hi (t : R) := 1+4*t
def lo (t : R) := 1-t

-- Older readings disagree and the newest differs from both.
theorem latestVsMiddle (t u v : R) :
    hi t*(v*lo t*lo (u*t)+(1-v)*(1-u*t^2)) -
    lo t*(v*hi t*lo (u*t)+(1-v)*(1-u*t^2)) =
    5*t*(1-v)*(1-u*t^2) := by unfold hi lo; grind

theorem middleVsOldest (t u : R) :
    hi t*lo (u*t)-lo t*hi (u*t) = 5*t*(1-u) := by unfold hi lo; grind

-- Older readings agree against the newest. The likelihood margin equals
-- five times the population score difference, for equal raw accuracy.
theorem conflict (t u v : R) :
    lo t*(v*hi t*hi (u*t)+(1-v)*(1+4*u*t^2)) -
    hi t*(v*lo t*lo (u*t)+(1-v)*(1+4*u*t^2)) =
    5*(shared t t t u v - 5*t) := by
  unfold hi lo shared pooled
  grind

end Unification.Signalling.EchoDrift
