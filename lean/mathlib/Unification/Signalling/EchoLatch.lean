import Unification.Signalling.EchoTiming

/-! Gain from a bank of binary switches with independent decay. -/
namespace Unification.Signalling.EchoLatch
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem bit_noise (p c : R) :
    p*(c-1)^2+(1-p)*c^2 = (c-p)^2+p*(1-p) := by grind

-- Variance of a sum with common pairwise covariance r.
theorem variance_step (b n r : R) :
    b*n + b*(b-1)*r + n + 2*b*r = (b+1)*n+(b+1)*b*r := by grind

-- Fitted source weight x / d, where d is the feature second moment.
theorem training (x d w u : R) (fit : d*w=x) :
    (2*w*x-d*w^2)-(2*u*x-d*u^2) = d*(w-u)^2 := by grind

theorem transfer (x y d w : R) (fit : d*w=x) :
    d*(2*w*y-d*w^2) = x*(2*y-x) := by grind

-- v includes shared variance, n includes only independent noise.
def den (v n b : R) := v*b+n

theorem marginal (v n b g a c : R)
    (before : den v n b*a=g*b) (after : den v n (b+1)*c=g*(b+1)) :
    den v n b * den v n (b+1) * (c-a) = g*n := by
  rw [show den v n b * den v n (b+1) * (c-a) =
    den v n b * (den v n (b+1)*c) - den v n (b+1)*(den v n b*a) by grind,
    before, after]
  unfold den
  grind

theorem growth (v n b : R) :
    den v n (b+1)*den v n (b+2)-den v n b*den v n (b+1) =
      2*v*den v n (b+1) := by
  unfold den
  grind

end Unification.Signalling.EchoLatch
