import Unification.Signalling.EchoDisagreement

/-! A score for a candidate reader using only marginal response probabilities. -/
namespace Unification.Signalling.EchoSharedNoise
open Lean.Grind Std EchoDisagreement
variable {R : Type} [CommRing R]

-- b times the estimated accuracy. The overlap is the proposal dot product.
def score (a b u observed overlap : R) :=
  a*(observed-a*overlap-u)+b*(b+u)

theorem candidate {x y z w v : R} (a b u i j k l m : R)
    (sum : x+y+z+w+v = 1) :
    score a b u (x*(a*i+b+u)+y*(a*j+u)+z*(a*k+u)+w*(a*l+u)+v*(a*m+u))
      (x*i+y*j+z*k+w*l+v*m) = b*(a*x+b+u) := by
  unfold score
  grind

theorem shared (a b u c norm f : R) :
    adjust a b u ((1-f)*c+f) norm - adjust a b u c norm = f*(1-c) := by
  unfold adjust
  grind

-- Two calibrated functions on unanimous panels have the same differences.
theorem diagonal {b common x y p q : R}
    (h : common+b*x = p) (k : common+b*y = q) :
    b*(x-y) = p-q := by grind

-- Exchange a small mass of unanimous panels for one random permutation of a
-- fixed multiset. Matching marginals force its score to be the diagonal mean.
theorem exchange {e value avg base : R}
    (h : base-e*avg+e*value = base) :
    e*(value-avg) = 0 := by grind

-- If two calibrated diagonal scores differ by a constant, that constant vanishes.
theorem constant {d p q r s t : R} (sum : p+q+r+s+t = 1)
    (same : p*d+q*d+r*d+s*d+t*d = 0) : d = 0 := by grind

-- A score using only equality of new reports sees the same unanimous outcome.
theorem noPairs {a b u x y observed : R}
    (hx : observed = a*x+b+u) (hy : observed = a*y+b+u) :
    a*(x-y) = 0 := by grind

end Unification.Signalling.EchoSharedNoise
#print axioms Unification.Signalling.EchoSharedNoise.candidate
