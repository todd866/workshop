import Unification.Signalling.EchoRevisit

/-! Transfer of an acquired decision between changing environments. -/
namespace Unification.Signalling.EchoExpiry
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Twice the mass entering A, given initial masses a,b and retention r.
def into (a b r : R) := (1+r)*a+(1-r)*b

theorem contrast (a b r : R) :
    into a b r - into b a r = 2*r*(a-b) := by unfold into; grind

theorem compose (a b r s : R) :
    into (into a b r) (into b a r) s = 2*into a b (r*s) := by
  unfold into
  grind

-- Switch rates a,b conditional on an informative training opportunity.
-- Correctness advantage over the default, scaled by 24.
theorem premium (a b r q : R) :
    q*(2*into a b r-3*into b a r) = q*(5*r*(a-b)-(a+b)) := by
  unfold into
  grind

-- Cross-multiplied change in reward per time when keeping one more use.
theorem extend (reward duration marginal : R) :
    (reward+marginal)*duration - reward*(duration+1) =
    marginal*duration-reward := by grind

-- If the next marginal is lower, the cross-multiplied advantage falls.
theorem decline (reward duration current later : R) :
    (later*(duration+1)-(reward+current)) - (current*duration-reward) =
    (later-current)*(duration+1) := by grind

-- The rolling rule reads the next disagreement after a geometric wait.
theorem rolling (x q r : R) (h : x = r*(q+(1-q)*x)) :
    (1-(1-q)*r)*x = r*q := by grind

-- A geometric age distribution follows from disagreements at rate q.
theorem ageMass (q : R) (n : Nat) :
    (1-(1-q)^n) + q*(1-q)^n = 1-(1-q)^(n+1) := by
  rw [Semiring.pow_succ]
  grind

-- At q=2/25 the age-j transfer premium is (75*r^j - 17)/5000.
-- Substituting the stationary correlation x gives the rolling boundary.
theorem rollingBoundary (x r : R) (h : (25-23*r)*x = 2*r) :
    (25-23*r)*(75*x-17) = 541*r-425 := by
  calc
    _ = 75*((25-23*r)*x)-17*(25-23*r) := by grind
    _ = _ := by rw [h]; grind

end Unification.Signalling.EchoExpiry
