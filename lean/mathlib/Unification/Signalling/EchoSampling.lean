import Unification.Signalling.EchoContacts

/-! Finite independent offspring draws. Moments of each binary class
are bounded before combining the fifteen parity tests. -/
namespace Unification.Signalling.EchoSampling
open Lean.Grind Std

variable {R : Type} [CommRing R]

-- The weighting change times the mean fitness.
theorem tilt (p a b : R) :
    p*a - p*(p*a+(1-p)*b) = p*(1-p)*(a-b) := by grind

-- Heterozygosity is one-Lipschitz on the unit interval.
theorem change (p q : R) :
    q*(1-q)-p*(1-p) = (q-p)*(1-q-p) := by grind

-- After a symmetric bit flip, the signed bias contracts.
theorem flip (p u : R) :
    2*((1-u)*p+u*(1-p))-1 = (1-2*u)*(2*p-1) := by grind

-- Independent sampling, second moment split into diagonal and other pairs.
theorem sampling (p n : R) :
    n^2*p-(n*p+n*(n-1)*p^2) = n*(n-1)*p*(1-p) := by grind

-- For each binary trait let u be the upper mutation rate. H and u
-- use common units. Tail bounds can be started at any population.
theorem diversity (h h' u tail : Int) (pos : 0 ≤ u) (ht : 0 ≤ tail)
    (before : 5*h ≤ 526*u + 5*tail)
    (sample : 100000000*h' ≤ 99*(1000592*h + 1000000*u)) :
    5000*h' ≤ 526000*u + 4955*tail := by omega

-- A common denominator is used for the absolute expected signed bias,
-- its geometric remainder, and the unit z. k is the number of flipped
-- coordinates that reverse the parity, between one and five.
theorem bias_step (b b' tail z k : Int) (ht : 0 ≤ tail) (_hz : 0 < z)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (before : 1000000*b ≤ 62308*z + 1000000*tail)
    (step : 250000*1000000*b' ≤ (250000-k)*1000000*b+k*62308*z) :
    250000*1000000*b' ≤ 250000*62308*z + 249999*1000000*tail := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega

-- For a passive start, neutral signed terms at orders one through five
-- sum to -a - 2*b + 2*c + d - e, with powers decreasing by order.
theorem neutral (a b c d e : Int) (hd : d ≤ a) (hc : c ≤ b) (he : 0 ≤ e) :
    -a-2*b+2*c+d-e ≤ 0 := by omega

-- y is mean target share, h its expected p(1-p), m the probability
-- of a share at least 3/5. Scale all by z.
theorem majority_bounds (y h m z : Int) (hz : 0 < z)
    (lo : -15*624*z ≤ 10000*(16*y-z))
    (hi : 10000*(16*y-z) ≤ 15*624*z)
    (small : 400000*h ≤ 421*z)
    (under : 2*(y-m) ≤ 5*h) (over : 3*(m-y) ≤ 5*h) :
    4*z ≤ 1000*y ∧ 1000*y ≤ 121*z ∧
    13*z < 10000*m ∧ 1000*m < 123*z := by omega

end Unification.Signalling.EchoSampling
