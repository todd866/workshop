import Unification.Signalling.EchoProceeds

/-! Expected score in a uniform matching. Count payer imbalance even when
the policy uses records from the same encounters that decide parent weights. -/
namespace Unification.Signalling.EchoDividend
open Lean.Grind Std

variable {R : Type} [CommRing R]

-- Scale total score by 99 to remove the partner denominator.
-- Payers include d combined readers. n nonpayers copy the flag.
theorem score (a b g fee x n d : R) :
    99*((b-fee)*x+(g-b)*d-a*(100-x-n)) +
      x*(b*n+(g+a)*(100-x-n)) =
    99*(50*(b-fee-a)+(a+b-fee)*(x-50)+(g-b)*d) +
      (g+a)*(2500-(x-50)^2) + (99*a-(g+a-b)*x)*n := by grind

-- Given m births with payer probability t and (100-m)/2 incoming
-- payers, multiply the centred second moment by 40000.
theorem spread (m t : R) :
    10000*(4*m*t*(1-t)+m^2*(2*t-1)^2) =
    10000*m + (m^2-m)*(200*t-100)^2 := by grind

-- Scaled means under six or two admissions, common denominator z.
-- y and v are mean imbalance and mean squared imbalance. The last
-- term of the second premise charges the terminal shift of 1/8.
theorem imbalance (z y v r : Int) (pos : 0 < z)
    (reports : 1000*r ≤ 33*z)
    (first : 1000*y ≤ 940*y + 2*z + 2000*r)
    (second : 100000*v + 12500*z ≥ 2350000*z + 87420*v - 17484*z) :
    15*y ≤ 17*z ∧ 100*v ≥ 18442*z := by omega

-- A comparison in millions of score units with common denominator z.
-- r counts restrictions and k counts newcomers on average.
theorem admissions (z r k : Int) (hr : 1000*r ≤ 33*z)
    (rule : k = 6*z-4*r) : 5868*z ≤ 1000*k := by omega

-- Multiply the net score by the positive common denominator of price.
-- p is the total scaled price of one newcomer. cost is the scaled
-- average bill. Inequalities use the bounds on admission counts.
theorem cheap (z adaptive eight p cost : Int) (hz : 0 < z)
    (ha : adaptive ≤ -2148*z) (he : -2118*z ≤ eight)
    (hp : p ≤ 10*z) (bill : 5868*p ≤ 1000*cost) :
    adaptive-cost < eight-8*p := by omega

theorem dear (z adaptive two p cost : Int) (hz : 0 < z)
    (ha : adaptive ≤ -2148*z) (ht : -7513*z ≤ two)
    (hp : 1400*z ≤ p) (bill : 5868*p ≤ 1000*cost) :
    adaptive-cost < two-2*p := by omega

end Unification.Signalling.EchoDividend
