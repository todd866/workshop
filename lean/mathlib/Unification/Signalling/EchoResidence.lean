import Unification.Signalling.EchoArrivals

/-! Bounds on the count of combined carriers after first assembly. -/
namespace Unification.Signalling.EchoResidence
open Lean.Grind Std

section Algebra
variable {R : Type} [CommRing R]

-- x and y are selected trait frequencies and d the selected joint.
-- The extra term from mixing is bounded using the two single types.
theorem excess (a b c d r : R) :
    4*((1-r)*d+r*(b+d)*(c+d)-d) =
      r*((b+c)^2-(b-c)^2-4*a*d) + 4*r*d*(a+b+c+d-1) := by grind

-- S is the sum of trait counts, P their product, D the double count.
-- Use the diagonal D' exactly once. The three multipliers eliminate
-- the two nuisance moments and normalise the coefficient of D.
theorem eliminate (s p d s' p' d' a b c e f k j u v w : R)
    (hs : u*(1-a) = v*f) (hp : v*(1-b) = w*c) (hd : w-v-w*e = 1) :
    u*(s'-a*s-k) + v*(p'-d'-b*p-f*s-j) + w*(d'-e*d-c*p) =
    d + (u*s'+v*p'+(w-v)*d') - (u*s+v*p+(w-v)*d) - (u*k+v*j) := by
  grind

end Algebra

-- Clear denominators over a finite time interval. A potential V obeys
-- lo ≤ D + V' - V ≤ hi after averaging over the current population.
theorem time_bounds (v d sum : Nat → Int) (lo hi : Int) (n : Nat)
    (init : sum 0 = 0) (acc : ∀ t < n, sum (t+1) = sum t + d t)
    (step : ∀ t < n, lo ≤ d t + v (t+1) - v t ∧ d t + v (t+1) - v t ≤ hi) :
    n*lo + v 0 - v n ≤ sum n ∧ sum n ≤ n*hi + v 0 - v n := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    have prev := ih (fun t ht => acc t (by omega)) (fun t ht => step t (by omega))
    have last := step n (by omega)
    rw [acc n (by omega), Int.natCast_succ, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    omega

end Unification.Signalling.EchoResidence
