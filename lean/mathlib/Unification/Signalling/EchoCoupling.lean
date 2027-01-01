import Unification.Signalling.EchoBands

/-! A partial replacement of resource movements by independent draws.
Compare the two winning payers with the same wiring without payment. -/
namespace Unification.Signalling.EchoCoupling
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Mixture of a narrow and a wide mask, both with marginal 5/16.
-- q is the wide weight. The four cells are scaled by 16.
theorem marginal (q : R) :
    5*(1-q)+5*q = 5 ∧ 6+5*q+5*(1-q)+5*(1-q)+5*q = 16 := by grind

theorem advantage (wide narrow price r x independent : R) :
    (narrow + (wide-narrow)*(r+(1-r)*independent) - price) -
      (narrow + (wide-narrow)*(r*x+(1-r)*independent)) =
    (wide-narrow)*r*(1-x)-price := by grind

-- z is the share of passive copies among the two classes.
theorem contrast (y u z a b : R) (share : z*(y+u) = u) :
    (y+u)*((1-z)*u*a-z*y*b) = y*u*(a-b) := by grind

theorem mutation (y u z : R) (share : z*(y+u) = u) :
    (1-z)*y-z*(u+2*(1-y-u)) = y+u-2*z := by grind

-- For y at least 3/5 and z at most 2/5, the right side is nonnegative.
theorem floor_identity (y u z : R) (share : z*(y+u) = u) :
    (1-z)*(5*(y+u-2*z)-1) =
      (5*y-3)+(2-5*z)*(1-2*z) := by grind

-- The faithful contributions and the two incoming mutation streams
-- enter the signed numerator before normalising the new share.
theorem split (z a b i j rate : R) :
    ((1-rate)*a+i) - z*((1-rate)*(a+b)+i+j) =
      (1-rate)*((1-z)*a-z*b) + (1-z)*i-z*j := by grind

theorem pair_bound (y u : R) :
    (y+u)^2-4*y*u = (y-u)^2 := by grind

-- Scaled bounds for the one-step drift. All masses share a denominator.
-- The adverse selection term costs at most 70 billionths. Mutation
-- contributes at least 398 billionths.
theorem drift (sel flow z : Int) (pos : 0 < z)
    (loss : 1000000000*sel ≥ -70*z)
    (gain : 1000000000*flow ≥ 398*z) :
    1000000000*(sel+flow) ≥ 320*z := by omega

-- t = 4/10^7. On paths with at least 3N/5 relevant offspring,
-- the quadratic correction costs less than 140 billionths.
theorem correction :
    (401 : Nat)*4*5*1000000000 ≤ 140*1000*10000000*6 := by decide

end Unification.Signalling.EchoCoupling
