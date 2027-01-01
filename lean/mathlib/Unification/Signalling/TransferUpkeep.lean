import Unification.Signalling.TransferSiblings

/-! A finite charge per independent source, paid from recruitment. -/
namespace Unification.Signalling.TransferUpkeep
open Lean.Grind Std

-- N families buy floor(sqrt N) sources. Starvation at the first
-- charge is possible even if the large-population budget would work.
theorem dilution (n k c : Rat) (hk : 10000 ≤ k) (size : k*k ≤ n)
    (hc : c ≤ 1) : 10000*(c*k) ≤ n := by
  have pos : 0 ≤ k := by grind
  have := Rat.mul_nonneg pos (show 0 ≤ k-10000 by grind)
  have := Rat.mul_nonneg pos (show 0 ≤ 1-c by grind)
  grind

-- Reserve one factor for upkeep, a second for downward sampling errors.
theorem slack :
    (1 + (12/1000 : Rat)*(729/1000)) <
    (1+1/100)*(999/1000)*(9999/10000)^2 := by grind

-- Two distinct families choose the same pool with probability 1/k.
-- At h = 3/4 the relative covariance of their funding is 1/(3k).
theorem covariance (w : Rat) :
    let h : Rat := 3/4
    w*h+(1-w)*h*h-h*h = (w/3)*h*h := by grind

-- Sum individual variances and ordered pair covariances for a child class.
theorem variance (n k inv V : Rat) (hk : 0 ≤ k)
    (recip : k*inv = 1)
    (bound : V ≤ n + n*n*(4*inv/3)) :
    3*k*V ≤ 3*k*n+4*n*n := by
  have := Rat.mul_nonneg hk (show 0 ≤ n+n*n*(4*inv/3)-V by grind)
  have := congrArg (fun w => w*n*n) recip
  grind

-- Every parent contributes at least this uncharged mean to either class.
theorem entry :
    (1:Rat)/10 < (6/7)*(999/1000)/(1+(12/1000)*(729/1000))*(271/2000) := by
  decide +kernel

-- Multiplicative domination of a positive two-class benchmark.
theorem follow (a b x y u v z r : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (left : x ≤ u) (right : y ≤ v) (good : r*(a*u+b*v) ≤ z) :
    r*(a*x+b*y) ≤ z := by
  have := Rat.mul_nonneg ha (show 0 ≤ u-x by grind)
  have := Rat.mul_nonneg hb (show 0 ≤ v-y by grind)
  have := Rat.mul_nonneg hr (show 0 ≤ a*u+b*v-(a*x+b*y) by grind)
  grind

-- At one source per family and a quarter-unit charge, even the
-- best class has expected offspring count below 6/7.
theorem dense :
    (3/4 : Rat)*(8/7)*(999/1000)/(1+(12/1000)*(729/1000)) < 6/7 := by
  decide +kernel

end Unification.Signalling.TransferUpkeep
