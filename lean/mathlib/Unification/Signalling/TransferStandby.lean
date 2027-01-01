import Unification.Signalling.TransferRecognition

/-! Shared standby costs and finite alarm capacity for one concurrent cohort. -/
namespace Unification.Signalling.TransferStandby
open Lean.Grind Std TransferRecognition

-- One quarter of one family budget shared equally. No false alarms.
def gain (k t r : Rat) := score k t 0 r (1/20) true false - closed k

theorem funding (k n r : Rat) (fee : n*r = 1/4) :
    n * gain k (1/2) r = (15/2)*(n-16*k+59/20) := by
  unfold gain
  rw [margin]
  unfold intercept slope
  grind

private theorem square (a : Rat) : 0 ≤ a*a := by
  cases (show 0 ≤ a ∨ a ≤ 0 from le_total) with
  | inl h => exact Rat.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hn hn
    grind

-- x counts requests. The excess on either branch is a square.
theorem clip (x : Rat) :
    252-(x-16)^2 ≤ 28*min x 9 := by
  have a := square (x-2)
  have b := square (x-16)
  change 252-(x-16)^2 ≤ 28*(if x ≤ 9 then x else 9)
  split <;> grind

-- m is expected delivered alarms. v is variance at mean 16.
theorem delivered (v m : Rat) (hv : v ≤ 16) (avg : 252-v ≤ 28*m) :
    59/7 ≤ m := by grind

-- 32k subscribers, symmetric service, so conditional detection is m/32.
theorem aggregate (k m r : Rat) (fee : 32*k*r = 1/4) :
    32*k*gain k (m/32) r = (15*k-15/128)*m-120*k+24 := by
  unfold gain
  rw [margin]
  unfold intercept slope
  have := congrArg (fun w => w*m) fee
  have := congrArg (fun w => w*k) fee
  grind

theorem enough (k m r : Rat) (hk : 2 ≤ k) (fee : 32*k*r = 1/4)
    (hm : 59/7 ≤ m) : 0 < 32*k*gain k (m/32) r := by
  rw [aggregate k m r fee]
  have := Rat.mul_nonneg (show 0 ≤ 15*k-15/128 by grind) (show 0 ≤ m-59/7 by grind)
  grind

theorem scarce (k m r : Rat) (hk : 2 ≤ k) (fee : 32*k*r = 1/4)
    (hm : m ≤ 7) : 32*k*gain k (m/32) r < 0 := by
  rw [aggregate k m r fee]
  have := Rat.mul_nonneg (show 0 ≤ 15*k-15/128 by grind) (show 0 ≤ 7-m by grind)
  grind

end Unification.Signalling.TransferStandby
