import Unification.Signalling.TransferPersistence

/-! Bounds for the return to a small amount of joint inheritance. -/
namespace Unification.Signalling.TransferFidelity
open Lean.Grind Std

-- f = (z+s)/(1+s*z), with z in [-q,q]. Compare f with s.
theorem distance (s z f : Rat) (h : f*(1+s*z) = z+s) :
    (f-s)*(1+s*z) = z*(1-s^2) := by grind

theorem bounds (s q z f : Rat) (hs : 0 ≤ s) (cap : s^2 ≤ 1) (hq : q ≤ s)
    (lo : -q ≤ z) (hi : z ≤ q) (pos : 0 < 1+s*z)
    (h : f*(1+s*z) = z+s) :
    s-q ≤ f ∧ f ≤ s+q := by
  have id := distance s z f h
  have hq0 : 0 ≤ q := by grind
  have k := Rat.mul_nonneg hs (show 0 ≤ s+z by grind)
  have t := Rat.mul_nonneg hq0 k
  have a := Rat.mul_nonneg (show 0 ≤ 1-s^2 by grind) (show 0 ≤ z+q by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 1-s^2 by grind) (show 0 ≤ q-z by grind)
  constructor
  · refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_pos (show 0 < s-q-f by grind) pos
    grind
  · refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_pos (show 0 < f-(s+q) by grind) pos
    grind

-- Denominator-cleared conditional bound from log y ≥ 1-1/y.
def lower (rho x cost : Rat) := 1-x*x-(1+cost)*(1-rho*x)

theorem average (p x cost : Rat) :
    lower (2*p-1) x cost =
      (1-x)*(1+x)-(1+cost)*(p*(1-x)+(1-p)*(1+x)) := by
  unfold lower
  grind

theorem gain (rho s q a x : Rat) (hr : 0 ≤ rho) (hc : 0 ≤ a*q)
    (lo : s*q*(s-q) ≤ x) (hi : x ≤ s*q) (pos : 0 ≤ x) :
    q*(rho*s^2-a-q*(rho*s+s^2)) ≤ lower rho x (a*q) := by
  have := Rat.mul_nonneg hr (show 0 ≤ x-s*q*(s-q) by grind)
  have := Rat.mul_nonneg (show 0 ≤ s*q-x by grind) (show 0 ≤ s*q+x by grind)
  have := Rat.mul_nonneg hc (Rat.mul_nonneg hr pos)
  unfold lower
  grind

theorem localLoss (rho s q a x : Rat) (hr : 0 ≤ rho) (hq : 0 < q)
    (hi : x ≤ s*q*(s+q)) (price : rho*s*(s+q) < a) :
    1+rho*x < 1+a*q := by
  have := Rat.mul_nonneg hr (show 0 ≤ s*q*(s+q)-x by grind)
  have := Rat.mul_pos hq (show 0 < a-rho*s*(s+q) by grind)
  grind

end Unification.Signalling.TransferFidelity
