import Unification.Signalling.EchoInheritance

/-! Competition over the next allocation after a failed transaction. -/
namespace Unification.Signalling.EchoPool
open Lean.Grind Std

-- Zero encodes closure, n+1 a live balance n. With two live accounts,
-- income is 11 each. A lone survivor receives 22.
def advance (own peer cost : Nat) : Nat :=
  if own = 0 then 0 else own + (if peer = 0 then 22 else 11) - cost

-- The two parties choose the same local route so exactly one matches.
-- A match writer pays 1 on retention, 11 on erasure, 10 on a miss.
-- A miss writer pays 0 on a match, 11 on retention, 21 on erasure.
def costs (safe : Bool) (hit : Bool) (kept : Bool) : Nat :=
  match safe, hit, kept with
  | true, true, true => 1
  | true, true, false => 11
  | true, false, _ => 10
  | false, true, _ => 0
  | false, false, true => 11
  | false, false, false => 21

def total (a b : Bool) : Nat → Nat → Nat → Nat
  | 0, x, _ => x-1
  | n+1, x, y =>
    let step := fun h i j =>
      total a b n (advance x y (costs a h i)) (advance y x (costs b (!h) j))
    let side := fun h =>
      9*step h true true + 3*step h true false +
      3*step h false true + step h false false
    side true + side false

-- Each round has total weight 32. Payoffs are in units of 1/1024.
set_option maxHeartbeats 4000000 in
theorem matrix :
    total true true 4 1 1 = 17408*1024 ∧
    total true false 4 1 1 = 22974*1024 ∧
    total false true 4 1 1 = 17418*1024 ∧
    total false false 4 1 1 = 22939*1024 := by decide

variable {R : Type} [CommRing R]

-- x is the match-writer share. t is the probability of a pooled pair.
theorem advantage (x t : R) :
    (x*17408+(1-x)*((1-t)*17408+t*22974)) -
    (x*17418+(1-x)*((1-t)*17418+t*22939)) =
      45*t*(1-x)-10 := by grind

theorem equilibrium (x t : R) :
    45*t*(1-x)-10 = 5*(9*t*(1-x)-2) := by grind

-- Subtract the two odds updates after clearing their positive denominators.
theorem order_factor (a b c d r s : R) :
    s*(a*s+b)*(c*r+d)-r*(a*r+b)*(c*s+d) =
      (s-r)*(a*c*r*s+a*d*(r+s)+b*d) := by grind

theorem stop_advantage (x : R) :
    (x*34816+(1-x)*30515)-(x*34836+(1-x)*30506) = 9-29*x := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem increasing (a b c d r s : R) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (hs : r < s) :
    r*(a*r+b)*(c*s+d) < s*(a*s+b)*(c*r+d) := by
  have k := OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos ha hc) hr) (show 0 < s by grind)
  have l := OrderedRing.mul_pos (OrderedRing.mul_pos ha hd) (show 0 < r+s by grind)
  have m := OrderedRing.mul_pos hb hd
  have := OrderedRing.mul_pos (show 0 < s-r by grind)
    (show 0 < a*c*r*s+a*d*(r+s)+b*d by grind)
  have := order_factor a b c d r s
  grind

end Unification.Signalling.EchoPool
