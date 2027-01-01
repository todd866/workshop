import Unification.Signalling.EchoPool

/-! An inherited first route under symmetric copying errors. -/
namespace Unification.Signalling.EchoOrientation
open Lean.Grind Std EchoPool

-- Opposite local preparations now give identical first hit outcomes.
def aligned (a b : Bool) : Nat → Nat → Nat → Nat
  | 0, x, _ => x-1
  | n+1, x, y =>
    let step := fun h i j =>
      aligned a b n (advance x y (costs a h i)) (advance y x (costs b h j))
    let side := fun h =>
      9*step h true true + 3*step h true false +
      3*step h false true + step h false false
    side true + side false

set_option maxHeartbeats 4000000 in
theorem other_matrix :
    aligned true true 4 1 1 = 17408*1024 ∧
    aligned true false 4 1 1 = 22974*1024 ∧
    aligned false true 4 1 1 = 17418*1024 ∧
    aligned false false 4 1 1 = 2717901*8 := by decide

variable {R : Type} [CommRing R]

-- r is twice the match/miss odds, s the signed route imbalance among
-- miss writers. d and e are their same and opposite route returns.
def weight (r s c d e : R) := c*r+(1+s)*d+(1-s)*e

theorem split (r s c d e : R) :
    (1+s)*weight r s c d e + (1-s)*weight r (-s) c d e =
      2*(c*r+2*d-(d-e)*(1-s*s)) ∧
    (1+s)*weight r s c d e - (1-s)*weight r (-s) c d e =
      2*s*(c*r+2*d) := by
  unfold weight
  constructor <;> grind

theorem equal_returns (r a b c d e t : R) :
    a*r+2*b-(c*r+2*d-(d-e)*t) =
      2*(b-d)+(d-e)*t-(c-a)*r := by grind

-- At equal returns, eliminate r. Here g = c-a, q = 2*(b-d),
-- l = d-e, t = 1-s². The residual is cleared of denominators.
theorem eliminate (r g q c d l t u : R) (h : g*r = q+l*t) :
    g*((1-2*u)*(c*r+2*d)-(c*r+2*d-l*t)) =
      g*l*t-2*u*(c*q+2*g*d+c*l*t) := by
  have hh := congrArg (fun x => 2*u*c*x) h
  grind

-- Cross products for comparing two implied copying rates.
theorem increasing (g l h c t v : R) :
    g*l*v*(2*(h+c*l*t))-g*l*t*(2*(h+c*l*v)) =
      2*g*l*h*(v-t) := by grind

theorem threshold :
    (10:Nat)*218291*4016981758 =
      1091455*(2*(1678040*128+17418*218291)) := by decide

end Unification.Signalling.EchoOrientation
