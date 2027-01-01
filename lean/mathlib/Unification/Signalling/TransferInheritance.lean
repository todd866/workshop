import Unification.Signalling.TransferBuffer
import Unification.Signalling.EchoLoop

/-! Selection of local polarities by funding a common account. -/
namespace Unification.Signalling.TransferInheritance
open Lean.Grind Std TransferBuffer

theorem advantage (e : Rat) :
    4*((1-failure 0 e)-(1-failure (1/4) e)) =
    (1-e)*(10*e^2-8*e+1) := by
  have := slope (1/4) 0 e
  grind

-- Copy each of the three polarities from a random parent in a pair.
-- Split copies sample independent uniform proper subsets.
theorem split (w : Rat) :
    (2*w + 6*(1/8))/8 = 1/8+(w-1/8)/4 := by grind

theorem fidelity (m : Rat) :
    let t := EchoHiddenGroups.totals (List.replicate 3 (1-m,m))
    t.1-t.2 = (1-2*m)^3 := EchoLoop.parityNoise m

-- z is the frequency difference between the better and worse classes.
-- Sums and differences of survival weights give the two coefficients.
theorem select (z u v : Rat) :
    (1+z)*u-(1-z)*v = (u-v)+z*(u+v) ∧
    (1+z)*u+(1-z)*v = (u+v)+z*(u-v) := by grind

-- s = (u-v)/(u+v), q is the retained fraction of the contrast.
def step (s q z next : Rat) := next*(1+s*z) = q*(z+s)

theorem floor (s q z next : Rat) (hs : 0 ≤ s) (top : s ≤ 1)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (h : step s q z next) :
    q*s ≤ next := by
  unfold step at h
  have k := Rat.mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ 1+s by grind)
  have w := Rat.mul_nonneg (Rat.mul_nonneg hq hz) k
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_pos (show 0 < q*s-next by grind)
    (show 0 < 1+s*z by have := Rat.mul_nonneg hs hz; grind)
  grind

theorem persist (s q : Rat) (z : Nat → Rat) (hs : 0 ≤ s) (top : s ≤ 1)
    (hq : 0 ≤ q) (start : z 0 = 0)
    (update : ∀ n, step s q (z n) (z (n+1))) (n : Nat) :
    q*s ≤ z (n+1) := by
  induction n with
  | zero => exact floor s q _ _ hs top hq (by rw [start]; grind) (update 0)
  | succ n ih =>
    exact floor s q _ _ hs top hq (by have := Rat.mul_nonneg hq hs; grind) (update (n+1))

theorem separation (s q x y u v : Rat) (a : step s q x u) (b : step s q y v) :
    (u-v)*(1+s*x)*(1+s*y) = q*(1-s^2)*(x-y) := by
  unfold step at a b
  have := congrArg (fun w => w*(1+s*y)) a
  have := congrArg (fun w => w*(1+s*x)) b
  grind

end Unification.Signalling.TransferInheritance
